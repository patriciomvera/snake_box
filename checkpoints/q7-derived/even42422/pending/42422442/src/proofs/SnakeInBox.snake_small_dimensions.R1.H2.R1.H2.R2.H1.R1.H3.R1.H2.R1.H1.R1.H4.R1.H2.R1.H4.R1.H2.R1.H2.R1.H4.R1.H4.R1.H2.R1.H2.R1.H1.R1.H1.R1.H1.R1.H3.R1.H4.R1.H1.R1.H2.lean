import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s29590 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 10940022812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288063580368977934) (lf 6641584557038233780252) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 125908377247941) (lf 1008906378532208694) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 129756868477016) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432583) (lf 138551552344142) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833174537) (lf 7379472335485979164702) (lf 31338833174537) (lf 31338833174537)) (node (lf 990904631520952460) (lf 9445480638052814864392) (lf 990904631520952460) (lf 990904631520952460)) (lf 1657395038999380072)) (node (node (lf 96216999387275) (lf 774698305979777040) (lf 96216999387275) (lf 96216999387275)) (node (lf 3154452497) (lf 7896017203845363302440) (lf 3154452497) (lf 3154452497)) (node (lf 9076798002144061571270) (lf 129752305074196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293449)) (node (node (lf 87421443301523) (lf 8264898033328603856920) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107986125593821334) (lf 9298167914032467279916) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353181) (lf 1933420) (lf 16980353181) (lf 16980353181)) (lf 3408215))) (node (node (node (lf 872488965) (lf 1134993975838007326) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 7527055294175667142684) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 138551887888456) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7047028777)) (node (node (lf 7379454317793297612932) (lf 16913031292) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 7896017198347805163550) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295916691) (lf 140746616209416) (lf 14295916691) (lf 14295916691)) (lf 134705544077493)) (node (node (lf 1140957193) (lf 9297969740255699828752) (lf 1140957193) (lf 1140957193)) (node (lf 8929043885775664726162) (lf 963862685006020648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287234073) (lf 140747555733526) (lf 53332287234073) (lf 53332287234073)) (lf 3440927)) (node (node (lf 6715326495144419672198) (lf 7822203197156533583896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414164371881738282) (lf 8265060175009817395246) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 12987084341976450695256) (lf 8560036937906308562980) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 107214061289518) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 7896026204447548293148) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 15033172046) (lf 128106595147913) (lf 128106595147913)) (lf 1071986469458493610)) (node (node (lf 86321394720907) (lf 6198808649475800924176) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020201997) (lf 7822338308443889827870) (lf 3020201997) (lf 3020201997)) (node (lf 119311307530437) (lf 81373390077966) (lf 119311307530437) (lf 119311307530437)) (lf 2072701)) (node (node (lf 29138736029715) (lf 117657408552976) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447573) (lf 6715425585324827770924) (lf 103916265447573) (lf 103916265447573)) (node (lf 778333) (lf 9445795897723312766998) (lf 778333) (lf 778333)) (lf 3244337)) (node (node (lf 10330428896601853558792) (lf 7822320290746845429784) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685058205) (lf 819754093462863924) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 9445705834526858215462) (lf 1990885) (lf 1990885)) (lf 3539325))) (node (node (node (lf 10134560903) (lf 963880277192015939) (lf 10134560903) (lf 10134560903)) (node (lf 127005875314855) (lf 9298113862040845713436) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053954476615417994) (lf 90169080578056) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1135037413930401964)) (node (node (lf 6346382602072256233604) (lf 7526983229984559317008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 6641602578033813061672) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 91269397528596) (lf 1761367) (lf 1761367)) (lf 17181819102)) (node (node (lf 99516339626117) (lf 6198817661073102192664) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 918828887218683948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 140748629475366) (lf 6510321693) (lf 6510321693)) (lf 3342663)) (node (node (lf 972861642219094152) (lf 9298122867041077215256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 614467) (lf 1135006070466002996) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 130855037943876) (lf 7852630117) (lf 7852630117)) (lf 83568118489112)))) (node (node (node (node (lf 1335429) (lf 756691603313459230) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777367054) (lf 7895963154052764991516) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670170696942895236) (lf 9298113876334496874550) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 140751984918616) (lf 6912794663) (lf 6912794663))) (node (node (lf 110512261111943) (lf 14227767363) (lf 110512261111943) (lf 110512261111943)) (node (lf 7046766629) (lf 7895981169550786134046) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472097415308) (lf 107761266884616) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16443662515)) (node (node (lf 96217938911371) (lf 6641611572038928285712) (lf 96217938911371) (lf 96217938911371)) (node (lf 368681) (lf 7527091329569755938856) (lf 368681) (lf 368681)) (node (lf 9076798002144061472918) (lf 9002983966861419020308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277077)) (node (node (lf 100615985504407) (lf 6641602569237720039448) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772715033) (lf 810743595673223214) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510338127) (lf 2097280) (lf 6510338127) (lf 6510338127)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 13087604776) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 95667980976156) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 116561923440716) (lf 40136939708425) (lf 40136939708425)) (lf 128108541542568)) (node (node (lf 9597722763) (lf 6346364587667236257808) (lf 9597722763) (lf 9597722763)) (node (lf 1044928033423917192) (lf 7379517371482252951582) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929188018558074372242) (lf 81373255860236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1103514964915290292)) (node (node (lf 79724123619464) (lf 900799095546380304) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864341) (lf 116559507521576) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509769) (lf 7969741119849947774998) (lf 123709622509769) (lf 123709622509769)) (lf 3195173)) (node (node (lf 7896026205551489900678) (lf 9297942723055982067736) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12617924778) (lf 1008901980485697582) (lf 12617924778) (lf 12617924778)) (node (lf 1585337444088922200) (lf 9002983975657512042532) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3211639))) (node (node (node (lf 1105927) (lf 1008905279020490804) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 109961632350236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906121) (lf 138552693194836) (lf 128107668906121) (lf 128107668906121)) (lf 7315497005)) (node (node (lf 112710479093899) (lf 6715317483540607893520) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238057828838834188) (lf 954849988058923038) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134705007239381) (lf 1163278) (lf 134705007239381) (lf 134705007239381)) (lf 14020102025498287898684)) (node (node (lf 46732801187861) (lf 6198808653873847435288) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 7896017206044386557996) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558297154291384394) (lf 118758262374436) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3408183)) (node (node (lf 10330573028832560971784) (lf 7896125281440327368728) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980091037) (lf 7822320306140008218676) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 108863999754296) (lf 1990887) (lf 1990887)) (lf 711647910458277904))) (node (node (node (lf 11208351879) (lf 1008918473160097859) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 138548935098396) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12249124504285601153092) (lf 108860778528776) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16040943791)) (node (node (lf 7527046286980775231620) (lf 9297870661063897497616) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 25841409253391) (lf 774711500119310376) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 1212436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249050849)) (node (node (lf 6641530511650192507012) (lf 6715326495137909162008) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 112161729380396) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369933) (lf 108864805060676) (lf 8389369933) (lf 8389369933)) (lf 3457357)) (node (node (lf 1286173) (lf 6346391615862070296604) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 8265105214304626065460) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 8560262135479863541828) (lf 6778560549) (lf 6778560549)) (lf 963853888912908312)))) (node (node (node (node (lf 1597575) (lf 918821190502998046) (lf 1597575) (lf 1597575)) (node (lf 14899470486) (lf 6420241642551826022428) (lf 14899470486) (lf 14899470486)) (node (lf 98531217785703672605851654) (lf 123157516910646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 140753058660456) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370117) (lf 14362001475) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 6641611579735509680158) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920480632667160590) (lf 7969885227341442498568) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2007157)) (node (node (lf 783705509597364358) (lf 7822203192758487072784) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 8265042157312772997160) (lf 1466419) (lf 1466419)) (node (lf 48934106603593) (lf 101165136543766) (lf 48934106603593) (lf 48934106603593)) (lf 3375389)) (node (node (lf 118209782161559) (lf 7822194189957278826520) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 7527091332868290822190) (lf 12416639145) (lf 12416639145)) (node (lf 6375989279) (lf 134154915053656) (lf 6375989279) (lf 6375989279)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 819749694678155308) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 810733700068573212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745221) (lf 123158993305676) (lf 57730333745221) (lf 57730333745221)) (lf 128108407095464)) (node (node (lf 13624270987) (lf 7379382255796850196496) (lf 13624270987) (lf 13624270987)) (node (lf 3154485291) (lf 8264961087021922041886) (lf 3154485291) (lf 3154485291)) (node (lf 64327403610181) (lf 118756651761676) (lf 64327403610181) (lf 64327403610181)) (lf 1684411689229664310)) (node (node (lf 1543675923) (lf 918813494055895056) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 9298122875837170237480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622493337) (lf 129752439291926) (lf 123709622493337) (lf 123709622493337)) (lf 3326245)) (node (node (lf 31337759301653) (lf 8264952076524132401176) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 116559910174766) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095064) (lf 8560118003799113007142) (lf 123709958095064) (lf 123709958095064)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 1135006073083625524) (lf 4764803079) (lf 4764803079)) (node (lf 30239724216359) (lf 8265060165114212745244) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262138234951729288) (lf 76974940848136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 130307900154029)) (node (node (lf 112709673787525) (lf 85771570872336) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 7896161313535881281566) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771093) (lf 134149948997646) (lf 134704738771093) (lf 134704738771093)) (lf 1153060609204256956)) (node (node (lf 117108257235091) (lf 6715317487938654404632) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 7527091331768779194412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 140748495257636) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 101715094462601) (lf 10201186328) (lf 101715094462601) (lf 101715094462601)) (node (lf 17248526521) (lf 7896125296833490157620) (lf 17248526521) (lf 17248526521)) (node (lf 1925315) (lf 140749837434936) (lf 1925315) (lf 1925315)) (lf 1008885487811190800))) (node (node (node (lf 13356032135) (lf 1135019269370642508) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 7527028273677414498334) (lf 1384489) (lf 1384489)) (node (lf 12249124504285601103884) (lf 129751499767816) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 909421)) (node (node (lf 43432789811215) (lf 7379454313390888255504) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403384971407) (lf 94569274638376) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748119) (lf 134150351650836) (lf 119311441748119) (lf 119311441748119)) (lf 3162371)) (node (node (lf 7822230220957683957892) (lf 8264852997332330070040) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 11543363628) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 134153572876356) (lf 15101305037) (lf 15101305037)) (lf 3457359)) (node (node (lf 10478164998020038557708) (lf 7379409283991684235292) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 97926681115941660810297348) (lf 138550545711156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 129755660517446) (lf 15638241445) (lf 15638241445)) (lf 1134990677303123992)))) (node (node (node (node (lf 1335443) (lf 963857187447791646) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 7895981168451274506268) (lf 319523) (lf 319523)) (node (lf 1035945575462789314) (lf 13422411848) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 135255903092846) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261177481) (lf 15033983072) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160359) (lf 95668115193886) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 129751499767816) (lf 1728595) (lf 1728595)) (lf 134706483601589)) (node (node (lf 1187857) (lf 7527082309176361648144) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 8265060171711282511912) (lf 16308936883) (lf 16308936883)) (node (lf 48934106505241) (lf 127553416003606) (lf 48934106505241) (lf 48934106505241)) (lf 3490077)) (node (node (lf 100615985488007) (lf 9297933715856727310360) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416524441) (lf 9297978763947629002798) (lf 12416524441) (lf 12416524441)) (node (lf 1827031) (lf 135255768875116) (lf 1827031) (lf 1827031)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 13087637548) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 7379517370382741323804) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 1135023662652096590) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059)) (node (node (lf 42333143965709) (lf 7895891089861657165840) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452171) (lf 7896107270340352737310) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400632900) (lf 108861046964236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781975)) (node (node (lf 14161207443) (lf 9664315408) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 6641611587432091074604) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008925627905638552) (lf 8707836062781040951318) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3309863)) (node (node (lf 31337759285257) (lf 819738700300075032) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548461) (lf 123156980039726) (lf 1548461) (lf 1548461)) (node (lf 140752589652184) (lf 129753513033766) (lf 140752589652184) (lf 140752589652184)) (lf 3416479))) (node (node (node (lf 2617434119) (lf 954863182198366262) (lf 2617434119) (lf 2617434119)) (node (lf 100617059377319) (lf 10469621788) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302231115) (lf 82472499068936) (lf 5302231115) (lf 5302231115)) (lf 139104127393965)) (node (node (lf 95118293049477) (lf 6420178585559972954128) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 117658348077086) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406036) (lf 134149948997646) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249001711)) (node (node (lf 86321931657349) (lf 7895909108658213191704) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 127554489745446) (lf 1810525) (lf 1810525)) (lf 3293509)) (node (node (lf 119307280490633) (lf 116558433779736) (lf 119307280490633) (lf 119307280490633)) (node (lf 2097340) (lf 954862082686828596) (lf 2097340) (lf 2097340)) (node (lf 8929278100447367282850) (lf 8560181070686570725444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 774708756306296856))) (node (node (node (lf 40133852274697) (lf 123151745400899) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241189) (lf 92369580261406) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 9445471630853560107016) (lf 130306960629957) (lf 130306960629957)) (lf 8657936489)) (node (node (lf 25840603750407) (lf 9297915697060171284496) (lf 25840603750407) (lf 25840603750407)) (node (lf 130853629149326) (lf 7822203205952626606120) (lf 130853629149326) (lf 130853629149326)) (node (lf 119311441649815) (lf 9002839851673342902292) (lf 119311441649815) (lf 119311441649815)) (lf 3514795)) (node (node (lf 47830836387863) (lf 6420223625954293252120) (lf 47830836387863) (lf 47830836387863)) (node (lf 828762948696850582) (lf 9298113870836938735660) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16980353237) (lf 129755660517446) (lf 16980353237) (lf 16980353237)) (lf 3424597)) (node (node (lf 120958896808084) (lf 86871887822876) (lf 120958896808084) (lf 120958896808084)) (node (lf 112713432342661) (lf 7896125297933001785398) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 140750776959046) (lf 16443547845) (lf 16443547845)) (lf 819740897712562204))))) (node (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (node (lf 1288081172555022350) (lf 7379454319987958022172) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 117111747289221) (lf 12214452278) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 130856380121176) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454791) (lf 963886874261880899) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999399) (lf 7527046288075924013086) (lf 57728185999399) (lf 57728185999399)) (node (lf 1062962225558880396) (lf 101164197019656) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1990771)) (node (node (lf 87420906365063) (lf 7822194185559232315408) (lf 87420906365063) (lf 87420906365063)) (node (lf 385065) (lf 8264952085320225423400) (lf 385065) (lf 385065)) (node (lf 8191327264458147414166) (lf 134150351650836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326217)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 138550008840236) (lf 1515577) (lf 1515577)) (node (lf 9298167940976408625308) (lf 1949806) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 1135014319085289502) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 7822203199355556839452) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 954875276826361932) (lf 1646665) (lf 1646665)) (lf 128108608430249)) (node (node (lf 7379454317793767399558) (lf 5756068777307456864272) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160329) (lf 8264952079822667284510) (lf 128105521160329) (lf 128105521160329)) (node (lf 16309215443) (lf 8560262102494514708488) (lf 16309215443) (lf 16309215443)) (lf 1135041812513980628)) (node (node (lf 1224988445433233416) (lf 7527091316375616405520) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1482805) (lf 1008898681950814248) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 6789140491931134230550) (lf 123709622509781) (lf 123709622509781)) (lf 3473695)) (node (node (lf 7895918115861830975622) (lf 7895990173451506008088) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 112161863598126) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348696) (lf 9002758795676143108132) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 11677319203) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 100066027552796) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668906181) (lf 16912449614) (lf 128107668906181) (lf 128107668906181)) (lf 1941613)) (node (node (lf 95117487743115) (lf 6346382602065745772560) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315234853) (lf 7896125284738862252062) (lf 7315234853) (lf 7315234853)) (node (lf 134704738771155) (lf 82472901722126) (lf 134704738771155) (lf 134704738771155)) (lf 70926889558125)) (node (node (lf 29139004497941) (lf 123154966773776) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 7527082324569524437036) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 91270471270436) (lf 761931) (lf 761931)) (lf 3424565)) (node (node (lf 10330573011789929414664) (lf 109961363914776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16980091061) (lf 7896026217641687826484) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 9445777892120896274470) (lf 1876163) (lf 1876163)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 13422362691) (lf 11208302727) (lf 11208302727)) (node (lf 100617059360903) (lf 117658213859356) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 91268592222216) (lf 1679437) (lf 1679437)) (lf 1135037413527748780)) (node (node (lf 7526974222789667537028) (lf 711647911196475408) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154436111) (lf 6715389554328785485864) (lf 3154436111) (lf 3154436111)) (node (lf 65426780905495) (lf 101165002326036) (lf 65426780905495) (lf 65426780905495)) (lf 16510730462)) (node (node (lf 117108525670533) (lf 6346391613663047041048) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 7822338316140471222316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820749) (lf 1507384) (lf 6241820749) (lf 6241820749)) (lf 3375437)) (node (node (lf 972878684850667668) (lf 123155503644696) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 680003) (lf 8265096207105371308084) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 134153572876356) (lf 7315693605) (lf 7315693605)) (lf 83568118751256)))) (node (node (node (node (lf 1597573) (lf 810734798842003486) (lf 1597573) (lf 1597573)) (node (lf 122606218043535) (lf 8264898035527627112476) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670172895966150788) (lf 8265105215404137693238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 129757942218856) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122371432581) (lf 14228676692) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833158153) (lf 8264916051025648255006) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197523471) (lf 7969876220142187741192) (lf 61028197523471) (lf 61028197523471)) (lf 16577880243)) (node (node (lf 96217938911367) (lf 6715398548333900709904) (lf 96217938911367) (lf 96217938911367)) (node (lf 368657) (lf 819747496393097256) (lf 368657) (lf 368657)) (node (lf 9076798001593970114710) (lf 9445705824631253565460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375385)) (node (node (lf 118208171548823) (lf 6715389545532692463640) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638497305) (lf 7896017207143898185774) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510338079) (lf 127557845188696) (lf 6510338079) (lf 6510338079)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 1134999476013858856) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 9297942725255005323292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745223) (lf 9298113888429124780108) (lf 57730333745223) (lf 57730333745223)) (lf 1049465172316979368)) (node (node (lf 11476770955) (lf 6420151563962208682000) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468488) (lf 7527091324072197799966) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1744981) (lf 90169349013516) (lf 1744981) (lf 1744981)) (lf 1135041811574325428)) (node (node (lf 9731948684) (lf 7822320286348798918672) (lf 9731948684) (lf 9731948684)) (node (lf 64324987297813) (lf 9298113868637915480104) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509721) (lf 101165136543766) (lf 123709622509721) (lf 123709622509721)) (lf 3227941)) (node (node (lf 7896026205551422750854) (lf 7379508360984463310872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 11677581358) (lf 4094074925) (lf 4094074925)) (node (lf 1585337444088905816) (lf 9445705833427346587684) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3252619))) (node (node (node (lf 1006706695) (lf 12080930868) (lf 1006706695) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 9298059818845317169180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1044953874296258756) (lf 123159664394326) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 68726792233005)) (node (node (lf 112711552835723) (lf 7526974222785304559632) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 963857187447881758) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 118756785979406) (lf 121510599237781) (lf 121510599237781)) (lf 14020088509751603462204)) (node (node (lf 83418980840614172431630340) (lf 6346382606463792283672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 8264952087519248678956) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 127554355527716) (lf 1827037) (lf 1827037)) (lf 3424567)) (node (node (lf 84122774184073) (lf 112160387203096) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309039) (lf 109963242962996) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 118759604551736) (lf 1892547) (lf 1892547)) (lf 878296495001272336))) (node (node (node (lf 13355835527) (lf 13690830915) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 6346436652957855711262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249052438445024641036) (lf 1114120) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16040911023)) (node (node (lf 7527046286980976582788) (lf 6346436645261274316816) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049777679) (lf 7822194198753371848744) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511405016791359471638) (lf 118757188632596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2105597)) (node (node (lf 7822122132367603810436) (lf 7526983234382605828120) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669491) (lf 9298077842039919706156) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241755165) (lf 1605700) (lf 6241755165) (lf 6241755165)) (lf 3490125)) (node (node (lf 1279072873654419468) (lf 6420178592157042720796) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1728707) (lf 117659824472116) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 9003056050843736145988) (lf 15906709733) (lf 15906709733)) (lf 10939990040)))) (node (node (node (node (lf 1204363) (lf 86866653634590) (lf 1204363) (lf 1204363)) (node (lf 14899470478) (lf 6641602571436743295004) (lf 14899470478) (lf 14899470478)) (node (lf 98531217821732469624815622) (lf 9298167919530025418806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 130857722298476) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261111941) (lf 14362894422) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335525) (lf 783713201815928862) (lf 101716168335525) (lf 101716168335525)) (node (lf 12322920488879339945998) (lf 8560181037701221892104) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 68727329169461)) (node (node (lf 783713206245908618) (lf 7895990169053459496976) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3691421747) (lf 109962437656616) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 108861718052886) (lf 48934106603545) (lf 48934106603545)) (lf 3391773)) (node (node (lf 100615985488019) (lf 7895981166252251250712) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639129) (lf 7822239238048180518958) (lf 12416639129) (lf 12416639129)) (node (lf 15101321431) (lf 140751984918616) (lf 15101321431) (lf 15101321431)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 918841537910636588) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 8264952078723155656732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 9298167931624653324364) (lf 48933166948361) (lf 48933166948361)) (lf 1925227)) (node (node (lf 909820592747806859) (lf 7526956208386795044880) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11745468587) (lf 100066161770526) (lf 11745468587) (lf 11745468587)) (node (lf 48933972254741) (lf 129751768203276) (lf 48933972254741) (lf 48933972254741)) (lf 13798700558169410289718)) (node (node (lf 10134659219) (lf 7822338300747308433424) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 123156577386536) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311307448473) (lf 130851950936086) (lf 119311307448473) (lf 119311307448473)) (lf 3162407)) (node (node (lf 48929945346069) (lf 98966247473176) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107757) (lf 9298113871936450363438) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942040) (lf 107763280150566) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3219847))) (node (node (node (lf 1543626759) (lf 1135014320561684532) (lf 1543626759) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 112160655638556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874296258696) (lf 81372987424776) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 139104127590605)) (node (node (lf 95118293082253) (lf 9297861653864642740240) (lf 95118293082253) (lf 95118293082253)) (node (lf 846771849111306380) (lf 116558836432926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704470204565) (lf 107761669537806) (lf 134704470204565) (lf 134704470204565)) (lf 1153060609204125884)) (node (node (lf 99516339626131) (lf 7379400274593406222360) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 7822239236948668891180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827019) (lf 101166210285606) (lf 1827019) (lf 1827019)) (lf 3547567)) (node (node (lf 119307280507017) (lf 1134990677303214104) (lf 119307280507017) (lf 119307280507017)) (node (lf 1540280) (lf 8265060178308352278580) (lf 1540280) (lf 1540280)) (node (lf 1925283) (lf 8707836081472738623544) (lf 1925283) (lf 1925283)) (lf 10939924496))) (node (node (node (lf 1122313) (lf 116553870327875) (lf 1122313) (lf 1122313)) (node (lf 2751782949) (lf 756691604051656734) (lf 2751782949) (lf 2751782949)) (node (lf 130305886871749) (lf 134149546344456) (lf 130305886871749) (lf 130305886871749)) (lf 8657952873)) (node (node (lf 43433863553039) (lf 756683907470262288) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384938639) (lf 9297933724652820332584) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 140747421515796) (lf 122610110881991) (lf 122610110881991)) (lf 3350935)) (node (node (lf 7822230220957885309060) (lf 86871619387416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 1135001672419491884) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 140750642741316) (lf 16980386013) (lf 16980386013)) (lf 3490127)) (node (node (lf 121506572181645) (lf 7526983236581629083676) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943859833552900) (lf 7896107283534492270646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 130855172161606) (lf 16443613413) (lf 16443613413)) (lf 1135014318682636312)))) (node (node (node (node (lf 1597587) (lf 963877533244899358) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 94568469331996) (lf 352291) (lf 352291)) (node (lf 963880284776317062) (lf 116561655005256) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 140753461313646) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261243017) (lf 1135030259721961539) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 9297942726354516951070) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839167571) (lf 130851011411976) (lf 5839167571) (lf 5839167571)) (lf 139104664461525)) (node (node (lf 9346855575561) (lf 810727102998806544) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 112161460944936) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 129752439291926) (lf 53332287332425) (lf 53332287332425)) (lf 3522845)) (node (node (lf 118208171532423) (lf 6641611576436974796824) (lf 118208171532423) (lf 118208171532423)) (node (lf 833265998702641304) (lf 8265042160611307880494) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14967038111) (lf 140753327095916) (lf 14967038111) (lf 14967038111)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 1135001672419401772) (lf 10000375941) (lf 10000375941)) (node (lf 125906229469349) (lf 7527091322972686172188) (lf 125906229469349) (lf 125906229469349)) (node (lf 110514274869385) (lf 1008923970718318670) (lf 110514274869385) (lf 110514274869385)) (lf 16040943819)) (node (node (lf 42334217707533) (lf 83572547584016) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772016811) (lf 109961766567966) (lf 15772016811) (lf 15772016811)) (node (lf 102762089264516544363790356) (lf 129751768203276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577781943)) (node (node (lf 14161436819) (lf 1134986279256702992) (lf 14161436819) (lf 14161436819)) (node (lf 99517816152213) (lf 7822203208151649861676) (lf 99517816152213) (lf 99517816152213)) (node (lf 977398781112287384) (lf 8781623039076013375510) (lf 977398781112287384) (lf 977398781112287384)) (lf 3326247)) (node (node (lf 48929945329673) (lf 8264961083723387158552) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548445) (lf 9298167915131978907694) (lf 1548445) (lf 1548445)) (node (lf 106994141370981130044981282) (lf 130853024677926) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3441021))) (node (node (node (lf 4764917767) (lf 963877534855512118) (lf 4764917767) (lf 4764917767)) (node (lf 96218610196615) (lf 1134992876326469660) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772262603) (lf 6124994647185017716744) (lf 15772262603) (lf 15772262603)) (lf 1135037413930598604)) (node (node (lf 112710479093893) (lf 6641539514444890226704) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 9298122870339612098590) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 82473304375316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17248936159)) (node (node (lf 99516339658901) (lf 8264843990133075312664) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 9297978762848117375020) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 129753513033766) (lf 6510321749) (lf 6510321749)) (lf 3342661)) (node (node (lf 119309428007061) (lf 9298113859841822457880) (lf 119309428007061) (lf 119309428007061)) (node (lf 2097336) (lf 963869282075787316) (lf 2097336) (lf 2097336)) (node (lf 1876069) (lf 118760409858116) (lf 1876069) (lf 1876069)) (lf 878296495538143256))) (node (node (node (lf 40134926016521) (lf 639043) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825541159) (lf 9297915704756752678942) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 7305658325498614562824) (lf 121509793800333) (lf 121509793800333)) (lf 893033)) (node (node (lf 43432789794823) (lf 6641602564839673528336) (lf 43432789794823) (lf 43432789794823)) (node (lf 130853629116558) (lf 95668786282536) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804250415255) (lf 107762072190996) (lf 135804250415255) (lf 135804250415255)) (lf 3547567)) (node (node (lf 47832447000599) (lf 6641584554839210524696) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986675685277862) (lf 117659287601196) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832803997) (lf 140750776959046) (lf 14832803997) (lf 14832803997)) (lf 3473749)) (node (node (lf 120958896808076) (lf 9297870667660967264284) (lf 120958896808076) (lf 120958896808076)) (node (lf 125908377215173) (lf 112162400469046) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 8560262136579375169606) (lf 16443547813) (lf 16443547813)) (lf 900805692213452828))))) (node (node (node (node (node (lf 1138821) (lf 13087506460) (lf 1138821) (lf 1138821)) (node (lf 1288081174635470870) (lf 756690504540028956) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 7822338331541218279556) (lf 1135007169977630774) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 134154915053656) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499207) (lf 1008922871206674499) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825541157) (lf 774706002561171486) (lf 3825541157) (lf 3825541157)) (node (lf 1062970472097464460) (lf 8707691939896383438856) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7986913395)) (node (node (lf 96216999387271) (lf 94567664025616) (lf 96216999387271) (lf 96216999387271)) (node (lf 385041) (lf 98967321215016) (lf 385041) (lf 385041)) (node (lf 9076798002144061571222) (lf 135249863294996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178765)) (node (node (lf 118207768879251) (lf 9297915701458217795608) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813353) (lf 6715425586424339398702) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826911) (lf 1998964) (lf 1826911) (lf 1826911)) (lf 3473751))) (node (node (node (lf 2483101701) (lf 878296496611885096) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 7895990175650529263644) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 13690847308) (lf 48933166964805) (lf 48933166964805)) (lf 128108474212521)) (node (node (lf 7379454317793767399556) (lf 5829855753602429288464) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 828755251310133384) (lf 98966650126366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430134419) (lf 9445777875628221857800) (lf 14430134419) (lf 14430134419)) (lf 1135041812513980596)) (node (node (lf 79724190736521) (lf 100065222246416) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 11274928168) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441764553) (lf 7305658333195195957270) (lf 119311441764553) (lf 119311441764553)) (lf 3522847)) (node (node (lf 7896026205551489900690) (lf 8264925054926368129048) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 954858784151945262) (lf 1548459) (lf 1548459)) (node (lf 12987084341976450695256) (lf 9445480653445977653284) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 98961281540148) (lf 13221798021) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 9297978754052024352796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119310502109321) (lf 117661971955796) (lf 119310502109321) (lf 119310502109321)) (lf 8389501005)) (node (node (lf 112709673787531) (lf 6420169578360718196752) (lf 112709673787531) (lf 112709673787531)) (node (lf 7315234829) (lf 112160789856286) (lf 7315234829) (lf 7315234829)) (node (lf 119311307530389) (lf 7969669057857863204878) (lf 119311307530389) (lf 119311307530389)) (lf 14020102025498824900700)) (node (node (lf 46731190542357) (lf 138548129792016) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 810742496161595436) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 101166076067876) (lf 778323) (lf 778323)) (lf 3506485)) (node (node (lf 10330573028832560988180) (lf 918817892102406168) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12684992669) (lf 8264961099116549947444) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 8781713119864653971494) (lf 1876131) (lf 1876131)) (lf 878285499884830736))) (node (node (node (lf 13355786375) (lf 13423370312) (lf 13355786375) (lf 13355786375)) (node (lf 127005875364007) (lf 9298122869240100470812) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 101164197019656) (lf 42336231399437) (lf 42336231399437)) (lf 1957999)) (node (node (lf 7527046280383705464964) (lf 7822131135164449013776) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 7379472340983537303592) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 107762072190996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105473)) (node (node (lf 117110136348821) (lf 6420178589958019465240) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 7896125292435443646508) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 118759604551736) (lf 8389369941) (lf 8389369941)) (lf 3391821)) (node (node (lf 972878684850667656) (lf 138548666662936) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1614019) (lf 116560312827956) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 135253084520516) (lf 7852564549) (lf 7852564549)) (lf 107212584894488)))) (node (node (node (node (lf 1138823) (lf 819741998096760862) (lf 1138823) (lf 1138823)) (node (lf 10671538318) (lf 92369446043676) (lf 10671538318) (lf 10671538318)) (node (lf 1630279) (lf 117659958689846) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 130857453863016) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454789) (lf 1135023662652096579) (lf 92918464454789) (lf 92918464454789)) (node (lf 7046897705) (lf 94568603549726) (lf 7046897705) (lf 7046897705)) (node (lf 12322920488879339946054) (lf 8560172030501967134728) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16309182643)) (node (node (lf 6420178585566483398790) (lf 7379481334988652527632) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 335889) (lf 9297978760649094119464) (lf 335889) (lf 335889)) (node (lf 1777753) (lf 90170020102166) (lf 1777753) (lf 1777753)) (lf 3408153)) (node (node (lf 100615582834823) (lf 7527046284777389129752) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 98967723868206) (lf 12416639157) (lf 12416639157)) (node (lf 6376054863) (lf 129756868477016) (lf 6376054863) (lf 6376054863)) (lf 3473755))) (node (node (node (lf 2483200005) (lf 1135014319756378152) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 6715425576528734748700) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933166964745) (lf 117661435084876) (lf 48933166964745) (lf 48933166964745)) (lf 1049465172316979368)) (node (node (lf 13624254603) (lf 6641512492847125954576) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962452104) (lf 7822239229252087496734) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933972369477) (lf 101164465455116) (lf 48933972369477) (lf 48933972369477)) (lf 2023543)) (node (node (lf 9731948680) (lf 109960827043856) (lf 9731948680) (lf 9731948680)) (node (lf 93089501971846011145191444) (lf 8265105207707556298792) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441666201) (lf 107762206408726) (lf 119311441666201) (lf 119311441666201)) (lf 3260709)) (node (node (lf 1253401) (lf 7527082313574408159256) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 1135002771931119662) (lf 4094074909) (lf 4094074909)) (node (lf 141302345490649) (lf 9003056033251550101540) (lf 141302345490649) (lf 141302345490649)) (lf 3277175))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 918820091125661724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972888033719779464) (lf 138552827412566) (lf 972888033719779464) (lf 972888033719779464)) (lf 139104127639757)) (node (node (lf 86321394720901) (lf 702640711941718032) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 10603839518) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771141) (lf 129751902421006) (lf 134704738771141) (lf 134704738771141)) (lf 141304224653533)) (node (node (lf 86321931657363) (lf 6420169582758764707864) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 98967589650476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 129753378816036) (lf 1810643) (lf 1810643)) (lf 3359035)) (node (node (lf 101715094462613) (lf 9298077831044803428376) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309023) (lf 918833285265195060) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 129754720993336) (lf 1892515) (lf 1892515)) (lf 918841536031588368))) (node (node (node (lf 11208417415) (lf 13691805772) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 6420223629252828135454) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249124496039062568972) (lf 118756383326216) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 131407344877742)) (node (node (lf 1171471) (lf 6420223621556246741008) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 7895981175048344272936) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 127553281785876) (lf 119311441748167) (lf 119311441748167)) (lf 2105569)) (node (node (lf 7822230220957885309074) (lf 711652309242986520) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 954857684640317484) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 118760409858116) (lf 8389369885) (lf 8389369885)) (lf 3359055)) (node (node (lf 1279072875734867988) (lf 6641539521041959993372) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 46734412161093) (lf 123157382692916) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 118760544075846) (lf 16443580645) (lf 16443580645)) (lf 10201096216)))) (node (node (node (node (lf 1335435) (lf 107212987547678) (lf 1335435) (lf 1335435)) (node (lf 122056462221454) (lf 6715389547731715719196) (lf 122056462221454) (lf 122056462221454)) (node (lf 127008023060679) (lf 138550679928886) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 134156257230956) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001391241) (lf 1135024762163740739) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 7822203200455068467230) (lf 128104447402149) (lf 128104447402149)) (node (lf 12322920488879339913230) (lf 118756383326216) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 139104664576213)) (node (node (lf 783713206245908614) (lf 95667175669776) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282405043) (lf 9298059825442386935848) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 1228822) (lf 53332287348809) (lf 53332287348809)) (lf 3440925)) (node (node (lf 118208171532435) (lf 8264916047727113371672) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622761) (lf 7896026214343152943150) (lf 12416622761) (lf 12416622761)) (node (lf 1843423) (lf 134155988795496) (lf 1843423) (lf 1843423)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 94563234840611) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 98966515908636) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259970569) (lf 138552156323916) (lf 57729259970569) (lf 57729259970569)) (lf 16040960235)) (node (node (lf 1155085) (lf 684626313432203280) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 9297978755151535980574) (lf 11611234443) (lf 11611234443)) (node (lf 64327403610133) (lf 140746884644876) (lf 64327403610133) (lf 64327403610133)) (lf 16577880279)) (node (node (lf 12013707411) (lf 112159850332176) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 9298167911833444024360) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622395033) (lf 134150485868566) (lf 123709622395033) (lf 123709622395033)) (lf 3211559)) (node (node (lf 31337759301641) (lf 9297969744653746339864) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107741) (lf 117659421818926) (lf 8389107741) (lf 8389107741)) (node (lf 140752589668572) (lf 108862791794726) (lf 140752589668572) (lf 140752589668572)) (lf 3375485))) (node (node (node (lf 2617368583) (lf 918834384642531382) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 9298077833243826683932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874296242312) (lf 81372987424776) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104127590573)) (node (node (lf 112710479126669) (lf 6198817656675055681552) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062952877763674276) (lf 9298113863140357341214) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406084) (lf 118756785979406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153060608667254972)) (node (node (lf 117108525670547) (lf 7526974227183351070744) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 7896026213243641315372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 1359910) (lf 1728715) (lf 1728715)) (lf 3178821)) (node (node (lf 119309428007063) (lf 7896161310237346398232) (lf 119309428007063) (lf 119309428007063)) (node (lf 17181409464) (lf 112162266251316) (lf 17181409464) (lf 17181409464)) (node (lf 1990851) (lf 108864805060676) (lf 1990851) (lf 1990851)) (lf 13087408144))) (node (node (node (lf 40133852209159) (lf 117653516173347) (lf 40133852209159) (lf 40133852209159)) (node (lf 31338833174565) (lf 7895963155152276619294) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 140746616209416) (lf 112713566560397) (lf 112713566560397)) (lf 909417)) (node (node (lf 25840603750411) (lf 7822176171160722800656) (lf 25840603750411) (lf 25840603750411)) (node (lf 96218677297294) (lf 6715398561528040243240) (lf 96218677297294) (lf 96218677297294)) (node (lf 122610110881943) (lf 91269397528596) (lf 122610110881943) (lf 122610110881943)) (lf 3449251)) (node (node (lf 1237015) (lf 9297870665461944008728) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 7896161321232462676012) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101304989) (lf 1622086) (lf 15101304989) (lf 15101304989)) (lf 3375445)) (node (node (lf 103364630315148) (lf 711654508266242076) (lf 103364630315148) (lf 103364630315148)) (node (lf 117111747322053) (lf 109963377180726) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 134153707094086) (lf 15906676933) (lf 15906676933)) (lf 878294296783290396)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008893184392585246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 9297933718055750565916) (lf 417827) (lf 417827)) (node (lf 1035937878814244998) (lf 117661166649416) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 9003056061838852423768) (lf 15503777959) (lf 15503777959))) (node (node (lf 6198790635083801870468) (lf 16912769148) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 7527082316872943042590) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430150867) (lf 134149546344456) (lf 14430150867) (lf 14430150867)) (lf 139104664461493)) (node (node (lf 1140973581) (lf 7822230214356251344912) (lf 1140973581) (lf 1140973581)) (node (lf 16308953267) (lf 9298077839840896450600) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332377) (lf 130851950936086) (lf 53332287332377) (lf 53332287332377)) (lf 3359007)) (node (node (lf 118209782210711) (lf 7379481339386699038744) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 109962840309806) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 140753863966836) (lf 1826975) (lf 1826975)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 1135014320024813612) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 819740899323330588) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906183) (lf 14362001486) (lf 128107668906183) (lf 128107668906183)) (lf 16040943787)) (node (node (lf 42334217805837) (lf 9297843639466133225488) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 9298059819944828796958) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400632852) (lf 130851279847436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577650871)) (node (node (lf 945853788350218387) (lf 116557896908816) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322573461) (lf 7895990184446622285868) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008925627905540248) (lf 9002983967960930648086) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3457325)) (node (node (lf 48932092846101) (lf 100065759117336) (lf 48932092846101) (lf 48932092846101)) (node (lf 2072765) (lf 138550143057966) (lf 2072765) (lf 2072765)) (node (lf 1892581) (lf 140748629475366) (lf 1892581) (lf 1892581)) (lf 3473789))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (node (lf 127005338443943) (lf 8265096193911231774748) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 6789077433839769534472) (lf 13758980235) (lf 13758980235)) (lf 1135037413930598572)) (node (node (lf 112711552835717) (lf 6715326490739862650896) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763625100) (lf 123155906297886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9003002017000365523092) (lf 82473304375316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17181884654)) (node (node (lf 117108525703317) (lf 85772107743256) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633159703) (lf 900814488709169196) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 130853024677926) (lf 6510321741) (lf 6510321741)) (lf 3162439)) (node (node (lf 119309428007049) (lf 8265105198911463276568) (lf 119309428007049) (lf 119309428007049)) (node (lf 565315) (lf 1008905279020580916) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 127556503011396) (lf 7047258181) (lf 7047258181)) (lf 918817891968114712))) (node (node (node (lf 79790579942186610048679940) (lf 1597518) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751782921) (lf 6641602572536254922782) (lf 2751782921) (lf 2751782921)) (node (lf 130305886822541) (lf 91268592222216) (lf 130305886822541) (lf 130305886822541)) (lf 1056877)) (node (node (lf 43433863667727) (lf 6715389541134645952528) (lf 43433863667727) (lf 43433863667727)) (node (lf 3154485265) (lf 9297942731852075089960) (lf 3154485265) (lf 3154485265)) (node (lf 118211661586583) (lf 108861583835156) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 30238650327047) (lf 6715371531134182948888) (lf 30238650327047) (lf 30238650327047)) (node (lf 1107986675685277846) (lf 9298122878036193493036) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16980353229) (lf 1769560) (lf 16980353229) (lf 16980353229)) (lf 3539285)) (node (node (lf 990895282651824268) (lf 6346436651858344083484) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 117111478853765) (lf 9298077847537477845046) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 9003056051943247773766) (lf 15369543845) (lf 15369543845)) (lf 963856087936163868))))) (node (node (node (node (node (lf 1204357) (lf 1134996726765027356) (lf 1204357) (lf 1204357)) (node (lf 1288081174635470862) (lf 7822176177757792567324) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8412634141899923931268) (lf 116560447045686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 135254426697816) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370119) (lf 14228414548) (lf 110511187370119) (lf 110511187370119)) (node (lf 2751766537) (lf 7822194193255813709854) (lf 2751766537) (lf 2751766537)) (node (lf 8707854107422429315212) (lf 7305793433487435923464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577896691)) (node (node (lf 96217938927759) (lf 9297933711458680799248) (lf 96217938927759) (lf 96217938927759)) (node (lf 3020234769) (lf 9297969753449839362088) (lf 3020234769) (lf 3020234769)) (node (lf 9076770979996205891734) (lf 140747421515796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457297)) (node (node (lf 87421443301511) (lf 6420241640352802766872) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 7527082325669036064814) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 2015350) (lf 6510338135) (lf 6510338135)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 11275624488) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 8264925057125391384604) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1135019264605536332) (lf 57729259987013) (lf 57729259987013)) (lf 128108541542600)) (node (node (lf 1006739467) (lf 6198790635077291409424) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468516) (lf 9297969747952281223198) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16309182611) (lf 8781713103371979554824) (lf 16309182611) (lf 16309182611)) (lf 1135041812513849524)) (node (node (lf 79724123619464) (lf 9297978747454954586128) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864357) (lf 1134999473396236328) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441764505) (lf 91269531746326) (lf 119311441764505) (lf 119311441764505)) (lf 3178789)) (node (node (lf 7896026202252887867526) (lf 95667712540696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 963865983540903982) (lf 1466539) (lf 1466539)) (node (lf 1585337444088922204) (lf 8560118002699601379364) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3162487))) (node (node (node (lf 7231862348606289805445) (lf 963869282075697204) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 7822320292945868685340) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595131529) (lf 123159530176596) (lf 128106595131529) (lf 128106595131529)) (lf 8389500973)) (node (node (lf 95118293049483) (lf 6641530507245635469328) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 9298077834343338311710) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510599237829) (lf 91268994875406) (lf 121510599237829) (lf 121510599237829)) (lf 14020102025498824769596)) (node (node (lf 46732801155093) (lf 5829873772398985314328) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 7822230229749414133804) (lf 134702591025301) (lf 134702591025301)) (node (lf 778315) (lf 1343524) (lf 778315) (lf 778315)) (lf 3359031)) (node (node (lf 10330573028832560988168) (lf 7822338305145354944536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16980091053) (lf 100067638165556) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 107764488110136) (lf 1925351) (lf 1925351)) (lf 878287698908119056))) (node (node (node (lf 10134610055) (lf 954875276826345539) (lf 10134610055) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 123155772080156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551661581) (lf 107761266884616) (lf 59928551661581) (lf 59928551661581)) (lf 7449731119)) (node (node (lf 7527046286980976582794) (lf 86871082516496) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468943) (lf 7527046293573482151976) (lf 7449468943) (lf 7449468943)) (node (lf 103366625961301253300994070) (lf 108861583835156) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8658067553)) (node (node (lf 117110136283269) (lf 6641539518842936737816) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 8265060173910305767468) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 129754720993336) (lf 6241820701) (lf 6241820701)) (lf 3440973)) (node (node (lf 972878684850651272) (lf 6198817663272125448220) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1630403) (lf 9298113875234985246772) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 140750642741316) (lf 7852564517) (lf 7852564517)) (lf 954846689523949592)))) (node (node (node (node (lf 1204359) (lf 878301993499017246) (lf 1204359) (lf 1204359)) (node (lf 122056462221454) (lf 9297915703657241051164) (lf 122056462221454) (lf 122056462221454)) (node (lf 47834058006599) (lf 9298122883533751631926) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257863) (lf 134155988795496) (lf 15638257863) (lf 15638257863))) (node (node (lf 110510650499205) (lf 1135023667417153620) (lf 110510650499205) (lf 110510650499205)) (node (lf 7046766601) (lf 9297933719155262193694) (lf 7046766601) (lf 7046766601)) (node (lf 12322848423038629232654) (lf 108860778528776) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 1108019665060905138)) (node (node (lf 711647915559436422) (lf 7527055287578597376016) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1369119578441187344) (lf 900812289685913640) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 53332287348821) (lf 91269531746326) (lf 53332287348821) (lf 53332287348821)) (lf 3424537)) (node (node (lf 118207768879239) (lf 774702704026288152) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974313) (lf 9297969756748374245422) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376054815) (lf 130856380121176) (lf 6376054815) (lf 6376054815)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 810742501865848876) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 7379508363183486566428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 9298122895628379537484) (lf 57729259986953) (lf 57729259986953)) (lf 128108541313192)) (node (node (lf 11476787339) (lf 6715299469142098378768) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 7896026205547059920926) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 1146892) (lf 64327135158341) (lf 64327135158341)) (lf 1684411689229664342)) (node (node (lf 9731932296) (lf 9298059812248247402512) (lf 9731932296) (lf 9731932296)) (node (lf 93091568025198314593337380) (lf 117659019165736) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622493385) (lf 118757322850326) (lf 123709622493385) (lf 123709622493385)) (lf 3309861)) (node (node (lf 13745439023113) (lf 810731501045317656) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 7896161322331974303790) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474265) (lf 9003074047650059616292) (lf 141302345474265) (lf 141302345474265)) (lf 3449251))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 7896125283639350624284) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 138553498501216) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127639725)) (node (node (lf 95117487743109) (lf 7822122127965194256400) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 1134993975838097438) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 130851414065166) (lf 119311307415701) (lf 119311307415701)) (lf 1153060609204256988)) (node (node (lf 99516071190675) (lf 6641530511643681980440) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 134151425392676) (lf 1810635) (lf 1810635)) (lf 3391803)) (node (node (lf 119307280507029) (lf 963853888912998424) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 7822338320538517733428) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 130854232637496) (lf 1990891) (lf 1990891)) (lf 107212048023568))) (node (node (node (lf 13355901063) (lf 1135019264605519939) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 6715371534432717832222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601153036) (lf 127552476479496) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 8657952877)) (node (node (lf 25840603766799) (lf 6715371526736136437776) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971431) (lf 8264916056523206393896) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415315) (lf 129752305074196) (lf 135804250415315) (lf 135804250415315)) (lf 17249050849)) (node (node (lf 7822230218758660702340) (lf 7895918115857467949080) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 963864884029276204) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 129755526299716) (lf 15101305045) (lf 15101305045)) (lf 3408207)) (node (node (lf 1279072875734867980) (lf 6715326497336932417564) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 97926681079912863791333380) (lf 9298167918430513791028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 127556637229126) (lf 15638241477) (lf 15638241477)) (lf 13087473688)))) (node (node (node (node (lf 1597579) (lf 954849988058832926) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 774704903049543708) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 112163608428616) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 140753327095916) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187435657) (lf 15033172035) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168335497) (lf 7895990176750040891422) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644899552838074382) (lf 127552476479496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104664576181)) (node (node (lf 783713206178758790) (lf 9297942718657935556624) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 7896125290236420390952) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 118757322850326) (lf 53332287348761) (lf 53332287348761)) (lf 3473693)) (node (node (lf 118209782145171) (lf 94568200896536) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 100067235512366) (lf 12416622745) (lf 12416622745)) (node (lf 15101321375) (lf 134156257230956) (lf 15101321375) (lf 15101321375)) (lf 3473761))) (node (node (node (lf 11074084997) (lf 11544059948) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 9297969746852769595420) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745161) (lf 14227767374) (lf 57730333745161) (lf 57730333745161)) (lf 15906726091)) (node (node (lf 24740957921293) (lf 7822104113566684741648) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772000427) (lf 7822320294045380313118) (lf 15772000427) (lf 15772000427)) (node (lf 64327135043605) (lf 9002749775282748817420) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247)) (node (node (lf 12013723795) (lf 9298077826646756917264) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 138549740404776) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905638600) (lf 140747555733526) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3260711)) (node (node (lf 48929945346057) (lf 7527091320773662916632) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548469) (lf 9298122879135705120814) (lf 1548469) (lf 1548469)) (node (lf 140752589668568) (lf 118758396592166) (lf 140752589668568) (lf 140752589668568)) (lf 3391869))) (node (node (node (lf 4764852231) (lf 100060793061411) (lf 4764852231) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 963856087936253980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 9002677715489687502856) (lf 1663051) (lf 1663051)) (lf 130307497500845)) (node (node (lf 112711552868493) (lf 6346391609265000529936) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 8265105202209998159902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117540287063797563540) (lf 129751902421006) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1139544861982818492)) (node (node (lf 117110136283283) (lf 702645109988229144) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 8264961094718503436332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122060556353738) (lf 118758396592166) (lf 122060556353738) (lf 122060556353738)) (lf 3195205)) (node (node (lf 101715094446217) (lf 8265096191712208519192) (lf 101715094446217) (lf 101715094446217)) (node (lf 17181409464) (lf 9298077846437966217268) (lf 17181409464) (lf 17181409464)) (node (lf 1990819) (lf 7969885260326791331908) (lf 1990819) (lf 1990819)) (lf 1134986279256612880))) (node (node (node (lf 22541666230281) (lf 117653516173379) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 8264898036627138740254) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871693) (lf 9002749773083725561864) (lf 130305886871693) (lf 130305886871693)) (lf 1056879)) (node (node (lf 43432789794827) (lf 92368640737296) (lf 43432789794827) (lf 43432789794827)) (node (lf 130853629149350) (lf 783718699374067752) (lf 130853629149350) (lf 130853629149350)) (node (lf 135804250415303) (lf 8707691946493453205524) (lf 135804250415303) (lf 135804250415303)) (lf 3482023)) (node (node (lf 30238650343447) (lf 6346436649659320827928) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 116559775957036) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 118760544075846) (lf 14832804045) (lf 14832804045)) (lf 3391829)) (node (node (lf 120956816359564) (lf 7895918118056491204636) (lf 120956816359564) (lf 120956816359564)) (node (lf 125907840344261) (lf 918834384776822838) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 135253218738246) (lf 15906676901) (lf 15906676901)) (lf 774708756574732316)))) (node (node (node (node (lf 1089541) (lf 10603749406) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 6715398554930970476572) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 123158724870216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 9445777919608686968920) (lf 1908841) (lf 1908841))) (node (node (lf 7379382255801213173892) (lf 16912449603) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 810734799580200990) (lf 128105521160357) (lf 128105521160357)) (node (lf 16309199059) (lf 135249057988616) (lf 16309199059) (lf 16309199059)) (lf 139104664330421)) (node (node (lf 1140973577) (lf 98965710602256) (lf 1140973577) (lf 1140973577)) (node (lf 16308920467) (lf 954855485617061928) (lf 16308920467) (lf 16308920467)) (node (lf 48933972287513) (lf 134150485868566) (lf 48933972287513) (lf 48933972287513)) (lf 3408159)) (node (node (lf 118209782145159) (lf 783709903281045528) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 7896125293534955274286) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 6789149506826970382372) (lf 1843297) (lf 1843297)) (lf 3195235))) (node (node (node (lf 13221601413) (lf 810743601377476654) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 7822239228152575868956) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125705) (lf 1135024762163740750) (lf 119310502125705) (lf 119310502125705)) (lf 15772246187)) (node (node (lf 81000834017446539126980612) (lf 5829873768000938803216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 918821190637289502) (lf 1417261) (lf 1417261)) (node (lf 102762974726246480931749908) (lf 140746884644876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1112522164304265398)) (node (node (lf 1220629) (lf 9298113855443775946768) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 95669054717996) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008925627771322520) (lf 9445705825730765193238) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3211569)) (node (node (lf 48932092846089) (lf 9297978751853001097240) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 7527091336166825705524) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 8560262118987189125158) (lf 1925349) (lf 1925349)) (lf 3506557))) (node (node (node (lf 9597689991) (lf 1135014320695902262) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 116558702215196) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 7305586267904576503816) (lf 15772246155) (lf 15772246155)) (lf 1067481769849749676)) (node (node (lf 112711552966797) (lf 7379409277394614468624) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 138549069316126) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 90169885884436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17181884638)) (node (node (lf 117108257235077) (lf 9297861658262689251352) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 109962706092076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389402717) (lf 134151559610406) (lf 8389402717) (lf 8389402717)) (lf 3293511)) (node (node (lf 828746454143238280) (lf 117657945423896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 581699) (lf 12080234548) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 129755526299716) (lf 7047258149) (lf 7047258149)) (lf 918841536568459288))) (node (node (node (lf 79791760605864921497911300) (lf 138546787237955) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766631) (lf 6715389548831227346974) (lf 7046766631) (lf 7046766631)) (node (lf 1062970472097464516) (lf 9002758780282980319240) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1056873)) (node (node (lf 87420906365067) (lf 7527046280379342618640) (lf 87420906365067) (lf 87420906365067)) (node (lf 385069) (lf 7822230227550390878248) (lf 385069) (lf 385069)) (node (lf 135804116066455) (lf 118757188632596) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 47832447049751) (lf 7527028270378879615000) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107986675685179542) (lf 123156845821996) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832738461) (lf 1900648) (lf 14832738461) (lf 14832738461)) (lf 3359063)) (node (node (lf 1302559) (lf 6420223628153316507676) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 963870381587415094) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 127557845188696) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 1008892084880957468))))))
set_option maxRecDepth 524288 in
private def p29590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18062f58f6a8823180424584109f17173c33647a987ce183c220841c89bf08843d444db89b6153426f4f898bda3c1a204c3e508113e1e2bd81f69f0b18a47c1c5bf0cd93e062f68f7f8c1a18a27bec5550aa614027bdc3a505e93db62238f6c9eeb0f9401f8f749ef313ec1b881a49eef0d1c26886a886830d0419b83a88d631a143584f518d160ea23c7c60f07ce10f47a8475f86d20ea2302c3df06ba18147af878f0ebd3dd623e84069ee711ec23a85569ed317bc7b44f718d120ea27b7c22104d91e9e3d887a69edb17bc3164f1f8432013c3038f1e9ed718d432f4f698872189a7b3c3dd004e0fc27b2c6350cd93b360e68ecc9ebb0f947ae4f638e261c7a3d5c2bb07511d5e3d587569ec30864303835d04a93d760218f5c9ebf086430482549db7184476d4f5d888610227adc59d04213d6635f861308e11e3e3c7873889eb154c23f44f189ea13c42ab450985ca094a283c5070aa2142275ac0711d693d5e2938f55893a1412302c60509c6104a380c78f0e013d4e2f6862c9ea313e420f4f4f800e000c0d04f4d8006068a20cc3e708313a0e151844901450d5e035841c86a70d5c1d183529acb15bc3d9c5930b611ea60388e828f3f062c2cd85048d5f13dc20c45bb8b761abc3cf87b30f5106a60d48ce3037635920d4c1b9037e33aa0d2c1a9001e06926cecd9d1aa20cac6794f4b98a631cc1958c609e93087c01e82449e8f04cc0b44e438d26297a355c56f0a5e16c2353c6ab0b821a9a331c0130192390a330c6630b7e198239ec7bd0f4a1cf27a2c5fd04993d0e05480e09e831a1c3524f3f8b2e084a79ec36b07513cee09981a29e7338c41088f37826605ba79ac0a902193cce05480e49e0b0e8478287b49caf395c2ab4f2f82aa3cba137c2210c3609ba2dcc3e50ade15c420545b78b72152c2db474b8f5e1d2a798c3e50bf2102c2bd84d303f13cbe2bd81f89e5b0b5416e82b501c53cae05480e29e53127c3474f278152043a792c33702d13c8e11182b500393c3e0288f0e9e4338c41cc81689e3f0d6c12a4f1d8c2e19b2208c3df08213c6e18a83a89e33088430b85d89e2f04e427884a89e2b0a5c30b806304d53c4e14e82d29e2301fc394c7290f571ecc37f47418f561d02787c3df082201fc3aec75d0f621bf2786c00f0026043a785c2b305e93c2625c87bb0ef31ebc3bc4f078c1618a2782c7c30e993c0e10b8e7b04651b162af86c487df0f741f74f018f621d7277fceff1ab209cc6a54eff851209fc6a1422f842e08ba77ec061013d22e645c88af02fe229277dc60b0c4d3be63368ef785660ea277ac2b3015e043208eccaf023a3322779c69f0da53bc6099816a9ddf11642ae846a81d7167437040e781ce00140754eed8aee0fd42404eeb8b321af436f4ee98dba0dbc17d4ee7879a05dc1024ee5879e03f41034ee38d361a542ec4ee18766192c36444718b2a3b82236c46d0a8611c2770c6ed0dc13b7e2be86d482e71b4c36a86870be617620b6c16d000e05ca052c21f006e17ec1a2829d0495028e052800301453b7631d8460884301bc210470f8f5e1c3a210c3e709fe1864210462b8be20a543154edb84420db414c826c9db3134429c4ed7863a0ea276ac57709093b4e18a837a9da3004c0d14ecf9c4a294c05d8a1a9d9b04cc0d34ecb893a155a764c2b305a53b1e2fe8045080d1d663c787589d8b1ecc3944ec38d0e1afa3c1c60f1d811cc609a83a88de71bcc398471d8f061c7220dc3e708353b061f3841c9d7f185430e82f69d6b0f9c75a4725846e007237dc7250b4e1bec3ce4eab9d561c7275ec48f1d771bdc3914eb99d0e1ed275bc26f0c2e186c3714eb58c3a1072759c61b04d93ac6110826e9d5f04dc0d04ead826606823b6c76d1d571f0c3c84ea982c6055400e4ea782a2057c00e4ea58d161afa751c5cf0d493a8615982f89c4315ec7104e9f8aee135a74ec38307a93a6e30c8e9987ce108274bce810b4d3a561cc8e669d270f9c30e84209d23088430e826e9d1f0eec1ec4e8d893a1372745c3bd07b13a263758c349d0f1f0c3b647098f421c22742c7b30ead3a0e30e826c8eff1f0c3bf47718e261e4a37bc6f70ee13a063db87928f071f0c3da46f58dea1e0a73fc57f1cfb0eec0fd4e7b8eb21e3c3974e7987723972715c57f1c5539de2c083c903f539d631a865c9ce71d0c3d787ba9ce30acc17b4e6f8c1a189a318c2b30cae08e416a462f8c5e16f43184e6d8df21efa735c0b51cd3190c72e47a38dee1e8a727c3b11c9d399e1dc83d29ccb0e641e94e63872e38ba730c0db03f5397e11182250751397615982d88e671ccc3d887548e271ee43894e5b846a0efc1694e598216084a72bc139042139561f483eb0aad13a624d84e89ca70cd47254e51827e1a4426c4e4f8ada191c3644e4d862a392e15983bf075139262b681ec9c8f0f040ad81f89c8b24a407e88de9c8707ec0fb83c102dd39062b686c69c7f06241084e3d8bda189a71dc727022b1ec439941138226003408a4e39826600723dbc7b90f6d38de3e1871c9c6b0f4c1d1837a9c67150c2494e31872a38be1db83d29c5b0efc16a4e2b81be38a61e281fa8e3316242c58acc8df31be438c4e27997619c465e4e259c4a2da405c89049c4b02dc05e89349c4716242d34e2182ba07e22d5c5cf0b8e08440c581890d7d16a62d585410b51) (ReplayFast.packedGroup 6 0x15a477050b587923882237c45908dd42ce2c985b49ed717cc7b550b18b2a1b8a857c779097942b61318378a157022c09750a98c8a1b22853c3af0d261b1a852c39107a5428e1e280d303ea05340ac8081012a3c8c84050a18ae216c284fc0cf213d12be22c874f095e11a284fc0c3003940e605a9038a13b17d4204509b8ea211a284cc0d7025d425e2ca86e90b6542563228468a127076c2d950918626416e1d7905b0d8d423e3a58720a11b185c134508b8aea07e2841c3c521054226250813ca10f098c842c10505e9420e2ba9036a103034c0fa82d905a6056483e507f85a641f62fb824aa0f70ee437583d8a0f30ee41ec5077893a140a83ac0d31ced41ce3488350a0e3034c0fa43318ada0cc2837c459092541b6034801ca0d71704816506980be045a833c7bf0ee61682832c0d705b1418e1a386a6a0c33aec249505f8b2e38fa3a2c3b91f150cc618983af0d26052419887450e861be43dd81f10d9602d432182d8a0bb050c0f6505b9ce60cc282cc355074e0b527c5c6ed07b13d667ac86131f15415e0b281f8a0ab0edc1ec50538ef212e2261c4c30aad41462ba8da0a09f0c4c3a650438b26410a826c3ab0ac602f40a481f0a097041c79f50498ade16ca823c39907b541163768e8ea087148c2d950418ed21c5a81fc61908391d463a887bea07b17ec123503b8f7a40e63b4846ea06f034c0fd50358e261c32819c2d320630adc32d502f8be61a94816c5cf0cb540ae1c68e2ea053010412250278dda0f6a812c25905e9408e1c8862e9a4b17c41234c7b8aea07ea62fc06f0835316e1c983d680b7349462f805d00b6316a62fcd2518f6016462f4d25809a013c0288d249fd317a47f441cb83963cea455c8b5115603f445250218be2407e01b8248a03b012c08f807c9c73019c71c501b8c12094a80cc13506413f260348fc8a02f01ac7d250158be218a2809c03d025d1e1e37b87869f8b01a47e2501187760f4a807c5c91f15403601e82488e731ce4211870100fd402e14385e7065601f439482309feb01047fa50098b36084a803c68906414016036836d1edd400e02085fb0696092a800c78109c93ffe01f84049ffb17f4022840a9ff702b476e4ff9857a0ea27fbc63d057913ce2e785bf0d5113b627984ed0aad052e0a582308a13180c2844ff5853e17c47f9c34304953fbe1938fee9fe317a41f74fef8bce08c27f6c45b0c813fae18a837c8e13183c1ab414b8e12052a382c61d04d502fe0008705017d3bf60e98efc9fd300ac160822e9fcf1de42a44fe58bf6092a7f1c54b0a093f861df8e5c9fbf061409e4fdd80c207440504fdb8be209227ecc5510b611bce3ad86f304613f5e15180a09fab017430485089fa70a242188fd08e771cec2094fd18bd208bc73d83f09f9f17f41254fcd8bfa09223d4c03704891cb603287a88e131c24396448982b60f042bf81f88907120c2a784889f9725044a1850f12793f261798fc78c2e3ac27d3c1331f4e3cea7e2c2f30f31131626584c49f870e4c1e94fc18b4a3efe37887929f7b0aec2ec44d389a6102a7ddc5c70cb53ee631e80ab05793ede3058fb29f6b15fc6d04fb38bd618a27d8c5730d9d3ebe1b481a69f5b185474c4bf38b3a084a55cc15702792aa65548ab902ee2fca554c17b02f22aa2792c2e304a53ade01c8e618bde101a6d3c5530b6936861dd81f89b3f0c5c09e47c386522a92146c28d1b4e09fc6cf47b98aee1ec626b87af8aaa12023d6c06508351e9660e817f17e91e8622e80b28f3717d420347618182007239dc7610e76094a146c28d04f636823ccc61704d51e3630e841e8f17088475b460580ba18123a9c1351e4908b62bf8e60842f085c1164233842e08ca115c217045508c610b823087e70f741f942578432095a209c3df0825094e10c82528e371d4c38d47738f361e623b5c79b0ee51d463cd876a8e071d4438147698f4a1da2383c7a50e0d1d0e3d787428de31ee437843a18f720e823b2c7b90ec91d3e3e1874e8e8f1f0c3a347898f421eb2000c7b1000115263c585488f0f1e342a4474f8f0e1522378c7890a910e863a783a080031bc400044118b9e197202bc057082135962918d649d0707747414f5f80ba3d7a1abc3e706ad3d1610f8f449e2b088478a4f1787d63c5a76ec3e91db93b962c88ee48c57184431542bd84460af2135c22104d509a6110826888c30fa4230424d843e0932125c21f0495091e10f82468493087c12442678442099a202c3e50809102e1f2840a883f0f9c20f4321844a0c82254c3eb0951091610f82449c830ed4720440787ca101a759c06d1d653e4e30c8f929db701b476d4e9180e23a42763c3e51d8d3eae1d3837a9f53060400e4fa781fe007216ec57b02dd0b5e16b83a505b93e9630a8ec09f4718d432d4f758bea3dd2136c29700c6088478a861705de09b27d0c7930b451cee3a8873a84db09b47cfc36707513e7604e8f9b800a0442759c22106ee3aca7ccc22106de186c13446638afe198a357c6190d5d3e5e3c987778f721dda749c0711d250bae10c82eb04a50fc61ee83f084ab086412a4509843214227cac06b1d311e3e037878e898b13142ab4f9387ce01bc27f841e9f2315dc26c441d87ce019420e4f8f8a3627627bcc1d51ef13d762f78f5c9f1b16542da4f5d899e3d723a6c7c30e9a0e827b4c60f1ed1)) (q (ReplayFast.packedGroup 6 0x48961858b7ea44739540b952218cd60bdc90fc61b234d487633286ad234d486e0ea8210a43315342aa8486a42f08948f052159cda434a909c2b707513ea60c38fa8a3b3037c8ec521181da2fca907c56d0d9148361e78206a4170c5c72552038ada0ed490181eca41314b40f252078a1a0792605c10b1815467685b87512339481637290b6a33303bc1e79198a40739b47205201842602a48de51ff80da09aa8fec59d1c7d47ee2c18556a3f3312c2898c46a3ef084c05791bca3eb1a8c1a851f382a6058400e51f1874e0bda8cec5690c9646728f7c19b042147b631a82d4a3d70efc1d3833b05a547a622e91bca3cf1e2c0348bf29f0716f47c149dd874e0e947de497193ba05fc4b851e5874e0e941a74c0b82120072558c2111cae069a4ddc9bb181605e455851e386321a3a5b3c64716cd29462b4856d14a1478618b801ca3bf0efc7258e5f063217628eec57707ea464426a51db9cda1b228ecc57f03f9475e3488354a33f1aec8cf51d582a600728e9c2f723960be28e8c45b08ba0af28e7c03f08a93ef672f8fbd0751473601e8fdaa39701a47b751c98b3246fa8e3c3a9066a0b4a8e2c3190751470e0bf8200a38317042de86bea30f461c1aa51ab877e46aa8dfc06d0f1546f6108821300ce04428ddc09d089d46e601f840aa36f004c0d351b580c6099a729c2b3077e394c16951b3815e0af28d8c0f10b22081a8d7c23d05ad46b61fa853309b546ae16a91a9866a0ea28d3c59d0dc546960b281fca3470d0c16b51a18cd617628cfc6b70bb1460e2bd9182a33b02ec237519b856e3fb28ccc58f040d465e1e280df05b146563348feca0af0f0482b519382fe163c10251918aaa11fa8c7c3bf02ca037c0fe50d18c8a43428c6c23b0559462e2b69106a313393c2b68e6d220d461e1d382daa2e70f040fc514385660b52851d17b2145402e016900aa283447c8c3513f876244fa7e9c0311fa5198e002866289d3161c27451038b1e450a82ec3ad20b93f460188fd09f5f04dc7d74f2580aa3c9286cc3b12281434e1da91729fe300c47f8501b80ba406a853c565214d425e1de90d8839701840e55037878a40da82bc57b20ad401e2b990968d5f0f9c3574e2187763882168c5f705a10cf619e900689a717e42694fcd808a3f32810c3bd21a53ade2c091028f1b0a848104447888e3ada038c0710f193d160228f44a30f167407591751c7e184c35f425d8cd6097473851858aba169a8a0c56b2281460e0fc81fb01523aa28c0c16303f941ce1da856d0e261edc0f690731c8145fe2b28145076a07b28bec25906f111ce2b58472a2f7034c86a51798b0e15842d251778b1e05e410244e98a1e13a28bac59d0dbd41b617b82f9015241b28b9c56d03dd09be034826ea2e315fc0fd44798cb23b7a239c0b903dd0b4601e82d104990d9623984790aad0d8e1b2839f06c53af62c88ebd0405448e2c6849b2246139a803c135200d134e02184d287e300c42f483f0a2df05e40bd8ab2a2db019c08b516b87320a921f7c5e907dd3916722890c87df00c41f75169806217a4117516780e604ba1f7c3ef1cf608ba456c2991f65228e45188ad028a231a451c149028e228a8b2c5dd07dd458e3738e970d91458635e8380825300ec094515f8c2619b20a5c5e70656052a8aece3b045d456e01d80e09e2317a40188f11045d45660018116a2af15b41da86c88e0b01c438251559c4a2342232c4650e9d454e2e185d10cbd45463088628a29f0c2403f514d8c1a1b8a8a5c61122953a8e751865ca2970a6431451498a4e107a209c05108253c6631a8f18a28f08f4169473f9d8a1cfa885c58b22154516308826a887709cc6a34439887610e4154514382f2080a779c57907863bca8a0c0bd03dd44fe2ae80bd03de4104898513d8c76155a89dc57b0162155a89cc56120b944de73b803b21dd066e0ca819b003944d6283850b093a14fa899c2b905f144c62ae846ea25f1a5c34e85d8a25b166c0ce8210a25717242de86a8a2531154226860f1d31449e2b09106a24b0624106420f8b36062c1075123891e448637b8784a23f166c0c58210a23b0664106511b8ac2441c88cc7710b49445e2c491158ac2441c889c7710b4d4446103910f9d5616a2886c5550aa61412885c20722133aac2d25107876202dc0f751059bba325c2148dee84bf097c1bf510387921b4a25ec49b0a2612f285cc581217143be2c090eea203056c1a95085874a096c84250ff80d6142a87ec5fb049943ee2cc86de9f0f05747c350d587824352770c55d20ce3b8287cc25906fd436e35e90daa1ef03b410450f584b23eac17b44ad895a1d3a879c5f1049943c62ba8e46a1df0f240fc50ed81aa07da875c6ed21bd434e2b990d2a1d3186c13450e78dca0f6a872c4a50279438e1dd8fc2a1c30ef436a46ef877a1bbc1ec50938aea0eec0fc86ed0b2a424c1eb50df876e0e5c1eb50dd80d2099a857d0af0f75436e0c8837c8b6716542d950d98dd60f5a86bc5990dc143560ad81f4a0e704fc83950bb87624134349871b0f8242ea869c6ef0da943462b486c8a19f096c131839aa19b1a2c80c50cb876e0f5a864c6ed1f19431e2fb8246864b0c940f850c59ce60cba821c56f2085430e1d283a304b2430617b86d906f542fe12385fb0bee1b5a85ec0d51cfd42ee32585690d9542e61e486d4a16f) (ReplayFast.packedGroup 6 0xf3c10046a98baa170c354533f812a04b299ec3cf22ed3dae75b8f6b21714cee16c804120f94ce60368502a66f15e477186d2a637052496692d8a41f0ed438987b721a6483c05a931a85d31c748bb42019c6e1d1c3a6820105d20d7a964c56d2592393a99ac18d04c60dfa4ddcf49205207d21b3c3a906ce0bd24b8c97113750cb6747832ca4471604911474b879a1d2a2fdc5fb0d494cce2bd81faa6630e441ca8320a64b4c841d44ad7a64a4a0a4b8cad712e14cbe2f582a6a6430dd49905295800a4a52996c0050006043a995c24b001e17041905329a58e490a993c03701394c96009800f02194c8e13a8d46a64304dc345c68b06410cb6186832c83ef15fc0ac81f6a6270e4c1ed50cb872a432a8f7c59b23dd47661e291d8a30315ec1e280d923014c0e0368eaea00707f480182d2a603050c98052eb8b363d52863d03d218e1b42944d28904094b6e22d865c83ef036c0fb51e98aa647a23a5c7210e9648ce189838724651b2e1d786caa50f16f42fb9286a5a70014009816ea26f43bc89b816e98670eec8f84b6796ce30cc3248b8096cf19145b34479878e11e2942c237262548961e383a89c934b6c72451b185a618d42fb865a85b7032c16d4e358026003c088432da44a41ec9129285065a2ccc53392f720f20ee43728c4f25a638dc56e8c11079a46c2196d225250a2ccc1dc82b30752397c93a81191cca38d498186e5065a299a3a8c75108dd0cb693a8bed05664bac1d4831106594c0e98182b3244203ac8ba86690d16176419086310472004c00380e305a538d61dc8391260e47c436c8e34a63f0e1c1b0531d8aee155c23a84dca637190c16b504f8796413a344c6890d494c661d68143259a417298bc18d06f94c5635e8f56a5af0ed496b531381ba0b4a988c68d094a0c82987d2c50da14c363729078a36346c4620530b863a0dea984c313065d4c1e12c8e70894f129c3475305863e0ea2981c5d500360c8282dc6930aca051c82d432d989e278c0a1832ca603051c52e52ff875e434297ed2d91cda429a97dc21f04420a9a97cc03301c54bde1dc90a4a5eb0c6c1be432d875a15b41968e48a5e705e40e252a381e2440a8f8c39107a945f63338492a04b096481282fb074e4a8a87cc20302ea43e48be86d923e1093e12791d581da0bd238ad1d50e290ca61da8328a5e3128424f83209fef0bc47fb52ef87220f6a71ac2591c694bb607591750b56457a975c9e3070e3042751c5f31d454b8e2fb92e2a5d30c6c1d452e78566397416a92e5807a17c412552e3806e092a970c5ed0c52172435252df8be20b5a194c7130f6e39241948e40a5bb18448e552db8656390296cc3ad0ace05240f64e6b876a15b438987b71cd50cb638a871b0e861f0419686c9044e190c16a52d7a4da39b48685193879a464a96ac5bd0d494b4e1da856d0e221ed4735d0d31cd61b22968c18106414b3e38981ec9f9f01147e752cd8e2a1d0c19652cb8bda1a92964c7bf0df24172963c007001e0272962c2d905aa00f47f252c3807a00ec1a641ab8356077a8d0c669234148f695d923d01c94b06793806b00be113a95fc00302d53bc6778873ca57b0be417b80691e4d4aee006800301c94ae600b800b01c14ade20181671d3d4ad62bb84870aaa137294cc4231fe149d6717839524ea4a62959c2b901921e8256bc17b02ee2b5a958c5cf0b8e1afa957c525093a4ab61fa8e9ea55717cc32e52a38db24a8a954c2f107514a9e111822105ed4a962cc86e2a01b0f048d281652019423e847835e8e7b0d34945824885931cf416452a385de0dea950c49d0a4a15dc1fa84d4a53f171c32e529d8332064c00e529ba52e01b417a5299861a0c2c577529785f20bd4765c6171edd31862bb8eca84f331bc631827918c14a5600181109fef02bc7fb5293a4ae00cc00680e0a5231c4c883528f894a155a946c72123ab1c3c0e24663a0ae0f042bf8489045a198c8ea9172a01b4a2c806834ca5170d342fd8350a5131c8438781c0a50f0a9c15680631d6147468e883a8a50b0c145dc528380ce0682940c3cb0e9948d618a9234a4ff15dc23f526b8b36067410a4283850649ac632514d8c16453293ec4a50a0549ee6c284b11ad540d681a81c8a4f3159c0a281eca4ef017c03182f4a4eb0efc93a839507a549d61868b32a46f0efc11e9236a4830efc11e9240a4e70efc34e86550da149c60068266a4df02e40f5526d876a11ca935c28f04fa36c2934c3b51c91499e7b7806324cb31ac931c11f1991498680291cb0419497e2138c8e994b320413f8ca4a3af0ed48eb5247816a491a92ec21100ce084a92dc3bf02c203640fa5259813a495c01a81f4a4af00cc04e525580c20682929cf07229a18a2928c3a705a5493e019809ea31f15ec8c7524d8c523c1c30686dc85230a4414582811a850a46631827518c10a0e1488283050231ba148cd590522318a925c60d0d7e1704314524986760ea27cec05f1f39491e37c90d2a48b0efc11e81610699490e03081a6a48300cc169523fa11a43a436e523d800e069a91dc2f905ea185c91cc0631edd3f1e0318fc6a46f03641695235833a0df2919c17706c146962bd91a4a463000c133522fa1d23a44133806d0a0d475e7248e41027e475a8f3c59d23cd48b61d38354a4571af43715229846a0b5a913c66b0dc5477e335866923bd))) (q (q (ReplayFast.packedGroup 6 0xf6a449c3cf27491fbe3f78517112550ae00d800b078a50aaa16c0d5090150ae069934102de07d2243c643090d50a61e481fca84f0e341ea5425876e0d42a11c1d50a1543b62bf90ec98ef368c13e8c76a843025c0f3541f8b023952a0ecde708ce32fa1a8c315071a0d429a4d3490f7d0de618a838d06f1506e3b885a8a77b0a5c7b7429185224ef2a0cc7930f6e429a9d5c1452755048e0ba81af042a03b409154178542092aa0ad007111616dc37293f3a7e62282a09ce2b0cb9504604d8628a81f19143238832a81b1664281473f85821cfc7f453d9a7463ac22f1c5e327b1502e16193da9bb3152c0fc473f8e7e0c3a40dc17702f6206a6ebcdd7085a10dc2198dd8a80316642ab4c8d884a10ac6464f0380623c0a259c6e70965324e2188c92a7ff35b46bb842918d932462c583cd1921366636c8d98a7e712cc402488b8aea4fca259c4b32802222c1f483eb27fa16b42d78556a7fb0f9c9fe8d7091174ffc1f38d7b084a222c6c95409884e35faa03c14519d54ff621193fb8b96170c313525f886a497a9fbd3f724d11a6634c90d8a79f0f3c9e7509b8ada426c8ab53b98f461a02259d3fb113212cc445d3fd1b1112ce9dc93ff1afa12cc44553b990ca500429793b8a80b0edca01c315071a41caa00c89927f715b4a0093fb27fe500c3c987130f6e434c2339156a80715b4a00c87d0b4d4ffe1f28d6aa7fb16bc2d68e54a7f71e4c3db915707ca1c4c86980b50c86120c436487d8b1221f29fcc0990c514fde7369156a7730f941f5856f2772135c9fac691027e480a9dcc3e507d64ee29f9c5951ca94fc605a9215a42a455a259c4b10966480a9f0c55524fd473e25b83f29ecf00cc8e745dd8bba10d49f08f66a7df18d431c82f8940f16f42e3865e9403051c0a18a0692f72bfc500814512f5490e0e89242a7db35241438c6ca7d731b408f8ccaa7d30ecc323855f0d914f9e1dd91829ae34f9c6be4ce58c4229e225ac4b519ca12c467844b5896a12cc6b853e79afe10ac6ba53e59666188460f53e38f26388a9f0c75727813fce0208ff29e3f0a0478f42d185a204ba9efd20102414f7630782aaa7b718241398f251c7645a29ecc2c3045d4f5e0068460a7ab19148b153d38c92191c49b53d1877607d23d7c5770f5e1372094c03502514f3e07793caa79b0ecc3239162a797162c2af86e726954f262c59162a7770514934877127754f1e2cb8210a78b05dc773838725193c0e2f48f02a7870efc72592130cd94f06027827d00fd4efe1938de2a77b35146a9cd5304ee31929ddc50f22f14ee62b784d484eb09d463e53b787764cca9dac5550a9e13529d9c57709a93c0e78183f2a763018c13548eb91d601e44bb52bf801e4afa9d7c0d705ad39ee73d83f2a75b192457953ab83d61dc42d14f979f2e168a9d4c177079a46a28c3c3bf046a461a9d3c56d0b423a047204f63a4d23d8c10253a5a0ba3d8c8bb53a387723f0a9d0c59d17e608440c08c0aa73f1584468539d8c1e10627f6c64d1fd94e6e329869b0dad418607e9060a7331bac77550afa14e1a4c8575397875a07b28a2c069228949be2b5926ea3870f348e143d787760f5a8cac2bb232929462af8a50a2730eb489c44a7863e129a953c0251a8d41b6953906ca1030f148404fa780ce3e9a8b1c55f22c5107e27c841ea7274e4c0745395932e145c5bd4f8f8a423e3a9c9c01302d54dfe1d881ee9fbf003400180e8829f053c7ef4de98bde37a2906c71322fd46e62fc840a8d3339b485b468f86321a64347491392262362651c0ef2419134e26991e4883f01bc20f4c91a6c2169a23ec47d237122c69bf88b09917375c6458c91194513662aa854f09b14e461e186d6a71f004c00380e4a71b09cc1438c7ca717160436b5389889e0f941fb85d8a70f02bc1d45385874e0c548e951a5878246929c1c23d008d4dce9b9892c862f128418b538180f2071a9b6c31926d924ae21a8dda916324ac4584de9807e10226ebcdd71bd210a46fd4c91884e32426ebc42f086a375a9bfc5210a3622da7efc4a51fbd0d3e2f685f1069d4df61e1912f0dad4dee1e0921706a20d3c10f91f2a6f315fc23f537782ea46a29b3c21f26cd4dd605c89e8a6e7148445d4ab981a2007218bc31715714dc62fb901e9fbf0c5c7ef536f834a04f2884c58b2212080a489c90b2326244a52ac55f0ac2157452a536d8d323ca28fac55f0aba24da264d1f50a2e148460e434b9f9a135c1a584d4821b0014001810c89871324261536ba34e3e4c1084a618abe15842ad8a60a6d30264096536784420a929b2c71321b14d8e1c782ac9bdb37b46ff842f192941661df9058a37317d48dc530b8d6e4c2a08dccc9195e046c63553619d5608128d4c58b2212081219fc33f23514d7e4c1852116254d7627d8210a6b74d1c4ef850f13b14d660bc8d16824332bc0908c6aa6af0e9c1d28354a45b17c42f68f2d05ae0b5401d922c983714742908c1aa6ab157c2ae8ac6a6a70f048f0ce5f23c20ea29a8c0650259357617382e31ab93f2e2cf8fcaa69f25cc28e8ad2a2e303548b8534d8f6e42da9a5c5a71d56081a615c55f0aba156c615528b9a2e31b40d78ceaa3eb277c28a89c28d0f0d44343928b23e94d263b985a8a68f145c28e8c449257147449553458b0e13928dbc00d236d4d0e2ea85cb0d7d4d062bd90368403) (ReplayFast.packedGroup 6 0x196c00d8e6687cf076402b80170022043c75083e71992360c2458d748fbf0e3476947d580ae0ee40ec85cb0faa0acc73293a323a51f5602b85cb00224f623e6c0d305a51f2e0bb8c908f8f0e3484b478d8dd61b823adc6eb1de51d561d892788e070e347f546d79f5e0ea2146d2910f250a161468285051209cc6d846a9872e44021f5d0970dd60e4c1f545d58732425a1f5c1d90dc2217c36e43e98abe0f9683393e881cb1bac6c44057907203941f2943300ae4ae21f2c0e50ba2170c1f483e50a9611fc32e86a900ae4ae46be90ef0dd60ef42e185d51d6e3ddc1ea405781ca0fac40d842308c607642e183e700160f946b58d751b06015c6a382491c62093202bc1191fe200c43aa875b1e021c0c02b8cc9024a31ac028914e8d53170c07283e51036172c1f3850d0896113435493f925711aa63f786a88cdf1b9474543eb87d20f9424087d50905039607291531b010396072867b07d5039607293fa87d707643388e0c81cb17442e183e700160f9400b865f07d6113c3378d47049209c404c80e50dae19c40ec8cbd058a1e3236bc1d90ce7384c33a8e0a8cdf0fac2e885c30cbe076436b87cb0f8e19bc70986731c1519be3e586d70ba2170c32f87c707d619e40ec866f1c191f2e37586d68f1b07641f28de10016005c419882508ce02640728cbc8daf0f941f383eb0896143440a88990dae1b94450886d107221f477043eb87d60f941f3844d0f1a351c2e885c30cbe07642e5800b002e18a404c80e51c4e0b0441c47c780160f9400b90b91c2e03a4a0e8841197d1b5e2e885c30cbe20b444c43eb87d611242e885c30cbe1f7c005801701ca39dc005801701ca17442e1865f03b204843e687cb0f8e02f471343eb8ba2170c32f85d510b60eec1f590ef0b021b5c7bb83d287d7172c2e1862904e2216c1dd81190892174432f842303b20f9c1f283eb1be2384c6ef8c99004e014403f83d30dfa452c08a85091b7120b61f5882d1c2d216e005801701d211240974841858e20ca40ac1d908e11f3ea09865a8917122c40a884101de1f3a429d38d1a8d20f62b2849b028e42ba00dc5c30036002c2ea82b305aa0ea48d59331049520a61db94269047506c89c480f8a3a4eaa1f7c2c307dd20161448d468fe7041c10947ef87d20f94a0847d58ba2170ca0a865e83b31fcc0ec87d51d161fbc8dd88988fdf17442e1865d0b2a39542b887df87d636023eac1d90fe91f1642785a08d530c2c3ea43eba81e20f4324887083b31fcc3f785d10b860fa41f2888b03b24de4a19865d0b321b6c75b88650a72122435441d991161fbc0ec87c50a7e14dc1dd85990fde0f9c1f583d907a61b64a1147c5911615ec7108e550b3214f20ecc3bb03b215ec72a86db07b107661f3888b0b8607643e287ef0a72166472a941f100a002c3f982491a8e1f7c00d801107d63a3c36c850b034240ac41448058776006c2ea8099202238c409693312552216a3e2c5cb0b860f9c1f28097089e18a40fec399202107661dd87f30fde002c00b80e503b24fcc1d481fd1cca005c2e887f3057a0bc45f982ef111622641dd87ef0a1a0f9c00d801107d614e42cc941f0f8a1b6428581a107223eaa3e2c5d10b86197c77583d5072a208ca0786e71c2d07f64458899002e17443f983bb27e60ea415e82f117e6214c3f7800b01ca07642e1865f0a1a15ec71085251caa07f436d813f18660f5485c83831102168c3ca870f0f8a203c0e247c5905a1f120ecc3bb0b96170c1f383e50c52201422781d903e94fce1dd801b0baa4ff4402933120211fce3f993f30af6395436d8e8ea7e750b41e285d10b9619b415983a927fa222c3f785c30a721664a1b87ef11160f142e885cb0cda0acc1d493fd0a7e170c00d85d527e620149988e66a7fb006c2ea8fc31cc60c829f9c3c501a607d409782d720220a747f9486589a243ba3f9d3f30fe6172c2e183e707ca206c432844f0c520ee4159801b0baa399c99883a890cb0ee415985c300160264136812505a6399c19f824a84db0ee4136481b8b96170c313881b10c94fce2e885cb0cd91f7e2e885cb0fbd46ee9f9882d8dce22823fac6e50dd64fca259c7f5096620b2402c5cb0b860f9c008800b07ca46ea3f9c8050ba2172c336800b002e1fcc07182b30ba2170c00d800b0baa0ee416c82d30752196c84b93311ca6092a7c5c6eb08f11fce9fe83b91f161fcc44c53fd88f21ba436d93fd113146ee31491ba84db3c2c1368e66a86f507c32d542d87d20f942bf80df090144fe324913ea57317442e183e907ca4ae42408483282b15f432e54118afe50b29fed433100a12cc450857d1ca91fce25988a08fdf17442e5866d05be4ff44328d7d07ce35d4a0a889927fa172c2e183e5089a112c3f986290fde09c414d84e10e773554304805d0e751fce2e585c307ce0f94a08844a8fcb1bac74547df8cda1f6e0838bf28f8b1f143f987df0fca46743ed54098ac250da42dc5d1002e160c1d4942b0579206e1f383e51ad650246ba480f9036216c0bc880ea87310bc64453659f7e168a81ad279028a40d29a1c7690f2d213e9b28792905320a442782291071223e33284929103157c2ae887090bf16649a148538b12162c40a482391021fcc42f8853111e208c2c48147278950de2d194358ee244e2a19c57f1ca950c62bb84dca85f1674108917506e2)) (q (ReplayFast.packedGroup 6 0x359e15982f504c60f1c6b392e91101359e1e382b31dae453a667c599199d356e1d3831d12f535668bd90809a9f143c7d34cdf8b3a395a3f7c5670fdd00be01791ce991b10b46464ccf83224c52666c04f215d331e1dc83d489ab15bc26a4cb78afa4e6a656c5ed1e8118de23b863690bf17c442f4cab8ca2466a651c6e727d12ac692e8ab098ef0eb4724489d878a400a443d1b72479216e2f5928690a316749b5484b879a48ca41fc5990dc63fb48c148378b32460c36f482f86162bc2415c599104f0ef40b9478d8fca201a0b9c6eb02e61e32403c55f166d20067ad915317e51fae89287908fb30f1c32c90648f9b0f143e646c39aba1b0a3e9c2730512370a361ccc705ca333a316c3ad08e5175e2ca86e08ba714548bc45cd827e4b3a2e2c5290b6d0b1698f8cb3058a0b0c65543278626416a142c32b104908962c58ee6844714747d442218b12168a10fc581285103861d993d4816f162c651401985623c1200ac4c11ee50026111822500120ef41d44009864e1b0c05b88371cbe0edc1dd800900321fac32387d280131b0c05b8e5f07760edc00c8837064e17342e282210bae087c0ee83990d4a002441385d309b63db477f40098b8a175c35285cd0012087c00a87d901c2025c316864710a220ac114882e8033002400c81d702d102de41b83d3016e087c110828504e217342e286288fa7087c428889d100d02de19383b70776209c2eb92fb259620044258009043e005441f933701c21f643e980b7195920fe004801902d2087c44e87ea8fb30b141618cb68d870c9c42d888707b60eec1db87d90d8620fa44ec14318ed20fe2e282210bae087c352883f104d1b0e110821f106e1b0c41382c318f209f46d247d98b8a002400c85d7043e356479086a50fb220dc1618d508fb3087c3618cf10fb20b0c6a746c38d86227263bc2c319bd221e1ec885b844608941d483d110b6087c11082908ba722742e9884a90b70f449b38826907f216c63b4327864e397a417c221043e36b413f8da2864f0c9c2e682710b8a087c11086291dfd174e3498886864f45ac41383bb076e0c9c6ce8800864f174c11080090446175c10f801525f620bc965881b01c204946b38d4d1ab6365c17a8ccd064e0b8c41f4d9d87760edc004801907a20a8c1cc8f21109617142eb86a5043e36743f581430cfe33b28b5c3bb076e08840048019043e209c1528d591e4220043f5884b0ba617140a1865d19dd3566110821f22d520be2e9881b0bae087c6598d671a9a4c7c965882f064e365a63fc51d280d216e143827318fd09e642d93fe84ef09e46ac82771a950ca638987b7065239246a25337812a4d9a656ccab064e32b23fbc0f319911f6641787d902861fda98fc2c505823532985c313263d4ae65a186dc85f30acc17c83c507520c6c18e8767018e036400e52a998162fca94ec60f1f294a469e988ff0c8a241a4bdc2f912f60bd2946c0e3252d485e26f8e70990f323464340e3801a000c07151f38aca1bc28f7c5971eed12562c6840f092947868928710a3bf0e641ea4fed85763fb28ddc1790a2e46a28d1c1070419468628b85a482e705cc36f515381fe002a63dc3bb0aea31ec8a981f89573084c92e8ab8a33f161c7d451838d721ad42ec515d8a2e45e28a9d3c721463cfa3b3c2b30ecd453e1598ea10ecf0bd472e876705a5452e2ca86ed0dbd44be94682049ca31c4c3db92691ca21b1a892ce371dc941868308ee48b6715d42d9475d86da46d212ac02504ee013c8ae825488271824209875d278144060488087003942be13e8508a14702a401d800a8dab3f349b8848282e7184c36a863502e5427e035841aa0db18d430a85d89fe3120c7a28d469f7b4f2c1ce91629f53156c2d24fa78936161c2734f778ae216d20c6c183031a1f527a6c58b26c2168a31bc6371c7302b4230400b801638e2791c00b27cd3c6600593a09e03002c8f74ee380164dea754c00b26f93a9e00592169cab002c8f04e2780164d4a6d8c00b266d32f600591f298df002c94e4c6980163ea2633c00b2341198e00586629817002c6054c638016477a619c00b1f79277600589dc9687002c8cf4ab98016460a55bc00b20d925ee0058f188337002c0cd48a180163a9a44cc00b225d222e0058ea89103002c84f487d8016428a438c00b1f4d21b60058f2290cb002c7714173801605ca2ecc00b0bb10076005801c90bf00dca0b485b90b631a42128c6690b710cc2168d689083126c41cc565215d20ce01c8404905b1efc37c9138904b20943238645168520965eb8649169d206e2f5865c902b4bf455b47f58c220a6c91c44d5893a148c26a47ef828a07aa392c00b05b20b5405487248fab002c0628ab88ec3002c06687608ef328044bd4767801617dc78c45d1800e3d322e5c00b261646822e1c5c318de09f46ac45c3851e09fc63144b3820e4492245c7790ecd0fae2cd87f287cf19d46c141f19de614e20dccd63037233a202bc59920ed006e2cc850080230ed40f8400b8036205444c805700220ee42e885cb0b86002c1e983eb0faa398c1cc862904963bfc25980d3217a076632d82d68037006c37581d900ae00442e885c301a642f4808942b27a2196c8d141d98fea006e83c8056802f16743c6401187ce205444c81d90b3a1e348dd80571c560ee42e885c30022005c5f9907b0222) (ReplayFast.packedGroup 6 0x1f24406857b20ae3cbc73e880b016a1fec40880c9003a16a41f183df0f221e543bf870f268a072435688090722097a3fdc3dd07c215743f4c5a5268611aa272c3df07c203b41bc8f2310e613942d4437982ea003c03580690fd205bc1bc88588fd30f741ef8d69099e35da273c80309ce1bd63728e8e89cf1df41ef83e30b0e139c37a87950b511e163c28bf28fcf16cc40b47e38af2209a3e8c59d02e51e1608193788f030eec55c45499e0a368225cc0b508d61d947d044978a92200c25c889f092e207a272c76d091d125e2b283e307be1e048ba86ad092e161c9a286f50f2a168a24bc0eb0cca45d435684eb07c60f7c1f088790b1a13943c286f72422125a3c0c56507c60f8437287810b0e3f023c0c4eb07be0f847ad8bf310f205d407691228efb13ac44b44b98d56156c2c383dd07c61df475b86911f2e12e23bec55b07c60f843728fbf1f511aae275881d0b673d6c73b90ef21462fca2a4c4eb07c60f842c7924726a61bd42a4855b0ac61ffc44d88690dd642f42b3c32d0fa113ae89084ab0efa1aac27585b30ffa1e042b3448b87ba0f8c1f0848a8b6716cc8004781a12614ea2d9c4eb0dda4484355850d0ace14442d987fa8acf13ac376877d0b661ff2275d1210efa1aac275886126c213ac3f191210ace0f741f1937b0f011f8e890877d028a05243f490eb108d1e063c084eb0efa11c4332876f10ee0f7c1f084910b2203b45f988188f0313ac3be86ef112a11c4332912107c60f7c1f091f30ede123443b44eb89d61e042c791210ace452c35687dc8f034484355851110c513ae3558863224214443f38f3f01da44841ef83e1278e05d4891856707ba0f8c8a586ad09d61e043bb84bb028a05243f190eb10891f9e238914b0cca1ab43f38812a24322247c6c6ed0ade3e32800d14b0d5a11c4332887b0fcf0f8c1ef83e10b1a123489084e48fbb0f8c1ef90008efb4bec9c5938925f614ac3be928725f6148c3ee477da5f6148c3be87dd902e4bec291852b0fce0f7c8a586ed1dd613ec27b885902ee344a3bed3890fba15ac97d852b0a1a0f741f184bb0efa1c6c3f6938922fe1d54377874510754e2e9e384fb22951f769c492fb0a46164c3768f7710ce159c1ee850d07c614ac3ee814509761df438d917f0dde21ba9c4d0451005122e2b1846b091612ea9c3c45b0bb11fc61f183df0fe14df68a6862690a32fcc80b8850a6f303fc44090ec9fdb164c7f653719132007420184d6a6cf140c30c83569e130f741f190a70d263c229b0c5111121400691190009fcf07e40fd8ffb0989220e7f384ba8f630fd43d8869123ba4ed432193f11dd91fc6911878109cd1aae9b093c702ea4dc41f183df0fe21aac376914b0b6e1714356850d0a6a22449be936709d51aae9b887f10ada4d842cb86ab278e05d41f183df10e61bb48a585b70b8a1ab4286888309d616349bc47f18fe24dc29bec56d07ba0f8c25d9287828a1fb23f8d14b0d5a1bb43778595250e0f741f183df10424f1c86486ab0b6e05d42ac888d0a1a14a429a88950fe213ac0a2878126f71ddc25d5379a4461e029b8d287103e31ec401536b8b2e15d42da53678efe1dd29b0d287103d4d4e2c783e307c2144c8f98781248d4cde2ba85b0a6671af47aa53158b2a4282943d28725f71bb42db52e9812e04ba965c09703c14ae635e8506a55319148ab509b8c8a426a943c5350fda14a494388912552156486452a98b1e488a943c529250e16442c78876a50f1e0428692471121414e8298548a48f0f8c1ef817909cd48f62cd9076839301dc1c581c8a34b0edc78d425586ba0952806c2cb067d0d365a1821482cb46940b283c1201a0b2c1a64b17962e192457652338dce4b5a911c3e107c61bc2901c3b522c51ec62bb92031c8204fc3df92470f61473e28e90a710721efc2a287730445466e5f68c470d26313a1f8c03107e143d61c890f49fbb45fc28e941a82e70ef42be81729793368c7ee4a47a34e4a942e84a2f803a05a40b780c7266526ae9dc87bc92a726ac517895302922702517c143028e291a4d5ca2f135605145e44d67851208c2004c0091acd05ce0048172904f0024413482b801220aa41bc009106d20fe004883e9003002440050a38012428a8c1c009257144060049100831b00240c6506d801241b28b8c00923050be600482f8a2d700249544ab980122ae263dc00918f51c9600487248ec300243b047d580121f522e5c0090b95002e004800a9e4700247914f1980123c62780c0091e013aa60048ea8a2a700249c44db1801236c265ec009197931be004922298d300246374c67801231a2605c00918cd198e00486629687002460548a180122d0a0cdc0090335226600488a09117002444c48818012222a438c0091101219600488708de7002443245d98012176200ec00900390fc61f885e90de53d8602c8f609ee33dc43694f058a960842640c287190131e613e8c789cbf00b4782400980120ee472f514f8ade14ea857c3c122e142062ae8c9085bb0b740fa47d38fa63542832c55f1c45416e2af9067214d400e1df8f1a9fdb127429185049fcb08e48a14fcd9f9a010426d47b38a521eca7d3c23d1d4d0a9e1558037054d37666ec82109e43019c9c381109e0b04c40a54e4987924e2a6d6c3451fc9368e0038003034d367689c877122b92c862c485871641)))) (q (q (q (ReplayFast.packedGroup 6 0x200c3fe8e6720f238ac3728c4d101227243228fbd01e2273a404c803189a157c3e5880d18191ff62c58c4d0ffa2504626855f10060eec2c5901107b21b943e593cd101a2d52401c58b10060ee483c86e5189a157c2d387931cd6298a401c58b10061ff4401855f0b161b9c9e68a190b4e1e443c98e370e263b9c82e8b5520562d22401c30b16f9122e4a08c4d0abe2b642c588030916204c37388090b4e38ac3c88b9f1c6e4f5477383af172a40ac5c54813a79e2502245c8030b16157c9e78a250dce0ed42d387910f2638dc38987b71dce07b482e8e41172a04fc2458b8a9023290482e8bc2901b162c9e683bb16f60acc1b380ed1f7a190c32291971859202e12c902501da43e2404c58b279e4f3459e4803a79e268a3ffd06518791ff69e689928ff70ef400b86eb22823fdc7a891748fe33cfc108818116851fb687790a31ced1fa61c890108fcf164433380fd1dca3aec837474b8e963b9a3bec5391b251dd61dc8f1b071a228411f91e4817f157c05f47638c26457c9e18315256100a638987b700511bce1e780fd279502fe74b90b68053053c1da856d24d207bc8688131005202fa378c245207a3f3230cc84f2309108630c84208d5745c43bd414f8d56053c3be856110f6162491193e28d9f1af438146ab8cde1aaa35bc6e507b11aae3be86e7113d1aa62bc86f30d9d108674c842109d701ac10644e789ca084a25fc5790da61b3c1d186530c9a22848c18f29181512261de86eb0da511ae35b86e287c7128c8f143e1a34e12742ce86aa829f13ac0a7889687bb166c2739008842b166c0aec19b0429053e0a7880282b70f74314414f82ba053c0ad889f0fae12fa06dc0c901b600721eec5ed0bd639220b1c3f5276a12020adc15d029e056a0aac15521dd056e0ad90b5113d056e2bd87ed0a2e227c4158890829f05740a7815b0af6157c28683e307c239f46d087ed0a42145c4318891093a05542cc8557103e02b42c588810de2105c38f90771dce067c42e415b8fda1474444414f829e3884444414f82ba058c23184ab097e053c0ad884d223e0ebc40f858b27a9056e255815b096a3ff4354414f82ba12ac25f851b02c6157c28683e307c21dd486a814f016a0f74244874e87bb157c1ee83e10ec611aa3bac6c10d4d058e71084bf223e058c244c58b103d058e444855f07ba0f8c1f0886b0afe12243a78da1109a1dd40b144bf9122143c4444163827e1a4c25f414f841e062c0ad90d5029e0784054910110c505562cd849d02aa058c804913b0336007420b923c8fbb39fc8518da089730f14838448b8d2250920aec15d1006122c25c889f0faf1604415477b8b3212740cd91a70d570854975850b0a4a405a2b3c59b201239dc87784e7a146084225cc15d1121122e2458890892f1624770448b8efa157c245858b24461e4c37385a089171df42cc855f07ba0f8440f83bb157249744448497109a198c43586f50b521e4c3b2909487bf1af491a43d7a40239fa1bcc4a5032a054c6cf41c98b3205ca0aec8030efa07241bc83d70972122c877858707ba0f8c09f815d07be1fec433448b83920de41eb84b921de04fc0ae8e77016a122c44444b98efa12e427383e307c2161c9b244b989d60f741f187d710de226c2c3855d097204fc0ae87fb111912e6275889b0aba161c1ee83e10972168c3c9876508d602ec41d83c503e912e6275889b0aba161c1ee83e109710f5e0e48e2107ad139e275855f0ad221a21ebc1c906f2139c1eb83df0d561f9c8778e77027e02d41ee83e309761dec3b485b310223bbc40943df89d61fc4442856310d10f5e27583d70ab215046158e470fd2226a1ebc7dd02b205341eb87fd10410f5e3ee814d02b204fc1ee83e30ffe12ec3ba877f02b605340ac84eb07be207442488090ace073437283d687bf05340ac83df1a9e05d440f880989ca08323ffc8170ffb13945f947dda7a20334060881f18ce1522273c3790392139c3ee87f18ab6157443347dd83920de4273858f0fba1e442d147dd8b1e0f8c1f0874e89cf139c2c784eb07ba0f8c1f0889b110a21a48778563027e220a273c58f07c60f842738e4722f615643a787dd0fe21ed4356817502fe1c0c86f8855240a20c2273c6c10b1e1fa461587f102fe1ff4273884c8ffb438c42c47e989d61fa21bcd0bd06f11fa644284e71091139608180ff00390de60e484e51c420de224bc6f50acd0de624b857f0fd2205c0fb8e7d01920de23f4c77d0b0e125c3f485870afe157c1ee83e31b4204fc3fdcf9709751fa6410888d03ee156c2bf83dd07c60f7c1f08da11cfa04fc064887f0976319c3ba820d1d0e03b424744978efa227c2c3857f0abe1fc40bf83e107c6157c37887930b4a1b941dd8c5b1b42216409f84968f932d0c10645678aca3c22273c3dd07c60f842b2869320a513960e484eb09ca1b942b385871c4243bc09f8497111113960e483dd07c63884877813f0efa161c444855b09761ddc3c985a0892f0f741f183e10ab6220a1bccc671eb507260e487ec84bf040c88e41c99006139c3be8497077605e40ba81c903f215ec2a48816839305d40bc86f50b0e0f741f0825f039242f41bc8817102215ec2ae8e7d016a1fa21bcc17502f2097c0bd820d06f23c8c444425f8776058c01d88171e0a07ea0e4c13f02ea05e437a83bb02f6161c272820d102e) (ReplayFast.packedGroup 6 0x224923868b24260ea48b882cb0c4a0aa210cc391072a0e6478486a70b32086436c85bb1b0518ce2cc85e18f163a4499c45bb872a0e6433a8d7f054649940898e35181908662cc84e1254a361c2808e910c2a36146aa8f650cda1a1410c86071b0218cc2f085baa1f338ac1dc8d7d133a15ec8c08f2f03f207ec51780c70af612741dc85990aae491c34590f8933b306c4ce507f9cf2478c16a4d538b7e092a145cd8b04fe355a13acd53051609d2632c59b04223c0405884f0837b0acc1dc907f1cf106a60d48c5318ca06f463643ff87fe40ca7ddc5bd1f75485e80b92168503358c63582811aa9383615983b91cf24d0c9f7865a8ce719cc338867b1c1940ce81982d6933b0c144ce524fa4ca0474071924ea68b157c2ae89cc952b16a43c88e3712ca162c7738b8517263fe45cc496592ca2a524cec9a10a3626727f9c2d31fe64d0e16c85f705a54c4624e8f08a5d73b5c81e4a91a6220ea24b2ca9b15223fe44b251e19242245c49d893f11d2234c8f092d8a18b03cc0778acc8d97431436552c5886e10c464452b3832a0c82943c0fd1c91088e111877122fd1fae3f58e228c9f1664327865518c645c437151918ce2360a886c54d2321233646688c51dca22fa7f1cfe3221a141c282928f082e10543d0903d01ba0fe490c525f9b0619c46c04cab8db232aa7e0c6a11f81491e24e850100de3d5291ec53f1af93aa62be8ea8995732ac8b8448f8b12116424752359d02388a919cc0b107d489695093f5255d488e793921181ba1e823cfcbf30316166c9b3879ea40b17c431351f3a5fa30828f1c03d1e5522c62cf853f116123966ba8d7f084e10bc6b5803918d5233e1fe845085b706140c78e4710da0b6a458c16d116122de45f88db11ca4bf447448b19162228c67547a18f42032c00e48a39146233c45b81431239238e2c5858911c5473e15b82d8a283251449e891f1ff222ea89dc58920dd448e16c82d7008221b277cc5bd0b8216fc1908ef89c93162c9a544f389e63922890ccc91f2e03c49a7511d98c62ada882c63b0162118287cd21308c143ae4d390e98a3a2ec286acbad01e22a6a85acc3517aa272c7fc8c28a12b3f148295093864217247b74fe38a9a3f8a846c94520e3247c853893ca0cb24f44a28693123d40c6818893ca0a70c541c0503d8cae19442ec47a18f420072818c51d117540962af855b127d112e20a862308954006882925f287237527dfc0c71f7d3fe60a391ce9f372d9471a8f9a9f9b44f46554fc188024eca3d0c86d0f413efe06c819a9f533ad47d0d0171ce13e6e7cd816e9c8f063c7234897818e225a7cbcc370a3a27427a8c31b24493ca62ad855d18513c261e2854d094a38a40fc80d902dd3bbe92e886c9d77166c1098211032a2d0a752d4190b4d3a6684690e925493a5e97384ada29a3eca234c459095a11a2723c1850039376637389449b4b1b9c56f4d9f90da0ea26b4c58920b5353e16982d70bd640c2640c69313b131161c28982981b49741e281112402001451793d0864f0e1c1934bc39902369237dc58b0df602da5d7cf3d1d492e7e4ef913917d52e2e3f2814e96fb1bac0a74b75a0f6053a5b2c00f000605ba576cc0b257922762c084890dd60ef41598cc7244a3dc409a889c93ab004c09a8ff8913b160491293311139227e9ad8c4a91374d6c3be489781b2007244ac0770716071a448c6550c9e176240bc58901e61ffe333906e829f31344a0814f06162dea0a7c745189625040a787ff11220e64808881691230c341858aec8fff312c37388910ffe25040a78e95176a0c045974891829e38847318827111b1a9c6c24889830205346ec48858e2e3c62441c3ad03dd10462e0841090ff0acc1dc8e7905a617dc7f98fcf09b521ee0718f2690f3190c90c4877a05e4b12439c5352141209e4138bea90df0fe424140db81b639fa413c6931889205e3738941102e209c43747fd8b161ff2437c589279a2862148c71d1dc90a0e14882830be2494a435c5c90b9e218e33691a68e2f056406c93d0829f1c5c6264001829e00022ddc14f0b751c5e431848b0e2e21a62b890c88ebf0ee4159875f1ccd1c5e4a08a630ada30b493680b90e2e1da4322846f1879219e1e68177028a3d8a431d045091521862f5937c90bb15b482e48598a36275242ac5891879213e5a192b2909b482c72681a69043162452b448b8916312a409c6a71b21122e2458c4d1042204c4ef48478b12273a409c59d108e1b9c40987ff87721ffc53148138dce250440b858920ca4f343c98a19272a1c4c91992031fba4e9c8699269109a190c5ba8691016a04fc40984d92569205e40b8a56909b462c9368b6490932dec34c8c2c8fff39ac3c987fe9043313424589df0b3a2084423c781108b4d6c41dc5391af920c622b8492904320845314827a3122dea410c6e7128230f483287930e261edc869917f24d249b47209157016a04fc348864310422ebc40c8b9e90431b9c4a090650f261edc8ab86430e26434c05a926d22fe199c4a080f30dce41943c88e870b12124c22b8c451daa30b240fc7130f6e434c9348e4122ae02d409f881d8d22190c40cd2b51daa13661fa853d09b1205e8c48b6e90272dbc5b290650f261c4c869917f016a3b545ba480d8f621322404c3af27a9200e2b08a648ffb1624565448b989625042458ad90b16)) (q (ReplayFast.packedGroup 6 0x35f4674852502de1cc415b873f05ce0b8c6c18f1d1aa91cfe48488d9278a242a2eec6cd0dca01640ba8cc9085e0b8c8e48d54885f243c46c90811215012e02183990d9a016415f859f26e635f46648c6b0a7e012c68a8e45115606bc67484d1099e36146b585e5086a10a46bf8d7505320a7c27b8d551a8e361c12ac60704a9043601385dc8097332427c8d751c8a10bc2148d7f1cc235aa021c6cd04e20164086823700860a5c01980391aaa32bc6b58d4719920b8c39f404387321b347a78237021a09c402c82bf119a108c6a38cc91a2a31ac02588ab1e2206bc6b5804319d123361cc86cd021a0e5437280590b3e4dcc6be85a9199214fc3c88793230238dc38988ab119a44e448c890912361f9c46d46cda25a0ee436683d2a05b199c89d4725846e479c87c82a48d9b40242cd83b9072a084492e819525722a4439292c10336480405893430aae0ea4366902ca5834a54804502da05a4cc2787cd751e1e31aa95cc59b042240241d383b91e41499e80792a49b870a3c13e8dc2a49f142c2928fa89fe7476406f8ff29ee342e42c08f70a4234a84957834702d147b633d8e16a38f14845ce50c5a18a2eac87dc0f115313dc67b888909e6b21b41694ef59dea3cd416950938dce279283fc3b923560f5271dc51d18512bd615b91ec95db167c89a850102ea14347a647898a3a312202cc05920f11d9e7738b968e6f38ec2f146b3a2be43ea342c6e717791a0e3738c48818f1b9c59b406985660c841d4406387320aaa02cc06300b2031c0c7911f05660ee43418e7100d23c9c9a18cab25491a0e0318059018e063c1798e63223e0acc1dc85990db24cb434181bd0196391c18e8a9107260dfa341ce9500b10c7628585050a5a3ea20c7cf0b1d420ee40c7839304c6436c18e831b24221d9a0c7c3b91d423c2c1b3861705661a0c81e84a3252e137c0c7860486cf0acc94283668d073a847858e6305660ee473c82d501ba0d9c94b824b001e3be21b3c2b30c62096c60593050f41031e06393a300b1031e03180591cc6447c15983b9152239941b3932d037a3cac06392bd1e4e391c03586058b321b642854367877239947508f0b0c2e499a17ccf0b04c60be21aec007046e424a18fc2b3077241fa02cc063063e167c02c8599245640ac1dc8e6707223a5c89682b31dae3cf41b38c0b07ee4b049a1431f80b2018c1dc8e6706ba0acc18f91ab067e471432b8aed05a50c7e1dc8ef71cce0d742cc82b315220e6c318928519564a94605831f0c0a403428585051f5201ac21f8f270241181678590cf0f410d761598ebb250a03748e3839a84af474c3188caa80b3166403182b30772167c02c922b0d7a469476b8c0b2686399c136912d1e7a1d7c6c383911f3e3c9c03584231a2a3a5c6aa92771aea170c30240598772018c77b82b305be13847338af504da3c348068d1520d6361c95282f31aaa01641ae860704ae1cdc3c486b30d061a1419083391b0941ae35a86d90d724cc48e9500d80ce3aba136cea104da499257ace6707723bdc375859905661b9472c821124423aec0ca8fa11c62496c920926124aa2bd27d0d00905660ee4918832120d61c9279ece6705660ee479e875f06ce3e7c7d091349fc722640f34fc3a64e3bfa7cec6d9201e3f8a697c6bd0fbd26164a4897f25ae261257acb37141a4b5c58d4a6d8e0a48bc0c892b8901f16242b0880e8f1b29b41128af4813f260c28e8b2880c7027c03181130b36447c7ce93de89eb06d4697427b8bd64b7a031c78d013e018a08ec54b09e9018e1dc811d24ca00cc0318d5504f640346b1406380c646d47e1809ca01b09cc13f8d471afe17c4806824a8f1b027c804878d0dca493a997c3a7027a21b28e7cf65239d4c8e2cc922a99b3047c66c52f99aaa4c8c6b1525598d609f46aa44d39ffa134a918d11f225a0e6c1e94215a4d648c410a524f95f61bec53c409f8772027c1e952059e5e225a1f3c3e71afd135e01c803509ad473e8e7866ca3c701840329076a1f300cc00182370f160b5c99790329fa7157c2b08a689e2716648df82ab0873453421c4eef9d6a3bba784c2d92686196a777d3dd0871111642d86350dd6196a21cc2ab240a0a9210cc2ab054a17c477d409f843211142928399057e3bbc089811d24ca3a0c14b829d006635fc04f867b00ca36047ba84389dfb10a46b54eef84321114292859b2012084490092951dfa0482668c3b90b36402492e8211032a4a544368724933b334408f8c728897305456f93a913c911161dc8445252a044c71a859b24ba48044368f13024111161cc859f043214fc15f9265052e0a7421f8445087333246aa8d471aea4f6c6b54219933a12742558219072a0e441cc83b91e123bbc089811d24ca022414b809305460a7421c92a107ea4ab43d0833d0896484c3368731059e19ca21cc3b9057e4be46be8d7f1a8e004c15a8fd324aa0ea46b5868b0872141a784c3991e124a54089859b24ba480404f81209fa310cc7e84f09933a127410c8399249e047493280dd013e0184032940c9ddf0ee42cd8eee933b0e644ce85991e12044c87c51218db2141a87cc399224235f2784c3b91ddf4024108819527be024c14e8eef033602a4169499d933a35f2606d25524c916ee64089e484331bac1cc8391072a43e41dc8599043212742bd91811e5e18cc0fc81fb145e) (ReplayFast.packedGroup 6 0x1b642d487950e1e1e4c3db87911c6e16642ae8d530c0a24bc0ba8f1318c601cc6688909038e1f0c0e14d838fca24a41378e310db22bd424e85990aba0e446a98605125e067c0cb8c1b077221c48e785bd0b8e185c32d8fab05b109be57a859926461b8c6c18c6505ce09bc664463b879e18ea57ac5a90f261edc3f28af49acf0edc69782610cda18f478d4d539dde020c81f8fa52549334672086c718df0ebc4f644b585c612d2632cd8305ca3552631c975188b2a9c41189fa98370bfc53e89e91046258a5e4c6450c9226625bac6450c922a3a57ace3115912bb66ab82e51b1d2b2618e8a2910464aa45c74a938a423062536d1c7134d270e0738cae848321c444882d905ae0adc43682410bb124be1e78aec9253167c91e491b92ae43644c7490f817202ec50b463f8c7e0ea2486c5892309242e60d8f8f138524264e889731dca269a47fd35d1b2523b62908c1691bf0f147f9435d80060d7244ec89d043d058e2bb816282ab14940aa48cd83a22f2226bc4d7245d22de1e2920486930d2492448b1870e3112455c50f233d20f62c493cc8bbf177c6b34165874e0592289c51310790dce1b993028ebb010c5ba45e5852e1d72017c5e5005d1e867298e6686530ed4194414b8b163ef2016c02d02951de60d6877887930f24637477b808623fa369c1431ec51b461e1888b0da518ee2c58f4d0b4605dc3c89125180517769ea85891525151e2d385a90b12147456444ff847e38b227ec6d924e645c225ac12d1b063f1c6aa44a3817e42dc3258547207510562ae855b138d0fee28e8a5e86f32dc4621869914b10c764a692a913510a0e4c390d91299095e06780c31e0108561e1869d0da105762cd8379042a033406084e502b908562cd837909ce05861e0816103e9063e74387fe80d3166c20a84fd09fe155c8d3863b0cd9010e021907880b34cac94b4043842a4e8c02182151cc6447c37282b3077216643758e6500b2063c9968f0d037a032c95e8e470db201a4251831c80b3016488f88e30772010c7328e671cc60acc8fa88770b4e1e4c3db908d0a4e38841fd887e842b095c10a80431c5e415c1ca838d07720a0c25a82b3067e0b4c1fdc87b25190a0e021828304af095c35e85990b3e010c10a8f3d0ebe0f862928f5485b7067435e83e084af095c10a8043093a0acc1dc85991cce3bdc16d8f0d201a41ac9278f5485b70e6c12e8599093a3a8478586d9219e4c0c7aa850b0a4a3b0212bc21500860b6c2bb849d05660ee4910940108ba095c3bd92852461095e15986d904ad0b6e2cd804307721bac77b8ebb1cb2001c7d042158dd6016416d88e3042a38bc81883950dca409447b85a50f2e1e8c1fd44b5a41638bc1c682b307723bdc8d5906b0cae318c95243fb8086482c717838d0dca0acc1dc8ef7067e46ac8358d470c864a9414486650d010b6e0218215050738bc1ca838d056601642cd8ebb1cb248849208f6f24aa23da10ac0590dca1bac8a0409da1ba0852048cfc30b85021e6e082731b55010e83c809d223e010c02c85990dd6021c2938a6d01220a0c366914d0c5217c41fd85ed10a64be40eb84da850723b447988d50de623e2048c5dd11ed021e3758599013a447c089804300b20ee447b85dd0a5a29b44558e2b096a453431485f10bd622c41418087012211043d082db24f922c637586e5072e22dc8f089150e7f1bcc49c44b580b2010c04e911f0dd623dc2ee852d14da0ee41e983970e7e170c77f86a703ae3f3c25a893c91571bac6be89350d9a453431485eb0bde17b46c0927b0c8a24fa2eec62f0bba18846bf4805928a202448f473f851607742e14659876a4f5204ec09d20f1135e3828f9906da141a04ec04309ae02722fdc8051afd135e38286e500b2167c2cc86eb1d3248ac35e861723fe44d428387030a4a4502217cd5704fa31b204ec0430772166437585fb0cb21274217852524aa478c04e932724ae135c77f85771a9d19662fd8599008601641dc903107a609ac32c8e830d9b35fc13f8d548cb349542fdc04300b223da217c62f0146170a135cd57051609cc8a690151a9108569359271042908e61dc85991d3248ac35e861723fe09ac025866d0e06000c6a9409b8d16367a049c04d035e402a021d0791cce010c049809b0dca044c1ca83991c56166c1088195252a334490886590d4e1b3204dc3b907a6010c0498e2b00b20e641ca9373116215dc94a811318ca35f2049c3b9214a10bc11c80930086026c37283b91c56166437583d31c620a8c36686a7255e14947a38f9d07cd08e6021842f047238ac37283b90b321bac3c583d31d2a38c400780030d9a4844353423987720f4c1ca8399008610bc37285990dd61b34353849d0aee3f3411c82a90c4632b433692a484731bac1ca82390bf632ac93346cd80b24a848a0442f877242947338059072a0e640218e2b116240242178299052e3a442cf85990dd646fc89a8cab080240042ee442f877242941dc842f07a51776486892911be1bcc497442f808601641cc839526e638ac80488e31992355445582e30e7e23140a1890880870ee4852804280972bd433640439cce1b341dc8043053a012c02f8ef48097010c14b83990d9a1b9402c8cc91aaa22ac17188d9121605dc21740438d9a044c021839507321b3402c83b9009617744718cc918d6345445581b7035e))) (q (q (ReplayFast.packedGroup 6 0x2b1a476cc25158a166c1089009032a1394476851d1852388c41e87810f262da45298713241e44e411e8bd491db16242d287950e1e166c1088175107a2da41dc825707a60e0c8b381c68ecf0f3c0ff8767250e18fe613859927321f8c31f47678de630920aac55f0ac223b45628c351e520554529474f970e417451046c59056295231fc9c5157e308c5fb851d0ab64ea22eec781127912d605a93b6894723fc36f448f8f261c642d240698fca12d42ee806901762ef42ae84a280d3177425a806900861f9424789168bbb12d40348043167d12d63f28069060a12d2278c9970a3a2dda25ac043085e2514247d0b7017e1efc2c2858b0ee616a481888e70f02070a217c04312090b9e65a80bb26e9070e48289450d3223420cbc791013b19943b3406983861f940cb806907762a642cd8211201203fc0cd80cd27a2010489691e7013a023c0ae92310552353c33082c5167d070e04e87e5032e01a4173859b0422402407f819b011e44b421181190b3e479c4d3842f0b0613c487481c2885f269c29289291779070e00f900901da13842d481c318da355c21787911c62104c57b8e87091d0b9e54d89eb076a1772034c09d00d20b9c2cd900901fe08440cd808f019a04ba173c069032e1f94173934f268219841fecb751b010b9e03484b5032e02743f285a90f223a1c1fe863f159e199c173913a8c7f16a43c987b70c8a1b14257c7930eca1e442ae8acd0e3212bc56943fd893a14942bd93b70c6650040608edd15d901a60cb809d0fca01a4286863f201203b44bc891b07fa1e347cb43fd8b36084480480ff0336023c1fe874e92371e344e9474f8b36084480480ff033615743a787bf0df21dcc2d3858912ae246c93483b904ae04fc1e984db008e0d144724979a01203b4286851d0f8624a47cb8a5f125f162432c49298b36084480480ff0336023c2ae83fd0e9e1efc37c87730b4e16241bc8a5904ae41749348bdf027e4e0a3e1cc430f1b16248c286670f221d9e743913a8e9f166c108900901fe066c32290d125521b141d78691146a059c26d463f95be27e43228719240501a625a8197013a108c08c87e509c2167c2cc863f201203fc8f382110336007c047874f0b0601a42788d5718da104c6bb44f189f613c476e92a48e9f14946be463f8c7e25ca382c9f525522b3a31fc5a90f261edc14185990b521e4c3db8e310f863a6413589790e0912d60cb912d0b324c8c35e86650c7e16a425a87911d0e2b341dd8665125244ea31fc50d269e12742808acd081a162422c91850eda123225ad12d032e1f942d487930f6e40ac24cc23918c50a0e6228239850643420cbc2390aba162c2d387911c6e1f940cb89a70ece14342ae858b0b4e1e442cc93230d7a199425a8e8708b21234206850109321d3a0cbc2390aba162c2d387911c6e07fc04e87e5032e18fc49785991c623a643c6826b0d9a25e622492548f1b1e344bc492f8b1624bc7738809170924be404899a863b157431f858b063a3b9c9548a1e832f1f9411c93230cca15742c585a70f261edc3c88e87013a12d422c913b091a03b4206892f033e065c570876102552b8635e93231592359c570492f9dd61af499187030a0e181456485250a9a12941dd81fb1b422d943b044b5975a20248158b8884731f9411c855d0b16169c3c88e371dca0f3c1028175096a14347cb8599093a3d54319855d079e39242c585a70f2238dc7728d5d0db23a3c83c8378896b14347cb8599266508e63f2823885cf0b9c25a42398472162c2ae85a70f2238dc1e7820502ea392477286bd0e060bfc4978b4510122dca497d323077224a6076812d07a60b8c78a8d548ecf162c3b34909953e27d489c896c8c77318c85b8a8c847315742d487911c6e07fc31d8908838716a43c98a290472070c90783b911cb08dc918468b8b862c9231fc9a927522e6225ac0ed0969131e55d852112e50a0e1da8c6e847326a44118b8e838716a43c9871321b20a0c4118b38813b362404e85990a1a242c53681c30db2491c24e8fa50a01070e24e93230c66319204ec59f0b3202741dd81c304724c8c31783bb07a60e6c82b853f05b7363c33a8d8a83870eec2cf8599038608e66be853f0af63f9a0e1c7e91c620eec2cc859f0dc635f429f84ef0af63cbca0081fb0d1602b431f8460813b16a43c88e870b3224a40e1862f047235f416d809d2012214410886cd01da03fc27d819b234e2394332913b161d08e626381c30c5e24a424e85a90fca08e474c87058f261edc2ae86cd1aaa1f0c38282e105c63922382c7930f6e1e4471b878d063908e636c862f0b521e4c3db855d15c22b2411c86cd1aaa1f0c17082e3221508e62cc855d04721c144978c1a95c30e346978feb0c2e47fa3e1ca7b2552279a304cae1216e2c1a263c4c703864c8c74c8c64898f1f940e193231d3218bc2d487930f6e1e4471b831d0d9a1e32137c6211739070e494849d0b521e4c3db87911d0e1f942cc811904e2070c6be82db201221441088e3123ce03b407f8d75159231946aa819b0c121994882801f011a44ec2ab8f0f18d6131c77e41c3925212742d487950e1e1e4474387930fca16642ae8af504de199436c8e311b06070c1c187c300e6020c14b829d1f4a3554302892f05c605d460d8c632276071c90789568f8704bc09680a9202e045c03386048387) (ReplayFast.packedGroup 6 0x1fcc021809d0dca3a2c37287f71bb202ec747866111fd027607081970b66065c4cd804301c219845f980ed013a19843248d80813b010c2cd878109e208446be8d810b5213ec3688791013a1b8a0cbc0e11336010c0738abf01da240465789330aba389450b8e23032e005a480c379143624042c491850f261edc9548b82957f2fcc070490192024b5c5b9437986f2162405f8abf14d1270e461905d11f5266e070859b0fe601a23e6c79312191e2604c812e879320f456640e181c20f244b944b59336302a217c4b522610f2607080690b3210bc02187890dca435c36f9093132e19a433583c90f9924ce05d91548f13038421780e5008612363308bc91b0110be07080690b32162c2ae842f0dca424c77590d71d1e13f441587e30cca15343b887110e2638dc74387930b4614347cb8459091a10342818175040a0f344de442f8b1615743c485a7085e1e4c3eb87130ee11e2603487890dd613f23c4c55d0b1601a42d38793046e270c3c48e2f0eca0acc3d080b52356190c89889d08f1315742c585a70f261c4c1dc8789137e257c4da83cd110624cc72449c38aba169c3c987130f223a1c1dc8069264640ac332878912be310c4da84590926220c499c0ed016a38323c4ce6b1012253a217c42f132d1dc64cb90d912b910be05f89e481c310bc37280e1008601a43b8859921ae1b7c5468da511ce19a433580bb0792270a3b8c42f0dca03842cc86df0d5a3bac02187890ee21f5c3e6c0e7195e02ec05e88d08ee31b946ec8771076e0c1c063839507a91e2621786e501c2010c74587f6885f0384217878900860c2c54647898f1210be07080430aba162c21785a70f2238dc7438ee706162d64991866516e203c489d442f81c2162c2ae85a70f2238dc773842f0c3202fc4a287d7273223223c4c0e111cd1b463228b728c9f0f140698e5d0cb60f1415980d32685000600086fc8c130404082801c8a8f160485c8a070da113f62cc86e10cd220dc36f86b50cd60acc1e384fd11223f9498744fda4160acc3278fe11c5a033c11f911c895f00cc05040e189fa1f5c27e80e1095e01a42a3934f1d1e08dc372855d08962a3438c8ee08a8f415c3e644af9d1e40ac372932312664d3c56988cb15e9067e353855d16ea151c2578d9681c313f43eb819f01c213f474786e50aba182482b8b068c1301a427e8e8f033e0384372855d0f9a2c1a11bd075046d067e070858b00d213f474783bb0fd240ac5c289bb033e1f5c372855d0cc21e242d287930eca2e0c6218649263e44c20cfcb3904c6067c08282f5074e4582070c58b00d213f474786e50aba1b04304823701c2415c5a093a91dce13c49a6871e968302fc5ac40e180d213f474786e50d82182411b8b870f9a038428e8be481c3162c2ae93a901c22d023e6d011093a15ec9db8b392802030486781051dba0bea11bc3bb0566034c57b8ef70f9a055470693d1026a08dc0828a2e8c133a3c360858b0dca0eec3f4902b264619945c2866113762e1c4128d4d230a1b043c987970f6e1e8c30482890d012e1e2c58808970b40ac3f48b6b856605525b0ca7904522a3259cc3bb276e3cbc3b04b078f12112a57bc0d30f412bb63c887931c6e1c4c773905d21b22d02526d05d21b22d3a337c713144113f627e86e50cde3a2c6d2466f89fa19bc37285991dd61b7c3568771138b1b9482a44fd938a29344fc84fd0e322bb227ecadf0b321bac3f184fd269e208c5524af5a7322b7a576c61915192b8630c8a8e949b27145268ae1273229a2570c55d0f96290a526c9c5149a2bd4576855d15c216643f190d909e24ea45ac4af5a7322bb62c58abf8c322e0a526ca4d15da2afa32ad20b2356195472991c510e204144bd4aed8aba2b8482e87cb178e1bac27e4ae18b161c4c3c99184957f29342ae87cb1829293681593990b162fc4a1a91849443417486c8a7c943f1e4c38989f5a0ba43645a646d382ee0f3436949c58dce01a44e28719017e196450d49c58772157438c85a70f221e4c71b8e6b13f220247738a352056290a4cdc87126850c9e5598aa5064e2b4c9a0897985fe2a32499c49d0af64edc7fd9400925326f418989b292370f441d448cb954a35a456640698fca01a4465868491ff039c3248cba91971f9446548ed8b321f8c0bb8e3b1e9913f62cc86df0d721ad437084fd11220adc83f48e18dce30d2465c0690dca41e417f87f78dce2e0a3b8c58b0dce2fc43a58c148ecf023415441558776034c3e6933b27a101a60348ba302aa01a42ac882b0d8b157c61a463f8ab21b121a4d34919450b1e3b8875482ab05540218069058e22cc185898c858f01a40aa863f0fee0b1c1a4856718690d262cd8c250b12169c3c987130ece0bf402180e516d50b1e0348155008618fc3fb859b0d82198446582130f0248048de8caf1b024f440578f9b0692351c1638b689197010c465877b06162da23bdc83d0ef5232e4988b61231229323fbc113157e1fdc47047678ef624dc46587e30eaa24ca31fc15500d20f3c72486fb01fa24c2251ce891dd62fea0aac069174601a425185590c7e402407681ff0a82150c612866709261bdc3cb85a902aa20ac9a2463f8abe15042ac85430c7e199c830882b26a9128e03489cb00d21d9c47688ff0b36128c28e8c350fc630a2251c0690ece23b447f859b1d12128a47fc0690fca)) (q (ReplayFast.packedGroup 6 0x145c2d287910f261e5474387b70e1e09fc2ce90790fb6479c3758e3117e63d6c1e9925d01da05d41c18faf038e484c03982e10b860b8c95489ff205a2812171cafd205a2c9a170c59d229a492c431427f847201a40d2827f0fca0b840bd8d1485c3157428b85870b4a1e4c3db87130f2238dc17191bb22060e740768e0d016a07bc8548a6884ff01a40d282390a2e167c17086eb212e3bcc93983950a72493491f8d3f1b82387c0bd817904fe29ba170c2390aba145c2c385a50f261edc170844b255227e2171c99b13dd08e603482390fb61f94171423980d208e483c86eb17e603b45da8c3d14c624bc3e142398aba01a42cf823905c61bac84b8ef3072a227c29c923f2752370454b825114e90b8e3e58ad8847315745ca8bff0fd62aba11bc59d1571071613181c504720b8c11b878b064e16744f5478b85660ee43759097073609747b843278aba161c28b85a50f261edc18e88db25fe23a218ec5170b0e15748dd93a9073a4f5449342e384720b8c2ae85870a2e16943c987b70e261f9446342e38fca0b8a149c29320f90b8e3ed855d0b0e145c2d287930e261e4471b82e323764ea4881839d01da383405a81ef27aa291211cc06912821f6c3fe82370aba46143c887931c6e1c4c4088ee7126d0716131855d00d208e42c385170b4a1e4471b831d038a0c9c2d986eb034a244c31f8a9b1a6d0c9e11c81c50b0e20120e2c55d0a2e161c2d287950e1e0ee480889f301a641d481b838303ea15ec09f8a41038a25940bd832715690c76131831c89330e0c84b431d8fca01a411c855d0a2e161c2d287930f6e1e4474382e105c62fcc56480ed063a1ffc621431d81da157428b85870b4a1e4c3db87911d0e4aa497f87ff14610b8e2ae85170b0e16943c987b709310b862ae85170b0e16943c987b70f2238dc31f831c84730ee42ae859f128208e44f980d320ea40dc0fa854b0af62d94353889f0a721e2c6c88d57152a209c17082e31c922b6a11cd07b0f9608e45f980ed0d161e4c42a91848d17157438987b716821e34345423993ee2a8441682388f97162c3e5423984722b6a598c7b70e26475a11fc235077e3c6c15a8315242608fc11e88a118d2469c84a820c8eeb0efc18a83a9056a484c1c692450eea3b8c381806d1da5098e81582628d1728949548bb684c71574034868b04c62e1417c894101da161c28b85a50f2238dc88188e70b3a16cc4f5c7812281161633592bc84c71a2c034858504c61f6c5cf42638aba145c2c385a50f260ee413187e513d5098e3f2855d0a2e161c2d287930f6e1e4471b82b307720a0c88180ed05ea3834131887106363bda2c2c941166216143f987fc96632ce48c2468b96621a2a5cccc691eb52cc61c18e668d171a2c0348b31173215742c38bc70b6620125e3c0691662239c5dfc63f12292e662ae85170b0e16943ca870f01a641d43f493b727a204fc52081c502ea3d6c4b28b89860629e2598c59f1282034c83a87e9276e227c29c86a71b22209c5db830316611a2e0348b8917321a2c5cfc5170b3a167c5cf86eb0fc605b445185391a152e7e2ae85870a2e16943c987b70e26231e5cf88c7255224825cfd13911a11a2e5c485170aba161c2d287911d0e1e54387868a88cb126c3f7814508c90006000807e8d1716741dc8bf31eb6097c1e980ed02ea064c1b683710722071c43891a700e6473c332914d22761a2a5ccc9410b3a41e41dc86eb17e63d6c12f83d301fe064c1b4836d06e20e4463488712426469c33685bd229a40cc01b85c316422cc44048b0097132e1c5c4855d0b0e145c2d287930e262e3e4fc905d15492e262ae85870a2e16943ca870f0c7e29045c681430ef52e1e59c87fd23092ce63c9871316712d0652b905d17b52ce65cf8a62960f4f545b94af5967a2edc34c8a2495db3bcc3be4abfa0ae20ea070c17b01c112ee07682f888cb119425d4a9b82f62372541c7030fbe17440368f3b0e7927ae46894091cd6248246cc9eb11b24b5c54d4a418a2e4bca4f9c0d3206e4f442a5901124ba3b3410847cb8aba1f2c60786591481266e9548ab4926f27dc82e8aa09263041c94d91a291db45bc68b48b38f261edc62690b716f519be3c98aed0cdd212652c8a1b092e29a2407ca45017e28523bdca2914c618fc4fc473b8aba1cec8ae87930e2643644fa940517051cee4248c4c8c7f0f3c8dd44a3893a50021e4c73102d102763c98713116501a6034809d1395038603b8389038d01a603483c907d6010c2cd809d01c21b9c61a87d70fc6294c6148c251c4a203a070c06907920fac2cd809d05be13842cf80e10f02084c3bd82111c7635f429f84fb09f2108c3718d75061a0bcc39d40e180d202741e483eb0086266c612858901c10f261e4809d11da2b1437384a30086162c773871f0e2624c4021863f14a624d48838b6891db02744768ac492632da49e687d718691dee498877b0fae24da476c3c9013a162c02189f31b110f2603488ed046e027455f8a830fae0f245634abf9d1e162c4f9ce89279a2da2476c09d158a027431f89f30dce128c1e688ed186927ce2c5863f0b4e1e443c98e371dce2fec389863f205622ca4cdc3eb126924ce5df9139147523fe4f9905d15390a3614685a89167294c82e8bd4832f2634459911512a903865b4911514a502ee56293a917f5027603480e10b36) (q (ReplayFast.packedGroup 6 0x19b430b87de847316748fb41c38232067a0d8c0690b3e14f46be40f781ee46f2091c3cb06c103de15a9003236d03960008119017e0394375859d0fc61d7428b806901ed039600081190eba145c05f859d00d2167c07d83b9017e0394000811900d20acc2ae875d0a2e161c2d187950e1e1e5c38387930eee1d9438987910b3a048c0d88e2f067e0b4c071884d1eb506c62ae85170b0e06c42d14123856602e4937926d0c5a11940918bf11c5e0e0c8d5833f2702071c3218d4700ee0fc423641b194d21e4c3db92ff1469039600081190eba145c05f859d00d2167c07280fb8f0220ea072c00101ca06c4514855d023203ec3ae41b182321d7428b85870aba168c3c9871324da2ef42ae80fb8a2e161c2d187911d0e205a072c55d02321d7428b85870b461e4c3898a5924da310a05fc0010aba04640cf85170b0e168c3c88e3700d2167c05f80fb0dd60ef407281c31c123adc85c85f30cbe18e431a83a90dba3b649588d0706d606c46e841c38dd60ef40728d371d6e42e40d285f30cbe18e431a83a906ea1b720cfc069171503ee05f8661023201a40a783fd0aba145c2c385a30f2238dc8dd92a3073a0c2c58340e58232039c1738cb52546243a05fc0e5017d03ce3488774817f02fc08c875d0a2e01a42cf8abf017e04643ae8517077201a42cf8d7d1b1214e49db80b5116e067c0798e67219e39c2079c55d0a2e161c2d187911c6e04640898cc901f6070c07990fa83872b348cc8bac833f15ec36d8fe681f7157428b85870b461e4c3db876525fe4f54322839d08de46ec54f40bf81f604643ae819f199209b405f80f301e2236205fc55d0a2e161c2d187930f6e1c4c3c88e370e0a02fc8cc926d1759067e99681131e561e8205fc5870aba0b8c05f870481f704642ae875d0a2e161c2d187930f6e1c4c3c88e37050646ec881839d01e211cc17140bf873a46ea048c58b017d0006000809100d203ec0a082390a2e01a42cf81c320ae19840cf41c380d2070c2ce83b70fb62fcc7ad925d01fe40ac6d18e552366098e7fb831c84731674034859f12821f6c7188bf324ba050433080ed01fe08e482b8cbd26b614e49e88d8d019a2c5c5cc91e704d508e611c878d15e903ee000809100d203ec131859f0a2e1bac5764269876e06942e88315071a47c477842638a2e01a42cf82630cc209a45ba90570a723632134c2630a2e01a42cf817904d109fe40583d484d3415c29c8d1720560692131c55d0a2e161c2d287930f6e098c134865915c1098e1bc855d23760e742c393d5170503ee000809101f61bac7798069038b167c44d40fb8aba01a407d905715b24d6c2c588b30b4903ee3fe91850f261c4c3db8b7b21b242dc532400181220004034859f01f616742d987810cc24d6c0cfc5391b1a19240a3c645170503ee1dd87e50cc203ec1e983830aba161c28b85a50f261d940a3819f16ea10bc56641478aba161c28b85a50f2a1c3c3f2866100d2167c8dd8a41073a04fc9ea8da10af614e46c688250c92051c5bc40fb80d21ff4459918480030244000855d00d225042c385170b4a1e4c38989c321b21edc85b87e511a5000604880010aba01a43ed8bf301da050407d85870a2e16943c987130f6e0b840e240fb97e603b43ed80fa8283167492e8f5b17e60ef400b90971fee1b5a07dc68b0f9a08e2000c09100d2000413140f78b3e1df2000cb870aba145c2c385a5064e1bac3c98713212e0e0c1b181a5073609fc1388b8f0a2e161c2d287950e1e1e4471b859f02f24ea48818a41038e34fc3fc8a2d01f603dc011853d0282108c0004363970e161c2ae85170b4a0ef4375832706c6425c3ca870f0f261c4c3c88e3723e2431c5c783830a2e167c0bc91031482071c0768ee90cd219ac6d885390ef20a1c6d543638aba1dea193c55d0a2e161c50f85a485c74f5452d42e1949a4174412915684c701a45c385170b0e098c39d884884ff24249d48a3c84d327a485b89fa84c715742d2866f0f261edc31d93a9101d08e65b78c3f0d32295a0e2c7910f263a1c3db8ac90ffe28c497f8c428123098c04881c4846b3d6c5f98da310ca07d2119cec3234d02461df80690b3e024401589410a2e08cc2ce8bf320ae496c7ad925d0a7246dc005884d1c4e07d48f382cb1aae3524718827311ed08ce2ae89410a2e161c2d287970f461e4c3b287911c6e0efc11989130566482c717833f235648dc1ca82d30c862adc05a86652262351c340828911e508ce31f88e680570efc19182bf00d2167c57b89f301a641d482b9011034a38c40fa935b0a720d0c1a38cb11a92364468b90331a9e00ac2f385bd2382362c11982691b0e0a243938d57022a3d82048c3bf0aba01a411c89410b0e145c2d287930f6e09fc04882b31c5e4884725833f235647141698395270a3edc44880e3064e3dbc77f409180d208e413f80910dd6005c3b19174812301a411c827f0aba250428b85870b4a1e4c3db87910e8e0b8c0bd8091219645d419386ad07120b841b14091a3ce16741df8091072a08d43928f2d10b6196c222831da562469a048c3270b3a0c7492e8090864f23e495488c0863b0efc8a68fb3245a18a2171c8c92552249a170c251122909fe2ae89410a2e161c2d287930f6e0694170817904fe0c72170c8bf11ba4aa40bd88e904ff1bac6904239877e157403482390b0e) (ReplayFast.packedGroup 6 0x1be4192474f93ba0bda325c57726e10b2632580bd059242da39dc3bb13751c967b285bd1ce90e7e1cf93188e2b060c97a4707862609448c9817f211d058e1fa8eed08b6120c95581628e0b120c76a8401270d1b5e3548c948d8b0e8c09e46a9a58a0e2234dc0671da245b234bcceb19b606dc629442b992e37b42158c8e8d2b01bc0d14005800a4562345c08f010a007228cc51918950a7614e916d024d19be06791ae8cbf368c7a3465b86264c6a119c66d0465196608091328ca70c6c0a890888c774a3c3ea44858faa121230bcf490f52049a306c0970a66079a1a7c38d062a0d3c31491510c1a1f7a2fbc7fb17e512fe2fb84bf0c9a194c34a8c0b2305146628c8c1e8bef465425f86a90d3619ac8c1446ba01e11aa242c483090a100c22e801c87c717dc3268653246645c434b83e28bef15f49c891951d521a74335883e8ad7163c2c88c3a89df193432988a08967025c9044499874e0c644bd448d91320782232c2b308ca35620c3c2b3030d11961e2871701a607d4232814d0c1111ce1598e5d05a64b8c093446d8ffe3ae497f4187a34612cc0838181030e24c4438846486eb020400e42418b3a4bb2004c2b3078e002408283751dae0904132c2650cd639c2232c095024d08768b883e28437086c10e874c88970ebc1da894e888b412c238914b0dda184c807942f0d7d10be37086df201e184c8af86bf09de44f220cc3b51ca10b3e167841887fb0f048b981530ec207ea1f8cea1257a4cb40de43ef8ad6192405e90d9208211ba141c28313c50f0e18a835485071bbc14143899bba37fc2198c9686f33b041ab9350859f427c167437585663d421b0cc8b1bae321a167c6151d6a0bea15ec4550c1e1132141c9e313961d14246426d85fe265a131c3c51ded07c60f88d16805701a400b86e502c20504000859f14a615846168517158a05e401581a504c62f5477985390a2e4d64562426383622fea015c0690002005c61686e502c20504562851714a6158401587c717a900ae0bc8499005508561c5802a83630e1c01541618002238400b402b8506417200bc7e5013a0edc2cf80690056122c28b8017000205842ce821517e6415c7ad81b124ba14e48db8da30016108c7138ea727a2221c1658e31059e0d546a493291b1a3cc49f683ef1ad908560008c350002294c0008017013a00ac2cf80690916085452a81c30f261edc720869122ae190c3899269027e434c05a8263230e3892131c51714aa070c3ca870f126a038458d421594aa070c3c987b70e26145c2c38bfd1476248c88d90d324d2455c7208b51016a04fc32186911cf2461c5c88301161105862cf80690056122c00b8001042a1b1428b8160842b09b428b83c28177098c15e402b8176027400b800100d2167c82b802b185638ec29c8c2d03861e4c3db821502f6345c0d291b71b4616745f987f31002139409b8378842b2ff46518b508177027400b800100d230b405d859d0fe6479c7ad8e3102ea2fec10a83891635085628b8a5503861e5438781c700e6000492a8b1a817729540348001002e30b428b80ba82c34ea4562409d82c201a410a809d002e00045c585b30dd606941b0416180d2085404e8b8b00020dd42ce878102c10dd603482151716005c000837487872ff455589230abe44240788bf686eb145c5628bfb0d8a4ea210ac7e504290d861368d20842b005c034821506ea3d6c8db836086f30eec9e883a9063b0af47dc831c86c32fcc2ce801700d20de42bd8ab1220a0c74230426d82f605e45554215842a005c03481a5000230b42c38517158a05e41bc857b206e3684330813f1a3620949e28bfa842b005c000806914aa085428b81c30f261c4c47f93a9126508566178bf9149e2b0c1368bd082c330d41b08bd4802f08542ce801717e616cc1dd878106f20c541c691a5015e2e64961816086f3000485a42158fca005c0008069185a1b140e187930f6e1e4471b8ac50c7e440c076821485c70e4413f4215986a2e8c65182f916d1005e1718379013a0f0c78d86eb002e0e348ba863d0d76228444582150bee479204ec00100d2294c2b0809c86f30b8c3e3800114a61584171800100d21bac1de8c2d03861e443c98e370e2623fc82e91bb0c7e440c1ce874f01da49e45e78bcd0af24a8c24490e112321a5434d80091ab6281c619423f862a08fc1df8b3085c729540008069185a070c3c9837514a60d64171437594aa01a4000809d813a30b21b1c00115890d862898c28864f0ae400e42e3876e30d4a018bfa813b02740e142e180764e4a000c06900020b8405f86e5028341e40a042e180021bd417040bf817e1bd400040bf85c20004372806920f60b8c4fc855d064e161c28b85a30f221e4c38987771442436423280be864f2a2489f8aca85c7000483d855d0b160b8c28b81790b463d343c9839d079a1c4c1de86e5064e290c50d91f1069b0c2450643278dca157486c89f524f23bcc5bb42e380d241ec5bd8a63227e30f2170c2e300d2000417087f70a2e161c2ae85a30f261c4c86c82e78dce29a2171d30d00010b863738c4c8507050c38a426d8b161b4a11acc690699070e2c391a081f70f14069823481cb4ac436e40bf9de62a1a000c0bf0b3a0004034859f0386145c07d8001017e16740e1851700d2167c07286eb0fc61df2072c0e500020464480426ba2be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xce628d83e882fb1b9c77040a7879a162c2af85a52352442c3c9817d0e2600a405390d281e7398c07942698a5a5082079c0f31719088628b8221254503ce07987e50d0908fe0bf8c9081e700044d380f3002e42f4514823f14da43ac1ff8577105648945de423f81e6005c85e8a290ac22a642c583b70b3e4ea42d2823f172e1e4ca018bbc847f42f41db857d0dd63e2c4158ef31dbe09a429c8d3f02f205dc5ca84ef0e0503ce07983390d090886755822081e703ac1db823f01e62a645de8a290b164f342af85a7167e1e443c9875d1c6e1c4c3db919324d239045cb813f0d220d42079c23f1532269c5de858b279a157c2d38b3f0f221e4c3ae918f23b238dc3bb8bb1027e464c25e80f3172d08fe4d38a990afa167c41586eb07fe3bcc11f43398dd6415211fc57d076e20ac3758489171614e476f869d02f2193469f81a504d6460a05dc76b0f7d000600080bb1cc62e320cdd067255102ee000823f171a02ec03481410d0a03ae00b89a681771f4471883b7215e3d6c0ba80bb01d640ac1e9835523ce0e0c4d3868507fe28a43ef87950e1e071c03985c315f502ee4d38b3f215e1f4451485610d0a122c85787d114520ec42b08e31076e1d540f687e3027e02ec2bb8bf301fe16741db8c610336474420183391d19122e389871b0f261f047118ca3175908fe0008b8d000208fa1ffc51717690d263dc8a28847f269c3fd859d076e167c0b9868507fe122c28b884706921f1c2af81c30f261e5438987b70e1e28a49dd823f21a649a48ab8e41016a04fc3218691230e206435b47c78b3a05cc5de4349922a167c24585170b0e1a145de855f0692070c9dd911b0f26207c59d43ff8d0a0f741ff47b9a24e2cfa1a4c34914211ade4888b9301c22be21ffc0431452245459f9117175502c602283fe8003000405882331d2a121e1818b0484670bfc5a6409d8b3a49743e34001816208cc034809d000205063758140813b1b9c04e4233816226cc05886b717e603b47ad90bd0b3a05cc24383b920f21b943468a350ac20f4c07f823318d242941b8836d234e21243dc857708062f7c71188630f26115c38987b70aae18f45f847b98b3e05b429c935b18fe0a2c57f423381621adc7ad90bd0b3a05cc243868d146a167c32f82330a7231fc5f2468d81ae0ee45f980ff1e021f3491844878b3a05cc35b90bd17e603fc0768f5b0162167c34688550f7220042bb823318d20344201886f090e0bfc5a744878ac221e42c488632406115c2434879968a2f6c6518e81038508ce2bb8f5b0b3a197c558870d08b608cc2e4c5c925a920063dc859f02da14e4400485581621adc2ce817317e603b43dc885510df1b9c5f84855a17a1a342b0885518c2115c5ef88638b12199c711876d0925215685e8854900331fc17f8b468f730bfc4c4470d8b3a15dc1068ab08d6f0c14058891e8d1b0bfc50943218d1a0c82351c3b3169910862108fad234d195e5f9859d23663fdc2d591a68163398c05840fb942e0fa452d40b18b3a02c47ad925d0d6e0efc0758e3120560f4c7d7921301f60b921aac59d249621248d342e58606260a07dcf5b0b3a49740d381391d9a0e0c6d180fb23ce41e437281750b3e005c06b82e50aee155c10682331b5a45349d783650f7204bc28680730d46158477f81c716421c3c3ca85a485cb167c9ad853902ba31fc6ab82e51b1e21241458b2882bb0c0c50640eb877e2fcc07f8f5b0b3a057403483df01d6095c780817323ce38c411e83d30cde0e0c32b8cab24a6469c80783551dfe260a1aac66f00d2195c836823d077e0b4c1d386e502ea0d54630816708063df4023850d00e61a8c77f81c7166e483c38646a39dfe28321aac6a3101e0d5235bc6b704d91cf617f894a8d6f1adc1db8e31017740ac5f980ff0b3a49747ad8da301762004753873c8d6f2fcc07f859d00d23c041db86b70aee318424e81670806474426e833986720f4a35bc0690b3a05cc1db815d0d6e215653084d910aa388c3c9871310c631243aa8b8290c7162417f822316ed215617f8b7089b30bfc50d420d8aaa13620cdc19b041a0c5c272463da1a6455c05a887881ef265c8c4895c81631674058804301ed13662bb84d909b902c6423859d17e63d6c11c91bd234a02c48db806918c2415418290310c7a215242dc2ff118518f6372863c90ab0bfc454463da73e241446883b1127216242d287930e2649e449e426b84d618f48d24849a29a3e12423c3b70b3a2fcc4138f5b24ba08e471a91a5034d1dae3b9876b1c66168241fc50f14bd209e1ee8068902f234c65188c287bb15fc6d083dd03f514864c78b730a3a14845b6922516b92046a0d9126901b1434406480f806a04ba355c40308021aaa402c50f17c900065eb80011369027604e89b28fff19b430a85008fc71f8c5d247fb80022e8a3fcc83d130d1f8e5d9883d16751f7e2b085a522f216245d34613a1b2264a075c0d7077e45d40758613239d1f36046812e8f97040c27287d510dd1f1e3ea812e8f87161c42343dfa4d64c8c1ef86bd033a414c1c78fc48f2f157c2b08a368f1b251449c883d12091e2e5b8918b14b11df65b9912714b51dee5c1912714d103de07b8f5a8ef314842d4476382523d1a05dcfaf01760ea21b4c36906e20f441d48ff7234d0c962938fe2859315b41d580bd059242dc3da87bf0e9a) (ReplayFast.packedGroup 6 0x2fc5f9810b0cc6082c1db80ef09c2167c1e9902b1d9a3ebc6d19329034e1eac1b183d507f61c3477b86a1068a4aac7a19253058a170c57843d58aee1a7c1068e5686c703bc27083378b3e2112178c6d90d1e302a121ca0f140a20f44fe419fa1a64dfc48340ef864602fc3ed819f01de1f440a740ef8eba0edc19180bf104e1f448048109048615dc07790d722ea0ce433482f122e20ea41ed86a1066e3a32077c109021603bc1ef833910a238c437280a30c5e0fec80086cd11e22c54501918915c90ce624e85772802116c3554243864602fc0858109076e209c19c90cb21ae0f7c1fd866905e220dc72a824306c60f5421d8dbc86730edc41386e5067216a43c987130f6e03dc217830d1c620f52217c817120a328c3aa893e86c737643fb8307018d03be29292af01de0d8a1fdc2f3243e472a1eac3390b521e4c389898307f60f542108a0d224e45fc5794421965620f457543fb91f223d47ee88c087ab1e2c3be436382ae007219cd03109e23e5c88b83fb12b90c0688b8996847f229c185897683e30acc1df9146838b01bc21040ef893a4ada05fc0bf01de1f9484940efa05603ba0b9c55f0ac2257a077c0ef017e014c00081c502e64d144b9823f137905ce05f805301e6000485e8973079e05cc4de91931c6e1e440f8830082e713849ad8a6102e646a20e2c4e1038903be000805309c202fc0e280f301de25ca180c58709c216944f2880d12b903be0778e370f2209aa07bc9e501ee22ea135c5870b4e07c62af89e481df464c05b88ae817f02fc37283b7284e014c0798001017e07c427081a504d60f3c8bb87210e1e1c7c0bc8517076e03bc180905702c21c4c37283b70b3e1ffc1b1833907aa0e0c1ca81c7018e48fc13e8d2886730ce429e43638ac21fba19cc5771dda154c21743019bb21b9418090cb018d03be0b084e1034a05e41e785170b3e14e434180ef217a0ce20f8c00100a613840d280bf04d605e437285170b3e07c2077c11301de3312135c363097a09ac6d244bd9b4a1b9477984e10b3e14e40d2851711d902fe02980f3000202fa245cca314fd02fe28b80bf091612f42af81c30f26005c270859f09de463c40f89f889df157c0e187930f6e328c54644bd89161d6c56f448b802e0edc245855f03861e4c3bb87b7194613bc18a838d20e62a344fc91d90eea04fc34884bd15a513be270859f0a72005c28b81a509de1484556817b1a2d14869dd89f889df157c0e187930f6e328c7158a8c8917005c2458adf04d715f437590e104d613bc36e448b89c2167c29c8017034a2b7c28b8f8b0dd634fc0bd82ff14fd05ce0bf89bc817f0f3c887917680a703cc00081730d66398c0298463017e277a029d30d0fc22b643dc863509161fac3ae81191006148461f887500a5200e31a8a568fc32b643f08463017e1f9c4e747e18eba41d47c5870380562722359c0f302e60bfc5bd4635a17a2e2a290c59f0a1a227c26487b1189907163758ef30389131e096812b01021f520b9ce6302e503be07e80ef127105ce26381730e050ce637386e514d230540a2858b02ee3a74897417381e614841db86e500d242f42cc81731dd6435c84986df0d661ae422d86350fc21c7c38983390fff29643798a688673158419c86831daa1fbe05a80d726fe1fda3f0c58b1dca3b9c60143398eaa1fbc3fb80b5239d088e1118ca3132d088e2c593a90672088c8ab864716a50ce651f8a15067228e23cec58b14c216943c98713275230245ad875514891b3e17f8b828a4301a485e81190b3214843ce880301fa1b3c28687ff1f2d1b3e2af83cf235205d436788192752255c3f080529033215c0298a3c90071e742af859900d20f3c885850d10061ffe24e85771f9a1ffa401c3cf0abe442c3f58f968f3b01a42cc8173079e200c24e85771f9a1ffc286881901fa274c52d85610f391ffe24e85991f8245c43ff92a49033162c888480380d216640b983cf14c2392407e8f9713a61e768d493a902ea200a290c0690b3205cc1e7879d093a15dc40c886310f203f450b88350a42014a43cc55f0b16081c885871f0a1a106450d4863903221562c593cc9093157c423c58b07c92066034859902e620642b082ff14392066034859902e60bfc3f58b7290071b3c602479d879e162c530879d05fe13c488585a501fa1e4c50b898f241a2db23ceca61079e162c72480fd1f2e30e44e98a5b0b4a1e7438d875516e51c0e079800100d216640b98819100601a42cc817302261c0c66448198086376417e87f6902322a49d488fc9007157c37d873e898f398c263437581160dd2400c52d04d2025c974812d0fbf428c0f247cd91d22a3c40889fa8f8f23a43e68a8e898f03cc00087c712e61f7c6d28801100601a42cc88190aee2b7c91284c70b521e4c38987b724d2434c7209157027e02d434886431d1a10045468abb2452494c6728d7e90331f7c6d2880315be2b4c38c8222900701a485e89f890031f7c3fdcacd107a2b7a3f1c96d107a25d2163cacd107a388c1638ad48fbf072403447cd93f6445c56747c7808625e23dcc01713911c0e07e80ef12751ade2af856113f50286097812b00be028234ec12b20d204ba326c01712dd122e2af880287ff27a465189fa86a3251c4b18e4f12e9014e2b083cf0b1646a488585a500a603d43c987b71c9e00a2079c0f31719)) (q (ReplayFast.packedGroup 6 0x69419b8d1505e2415c4c288b882c302443ae810b077e0c8c05f82b301de38bc815839511be1f9413587910f2638dc4b99193137e39ac4a8410b938a024419180bf1c9a042a0abd20b077e3bdc1df82b301ae08740f882d92686055c00e410b81220c8c05f920b002e0acc077859f1c5e41e41ca88df0f42035c06e80cb156e1d74021801d0db219ac28b81a524ee05849b6810b207a13fa0b0c16b0a724a2a072c9cd133243644af409f9392278485b89928123027c072816121264d140778091041a1e4c3db87911c6e088c8c98243071a0a2c1e083150efe161c0348323017e167c78d827f057205941a781c70a721a1c35684d3197a42b40ba81cb00de13a4228836313810a2e072809f02c2424c9a280ef012208343c987b70e261dc425e4243936e262c85b89be844725ac4ba90b712c502460b080690c9a27244c9809113c108362c385a681cb08343728829013e083403486e51de64d6c07782230a8e3dac0724223805614844b9858b0b461e443c98e370e26088c11fd1931379083681586eb01de027c03481a5002e167c77990cb26b614e469f8e8f0b521e4c389820d044608fc0bf83091315088e03487030c262562106c96b128e43644b1409f938a027a070c6e71829027e04f8d8881a30af422a86290bda17ac8ee409fa056027c19180bf01c20874077859f1c6203440d2831702ce132429e862f041a345c6c591c108020b3c6c38d6d1aee109c2718c1c843b0ae4080845d018a02ca106ce31034a0c5c085865902ce14f431782da82cf1a2c096812f020a1f520abc10509310346718809f093a15dc0708323017e38bc068857d0d4210043178e8d02ce055c1a185ff2802117423b801d020a04aa103c5870ff9034607b820726da1a7a04fd02b01c20344485935b0a1a0c8c05f8e3101ee027c10683f7043a137c91c844c843b03444858323017e03849ad8e31013e083427885990a1a087404286cd0be217ac39682c5024a1f5417d84a50db2140210ed255013d083607b859924a6081c15d82c7254907ae30d850681a3034419b41c7862a0edc54140d181c203bc19180bf0b3e42bc1f18e31205603dc11180e1205608741fb81c70be217b42f58483016a034422487f50e5a04946b68d571a9236346bb940b1995034619180bf01c203dc8158e31076e42bc1f18a6101de04b406891cb23a64d5c09f848f0e2607ac4298242838f08741fb80ef01c242bc19180bf07c638c4717902b01ee16fc2e0838314c2071c95291d305de03b4176828b00e6049436a8eff07aa090c106910b073a0f3481a897c8517454c27b8454838f03bc07090af064602fc1f18e311c5e40ac1c183b70b321b6416380d1011e02140e381011fee39520e3c085011e01cc530812b1afa0c9c05a843f094a142c0ba828b0b1646a42d2839d079a1e4c3ca87130e1e07bc0e3895085171b34106ca61041a090a068c12d025e04040828ff701a23952111c62f0a7e088c6c5828b051e48e4636421d864602fc1f180f701c240ac7178e31076e42bc530859901de494c10392a50cd2302c18c821d068a0b1c15d8243041a162c2d2879316621e744c142ef825a48e417d42c785e60bbc91d812c85773bfc80f85c284472984121820d0b1616943c987b71306088c3ce420d92c20b1c53542078db21ad421740f78cd61ae495240e19b120384286820720ae15dc718875b1c5e03dc5be849d0b323f041a592530afa17ec9af40e1840e1d6c718855316fa415c077902b034a083468b8663057605e40704289a3821972106c0ef0aa640ac0d28e2f040e1d6c7188b7d20ae198c15d80e102f208341a18d0d05120a1c1398d1918b21fd4687420d81de081c82b855316fa1d6c81582bb0b3e14f41fa8323017e38c42bb820d25261ebc24084830d424b6a15dc26b0f221e4c71b87b706a2464c1ef420d96fa198c2cf853d07ea069410686ab1fb603840bc8c59050e3432070c5870d6e16943ca870f0f261edc3e6848b1946038446b420d96fa198c2cf853d07ea15dc001932d252e0aec355924b1036047423f86e31f120832355c5c309be113a2a9c323017e38c41f1820701de38bc81585530afb4a841a392ae8aa718bc05185a91afe31ac3c88793051e38dc3db85531626162c475830b0af91a7e60592a4840f081c718809f20620c1c27842079c6203bc34f902b040e0c3481288e70612204234fc323017e167c1f1883a8d1f16642828501280205d420684571d79198e2c388070b4a1e443c98e370f6e15f42a991930cc605e44be420781de16a43c887931c6e1edc2a9858b0afa1a3c10383cd15c6328c586468f81e22ba44248b268cc7162c6488b0b01e2080a31ac7e312c515f645388ef1dce23522a9ca7b194629aa237c64508dd14862b0855d12a913be967879286c3322c1b08dd7191a324a26ed3e109b912f64c689cd1c9e255221dcebf1f2910be4ee91d28843370c65243df937222bc4a8911713150f562108b1e86c7322c28a8858864f0c9c94b42f1851235fa11fc94912fe43644bb41ed876215840f640f78a2e03da0d3c16113ca4f544e540ef81de41520cfc7b70e264e7c0cf881681df38c4077410b9816127c17840ef834e0c8c05f8bf3020e1b9400b810b01de1384717838d07f63d6c426932924aa08fa105cda31eb5069e7ad8323017e2fcc0838e310646) (ReplayFast.packedGroup 6 0x61496c92fd04d31c4c3c98e23188506162c58a6919461ed471b818507260e641444185812e12cc1348175030a06440b88a4300760f3487b812687ab47cc52443ab8ab6292496c87130f26388c60c42c781762b4c1d58219057207240be80bb0a360f541638800875702ec5698219039202ec84b82c787560e0c1c9839915662d8432d42b9839205f43f282c705724bf41d9c83d186d0b1e1638c488393071c0e482db907a2f7a0e4c1c7017605f4552858b05b628d45f8861903922f5216dc1c7100a2faa0bec48f0fca071c35380bb05b642f40fe86610e760ecc1f1858b0c8e05f458d8c2904520f7a1f1cb6115a6191c1efc6931b5d0ece0e380bb154a11345ea42db891e0f7c05d8499073202541f183d30746436c1d9855f097a130c52f8c0708fe0f3416d44c38b16416a25ec9f915a6052441c854507d10f8e247855f0fca02ec0e383e2893302ec247855f108e125e1848a7887c70f8c552448f8fca123c0fe848a891f02ec3f281c7091e2fc216dc13f05b5123e2178ade88ff162c27785a485130eac7218a43141a0a2473986c687cb20946cd43df8fca0f940fe847f07be162c0be848b86122cda23fc7e507be02ec23f858715b111fe0be8ade889b162c0be8bf087cb1f941ef80bb038e11fc1f2858b089a05f453443e587ca161c4fb8ad121762b6a1f2c3e502fa27ea1f2c55d02fa0f9456a447f88fe162c226817d146d11fe550858702fa2a9a226c58b0aba1f121f2d11920990f7e1ef87e5089a071c1f290bd1852162c85e905b186911363f283df217a02ec0e38a9d15822b1c1b18ac287cb42f45ea43df8fca298405d81c707be162c1f183e5085f162c5308a691892446496c43e38b160f945f843df954a2b4c56c89f907822b7a1eac9f1102a2af21e0c149064d0a261d5822905110e765ef90a7186d0e36711893886c750644554345953e20f45534289870a4c220c1c1830ca5088e2b081c7169e2d145a48e23093a088a140c0bb151909fe2c485a0843302ec4fc41d3816a220a023c0471a4a40020e5c0e703a502ee05d81cb04fe38840fbc0e7039e32ba0e9ccbf039f3b3c8aa41cb9eb606042ce925d17e647f42fb911f04fe02ec0fb81c703960d142aa81cf1e323d0c76a8725234e16ac14441cf8aaa057c20184db1d4649fa0e5cf5b04fe15dc2ce80bb039e072c8f492010aae130c26087ae83973d6c0e7859d243609fc29981d3223e07145f991fd0bee15dc0e38f190806072c2d591c11e82197426e41cba34e0bcc10c82810c5e072a0fbcf8703ee48021a5d2191d3d06260c492d0868b15dc2ab845d0c950cf605e8cbe86334bc419e8e9e85930b0c6e6418b89423e4205dc27f01761f6c0c58b7b05fe2ed205dc7db04fe2fcc1a28587000203b416485f706320bfc5c18b6916e22d7c33392ff0a2a02ea164c27f0fb617dc18c82c917790c667ad8bf301fe319c045859d24ba22640c581c50fb647f4299860d119e0e641aa42c98b0e2cfc5ce828f8a2a0fa2142c4d91451083e15882c88317083c08180ff1132062c29392cb093a1e7a13fc28f04fe0a140e383bb1cca26ec6a38b7704522ca2147c34b050a09fc18c85b3038e0a3a142c27f23fa0a1432b834b1eb616740e3920107764f441d49019264221aa1a5c27f1eb606042ce925d17e613943b0815927a10a1613f83191eb6447c2d981c70fb63c645c581590a1e1a9c1dd8e650cc226ec6a3901103aa33fc70082851c090c667ad81810b3a497406d428f923a2d1c5ec8bcf233a2f9a0fbc1f7051e06044278c66851f1f24108814d11121544362427f863209fc49e834b051e2dda1a5ca5f0633447c13f81c706320d2c1b185870a1e22ac88d87930e264b645a643638bee053a1a5c27f0bee0ae41a5431984fe250445587930e26071c46892d9123d0bee0e3891e84ff0bec18c911f0fb60d1413f431994be0bee3ed8001223e0bec96c92fd0e261e4c45585f7068a30fc4868c2c85f717dc5f980ed0fb6000488f82fb06310d460e38a3484ff000461491fd0bee31241a8827f1762301c15883cb05910d4661b849716ed0d3e28784590b421e44743877f09264874274434b829e161c0e38a3520b629a21a2cf5b17e603fc633808b0302027217dc2fb05fe287450b8a19214e199c28780ba864f143c420431985f628ac5118a25062b143c82d42fb8b0e2082178c1e5024e040472342ef88c247ea0b3c21d02cd041610e84c7020a1f54855801c85170a2c48242db83ce077c2869376858f143c62642bb93f2445c56642b9907e298a13fc27f16f50a2e7e9828a851f445c61b428b96b20f341218b7084ff143c5bb426b89820d92121c0f11c9108fe5668adf107a2a320f5c4df03d63dba111c4190f25087e3bd894483a7074c7ad420d98161d3a0e5d0011625071e1918e630121042e3c987130ef503be5ac8925222e300a048c0bf0122042c0b080ef02ca424a077c091064602fc72681c701220c8c05f816102160acc0ab80690f8603bc069864f1cb6171c33491d2838f024419180bf02c20acc3ec806902161f0c07780d304c647ac10f40ef838e042c07785210b4e1e4471b823f12e5071e034810b13bd059671783bf056619520b0c091261a0c8c05f80911c9a024419180bf1c5e0acc0b091ab077e471419f82d301de0e5495e866b11223edc0858d470086))) (q (q (ReplayFast.packedGroup 6 0x1f9474a83b907a618bc137825102ba15842c385a10f261edc8ab864317122fcc7ad8851020603fc0c08c6703aa07444388361008a0b5a128cadf182a2cdc7ad91e70c4209440ea8dbe84df18bc54c8afb1eb6447c428826f175607545da840f0a2a37ea0a3c14715490a2e299848c83db48ec093415d8176057443e80d3025d05760f680bb14523a540ae41ed851a0a2c2c580bb07721f947328e6708ca398c1598fd314b229a41d781ed10ee294c32292ff0f6a1ef43df87690ee644c413f80b50a1a11a443f8a5e83db1f9405d846514d20ee49d18e6514b23f4c73182b301ae39e4974847305a606f432183a90c5e292490b80ed25c63f3c0f686c906c239c43df850d0cca1daa145c0bb08ca0a2a146c0bb08ca398c51a428b830e27e2144c0d71cd10a062bb8484848f0eb498d42438b22418211ec3c51ee1088e1fd90dc843f0eec4134219a68e47e2101c50d0d5107c657b8b6a83db08f41ae41cb819e07c20e4c415050506ae0158520833f0eec1ee41638b1615aa0afd3450505011e15f8046817f0c8c05f409186460242029c32300a504ee09d8320802f06b400b402b835a00aa02cc3a700b1056e1798366828f061c00040d1a22649b205dc04701761f940688661028e3602068c04716d202ee05d815f0ac2056c2bb8047038e058c1fa853301a21e4c38987b7030a06ac5a741858a660fd49cb8883027e02d40c291ad0be60d2a068c56101a1058e0b1804716bd034671187b116e502ee0b180d102be15840ad85770176011c0cf81c910561bac5b789410fd6090c59e83cd097e2d520e4c561038e29f45428a8915020eb4711828f255d067e0ad80d102be158471080bb008e161c2d387910f2638dc3898a8d0dd6464c4828b59233212fc1a4416381a2056c71080bb008e058c3f2814f151a333c145416382be03440ad8e210176011c3f28a8d0ba61e4c3db8713038e087c1da93c921a6190c05a8ff118ee2d32068c0d1038e058c2c5815f0ac2169c3c987130f6e067c360920321a6190c05a81c918ee3fc20e4c15b0aee057c02381c70446149c5a4419f808e1f945c140d182b603440238b5f02be067c1da81630b1615840ad8047038e14542e99203274e11fc3c887930c861a4409f8e370e26464c86980b5256a3d145a6832907262d620cfc15b01a2011c5af816302be011c2e987911c6e464c5c18047077a1bac62d8b5882c7011c140415f808e056c7108a1a808f057c146858b222a057c0b18047033e251434c8934833f056c02381631c421bac0e541858a6646b4956849f0d4903be0e48944808f03bc023815b07ea058c146815f0ac214cc2c58e21038e44542d387930e26067c0f680b5027e0d2c75191ac81df057c146858b222a056c2bb81630ac224e417f8e23122a1e4441586eb097e38dc077894082c70a340ad804702be03443f2858b0ac2169c3c9871321b24f3461a40d1830a025c29980d102c60e64144936881a30fd40684185877a39940c241ab8c7a1062023c04702be06ac4969117183106ae146858b279a06aa077d19301dd06ae146858b02be445402389450baa056c2bc83bd051a162c0af9115008e071c85f891f0c5e0a340af80470b1644541a888f682bf057c42a828c82bf0aec0ad83991c42425c5344047851a162c0238399012a057c2b0812f025a02d4076937f0e221c4c71b8793040616940ba920682bf1f94146858b02b638840af93cd1495057e023839907a60e9404a87e5051a162c0ad8e2103560ab430f82b90c8e328c10c83e90f7a143417f87a303ce298c514868102be05441788665156d06ae0e3815b1c420a342c5839907a60e8c05d8f45035629a41f4850d1dde0d820d5c5f10c5639bc77d824d06f64a94003800302be06aa023c62f05761f940238c21107a0c245874047851a15842c5815b038e4f342d387930e264dfc0f680b5027e2fc41d58f45048a091c3d486f1008e000c2de91488577056c710834c85733884534428f8b9a1e4a146c7e501761fea10cc587051d061604b8533196e0fd415e862908a9056e0ad8b770fca06142c5855b02b6071c5c18ea51699061605d8a8d02b7056c0c241c9a22e310a0bec1c717e1056e0e4858b279a0c2c0ad817d1289072605d81c90776399424b41c98392162c10c911502b607242c593cd14d107260ad817d0176071c47381c913f24bf456f41c9954e46244f6415b838e072414685d502b50a3614682b90b1644541de86eb23be0d3215cc28d01760aea146c5d5038e072410c815b9cee43bc2c086eb212e122485c81db03ae44ac23e815b08a908660be82fb11a2156c96c87130f260e320e4c28d04320eec73281c8851b086414682b90b16156c28d85a10f261edc1dd81c7058e416c73289bb0c5e0eae59b8351845218846a542c799462fc215cc1c7051a146c05d88cb15bd0a3610c851b0b3e1f5c29b82b88433071c10c851b07562f2a10cc2c70fca156c14682190b160d4482d842e858f05f405d81c711a20ec4473891f0ab6052423f42b98dd63822144c0970fbe50820bec17d038e0ae41cc87e50d4e0a241cc81c70e7642f433082c70916191c651869306121ef46d78b1b164a1da41609130858f071c1848b04857340440be428986122ca20e4c309162505f60be81858fca0ecc624417d858e0ae40e4817d038e156c28d87e507aa) (ReplayFast.packedGroup 6 0xac0048305005624ec474939f0fd5061e01580bb13c9029e0c380010b3a00ac05d81c70b3e029c10f87810a721a9c9ad85bb1b21029e0e4802b0176071c053844b030e00040cd89970056014c65182b1107a1ed482789cf225a26e20cdc19b005602ec18288a88337029c41e802b0176066c8c488b4814f00ac05d80a6835700ac0e241878362072401580bb030e157c0d541c9805602ec4d487f9133d071685e8028836300ac05d8634835700ac05d87eb13a1063e82787b4830f0bfc4cc41478c220dfa030c061034505062c2823c80571f94372802b20f21fda015c02b06163762091c91505fe2412070c0f1111d031e1cd83da8163115c121402b8dca41540a087e501621b9474790470056031c84982e70b32038489c86df06260e1c38886ad0e8e212c6d283eb1eb61a140ba812282831f9443740b1a1ce0c8c058839b0fca031e3728eeb005502c63f2839307060c8c37280c701c20c4c83c8e8f0fee0b9c114802b048e1a0c29386f11a8d00ae373802b18990246966939680571b94015814701223a2c437402b80561b943ed80b1028e3a2c84985170281051e372904720f23a2c06383090fed05062b0802b0dea1b9484981871b4a05e489c82150e22031c71b91f104b2440c1d291d481631bd43728e8b05cd00ae0a380bf0dea1b940d580b1005603ca058c6f5028e02c40d584e102821b941de91f1031e15840d881c50a2e224c0bc821515f507160a380b103561b941de91f105ca269a0d8c58712e6145ca0441ab8162051c05f86f50dca424c173868510de1584449942f1b49066e39e894c8163051c05f86f50dca02c4079886f005726cc0158479046502c60a386f509c2061c0a0819b0ac206ac0588ab311262e5a0d5c9730dca269c4e887e705fe272c23c89968337061c0c7c6e514522574015847909b1061e84980e105ce02c62b080b0828f1b9c37281472746316c1de86cf0d09051e37290df0dce051c3f28bf0828f1b9412090470fca1a140638da5028e0382058c5170161051e1c2814682f73bfc5894147879e1c1a099c41b18be13aa081c5bd1f2902c60bd81b0813f01ac09340538012014c0e389b280a700a4004809f0b3a014c71587850fe643b409f8327028d014e3ed809f00a602c41e0800913b102c600489d11eb600a404f83af0abe0c8c2c384e10012167c058865f0aee1674558845717e603b44d3870d0cce1a442498eb90d8d03ae28a84950eda09fa058c009134e09b41dc90a505c9029e4cc82ff1351027e00489e50fa200a2029c00912b901164fc863f145100a600b80091396002404880171366002400b80290b1620243f289e48053002400b89730fb600a42ce878100a500a60048017008a00a405840538012029c3ed8009002e01a43e181c9017e01140c38bf31eb603b4081817526b616843c987b701d6014c04f40eba02212e44f9813306e203ac8d34187877643bc83a91370e62275431c84f281631f6c0048069002e167c3f28bf31eb603b407f810302ea02c40c3805313460bfc4c941878772484c0aecfaf07a502c62c1859d08c20bbc5588cdf08d612a2029c01700d21f0c0e480f90162014c287814793420bfc4c840f9802e271c18a89cc81d71d8425c83c5239e3eec89140b193a60d3c4ed4053a0b63b844c840298012005c4e58009002e01a43f2895d075a02c47ad8bf3020602fc02983b907a63ebc1d482af0052279497f89bd12524a043da402997e6040c07f80ed0b3a3d6c2358193005231a2029c2ff00a500a63f28009035601a400b87c3017e0ee443883d3214a3ebc1b8895d2426291c33685bd1f761a9481991231f9e136c28685a100521e440c789d28163002407540a7802e25ca029c017132d011605f800112cd00a62b0819a80131f94029858b02ba02ec01482b3001215841dc8e671cc63a5402288770b4e1e4c3898e6b17e2220c96c80b5189214cc43f4053817600a40c382b3001205742b083b92746399c7318e95008a0e0c5668ab3028e2b1422c87e515be21dc053864506621ef45698533207221fa023d0d70cd220da014c0290b1605742b080bb2746011c1e78e490b4e03b407e87910f2604ac6018e370e2602d48c9888300a62f7a023c0bb001201149d1802902ba15840798bab172e2e8c1e6890d1c921e4c076871303a604aa014c0bb001200a474a8b891531011606b92e880530ee41e98e950fca4e8c04b8bf31eb6447c07f835518ce07140ea8451019e0fe4058400982ba158405d8029008e30640048c211c461e4c1dc8e6a801302ec023818700522aec159815d0ac20f1c004816517ea0f346488e4902ea01143d240f58db21412023c02901763a545ce8303162500a60ae8561017600a40c3871907724e8c3f28e631d2a18bc02380b50b4e1e4c3898e6b11062fc2053d2a922ae0a24562404787720acc73c82d303da4b8c7e78fa92001011607684fd15223a8417a8eb50c0900a605d8e631d2a00a424380f2805302ec74a87e5274605742b0804702320eb4022858b014e0f3c12893cb0b4e03e407a87910f2638dc10d8029040909463f28303166d029e2c5856110862ef45cb880925fa029c2d38ba31762143428a87930aee2ed424e8418808b02ec74a83b907a609bc022851504a1011605d8e9507720f4c137804504a32e2474a911f06062cba022c0bb2746)) (q (ReplayFast.packedGroup 6 0x26e0c3814f01f6011402c8adf0056162c5c1809b182a1d2c11281770d5a1c8c64892a50dee150c0708c42813700ac00b857f07761af462180f10136143428e868f093a312204dc58b000200ac2d483070f22026c59b418781f601641dd8045000200ac2c385170b521e443ca8e370e1e061c9e68a8d02f2089444a8b5903130b8c578418781f600ac02285170b521e5438787911c6e016456f80450a2e161c1dd800102f2089444a8c1505c62cda07dc8e70b1625149e68904813738dc1714059808a00ac00b8059029e026c07d802b0f8e060c4fc40fb8056005c2c5814101f506161c890c3214905069e68183143503ee2c5802b14d244545c1409b8136251202cc02b008a161c6ce851711a216a43c887931c6e1edc1ff92a301f50116000804500b21bac03482b302822272034c069005602ec185899683031bac01580bb0fae00042cf84bf113501a601580bb11750166034875d0b0e0604022805913ca0ebc0d340598002098c15983bb06461c5c0fe8e8f21c621dc0de813b257a3fec36d8d850aae07cc674832b1a8e092c02c8f0d1df101a60c0802b017601a4072814e8303011471580a7830e029c2c581b082bf20f445a40e5805602ec4f28587014f00ac05d93cd132d01163f280010056011452a80a700d2053c2c385a70f261c4c07283b911762574735862d1399039652a802b00d2053c2c385a70f261c4c19180e5032e112c9ea40a794aa00ac05d875d0b0e03cc3c980a702be294c4048a6882bf1c4c000802b01760ee4735862d1869029e01580bb0772029c00040f38b0e00ac2d34045800200ac022817301e60ee43ae858712ba169c3c98e6b13c903ce022802b01e625d44a388a52312258a079c0450b1600ac45d895d222a265a022c001005602ec1dc875d0b0e011435b85a70f2603ae56f8e6b13f10116000802b01760ee43ae85870646011428a850f1fa603ac318839901e6169c3c887931c6e1c4c8c98bf51486061460340f3a60e09642e540eb805602ec3ae8fd30b0e169c3c887931c6e464c0754045800200ac05d83b9008a1d742c385a90f221e4c71b919301d60e6440580f281d7000401580bb008a0ee419180530cd61b6407580f3982a39ac52140eb87264cd438a9223017f0acc1dc92eb1cf1029e4688e6b1289014e15983f0808b00ac83c80ba80031f9402981ad017e029c022800101e600ac00b90bd01d62a943798bde81d71e5c0158aa70fd62f82022c15f008a00ac0298017014e42f40d680bf01d6298c346828481d7057c075802b00a6005c05390bd14b2157c0158a290fd627e20afc05322721c6c3e087130f2600ac075855f008a029c0d680bf002e057c7278e2316e21a3461e415f805644e438d87c10e261e4c2af81ad017e388c2af802b0e320e7461e85a5244a2a4a075c02b00a6005c05380d1a17a048a022c0a70056014c6ce8017217a28a4053804517e603b40158053002e42f406885131b3a145c0c080d70abe161c01585a114be29643c8866701d63a1c0af8a48830300ac0538053002e42f46ce8284808b014c01580d1002e029c85e804481a3014c053802b002e42f406f40a78056014c00b80a70b3a00041eb818101a21d740a78285030700ac0d691390e261c6c3c987c10ef2393c41184f1244a2d7a068c02b00a6029c00080d1002e16741eb8d9d060a28a20c0c02b00a6005c053859d07ae0004091ca6901f300ac2b082692271037e6ce8a6881a32514053859d00a600040158017016e1d740a7819f01a2216c46240d1a2721c6c48287c1194502de0158ff91b3a177446840a7814e03cc02981ad017e2fc42af891f154a00ac37d40a7814e010c0a785870056014c00b80b70abe0ebc28980d1008a070c06f87911d0e458c32180f915a62a648628acd1daa199c41840f98abe4f3c1108baa81a300ac021814f1b3a034471588be81a3157c0158bbe816f00ac021814f0a2e25142d487911c6e2b7c05b8bbc814f034409180a7107a215456640d18d9e2ef2053ca8d279e2cfa04dc90511a220b465140458abe00ac6ce804480a700ac05380d100020c8c04d80f90052014c34689de82bf20c477640f981360344000859d014e00ac021814f0b0e0604715878102be4d6c07c85a10f261edc97f89e48303029c021809b01a205cc0a78587000200ac2cf895d075a169c3c987130f6e4e5c0f792d9027e02d44f292030d8e069c40e89d8813703440008323014e0ee4015800923fa3d6c0c0859d24ba2fcc11c92950752026c435818881a303444d3818301a207140cd81ab114a1bcc45a41c581a227920c1c0d10306269a0cdd3cf12e5060e0c180d112e61bcc4e8418381a205cc01589a912ea1fac4e940d1814e00ac0048043029e161c0688e21030603cc5d8850f20b62ef20c1ce211c5630ac01580090086053c0c1819b0df62b4c1b18e631549066e7108e2b185600ac0048043029e161c7e585a50f261edc731802b20e1060e7108e2b185600ac0c186fb15bd060e015800912890346053819b038a28a40e4802b0012010c0a785870abe03440798363075e0ee454c8ba31762169c9e487910f26190c71b87132326434c5cb80b509060e4c0c1840308020b641d382b710da228498b41c98056002448a41c583360c14015800911ce00ac004873e8337066c0158009122e044c86a8cc88337) (ReplayFast.packedGroup 6 0xa0e0008282857300048cd428f80024f92146c00112e10a260008b66850b00044ca427f80022692137c001177509b60008c3084d300045e242658002304a131c00113ad09460008c4a849f0004551424780022d2a121c00117a5090600089b0847f00045f1423d80022fa211cc00117dd08d6000895a846700044f1422580022d5a111c001170108860008a8a843f00044c0421b80022cb210ac0011605081e0008aee840b000453b420380022cd20f9c001146507be0008a5c83db000450541d380022c620e4c0011621071e0008c00838b000459141c380022e820d8c001144d06ae0008ba8834f00045ee419b800231020cbc0011735000e001800f05ba38a20c4c4530306113a0c3c95319d1060e2978ffc830316542db914f0b6905fe15991b11cb905f635c922682e714a42c990a082c317ac7d1415f8b22219a0adc00124e9052e0008a66821b04640294027804e10a49e086ff1d0a104c2c6810d22ca158c24d84590f0e41ba0a0c57522e5037e0bf8e370e8e037a091c06b1f59042e04b862e81f71b5c101892b0711026e000809a81f3000460f40f58b3203d2079cdfd1bd6109470e40efa4ca0112075c001065903960008c1080a7014c87880ba80a7411402940698b2e1fc2029c00117da0eec732805301a2011418380e080a7000487180690776399471082b31c561c5c4428e6720f206f41c186e507520c4409d907b01ca014c8cd83af0cd21b6c7fd85570ab21b1c3dd8743065e089c16a87cf1df2003c786929681cb41ec02140e180022cca06fd1c3049e0d7a068c00116fd032e0008adc817f02dc05dc00124ea250a05bc00117d9029e323864516c5026e1968942812300045dc4069a08a00045dc8305008901660008c46808b00044a140438002313a015c06d1e1500a606b8e78802f1ccc1f940098d221c32000c02b0002005c00480290fb642f402183b901ae0acc0ab8f8b05b2190c02280590f2e01a45f8809b00561c7c3c98e23153e08945e0406992ce26d42c5844b22c5016602c80430002005c015802901ae0acc1dc82d90c8642f403480910abe0ebc364923514b1024600b802b005242f40218f8b02460162034c0430002005c015802901ae0acc1dc82d90c863e2c2b083ad2272476c07c40598056005c01490bd001225740158017001200a485e800100863e2c3ed80d705660ee416c8643008a01641d4815726861a2409d831105a6089c32883ad00d2166407b883719560d9437185d9094e029c04888b1250a056c3048f0a81230eb40b98091027e50c44f28c810d95029e4df93c912d101a6103916313c101662c3895d24062792022c265017d010e3f28043008a071c16d8b4c808b05f4021c02b002e00a400090bd0fb6010c022855f0e32169ca1a80e0808b010c015801701a200a2021c01700021f6c05340178002016402180170b3a01a4022902b1cc6482c109820b168501a637580ba808b016402180450002005c2ce83b9016e01a455c833681770ee477b82b3244245d45d78cc6816f0ee415992210b3a47f474a8f5b1cce49840e88e970b862c1200bc0b70fca005a05bce6302c1005e022802b00b2010c0a780bb0a2e16a43c9801700022fc471580b68177011402c8043029e0004159891f00d202ec4da8967135e03c40a586430c8a465c4d640bb808a000402c80431c4207f48088e8f100a014c6be866b0db207540ee8d871a2a49942718f951ae901a6000804500b2010c0a7858700561e5c2d3879300d202de1dc809b9cd628d2034c04517e10166022802b038e02ec02c80690dd61f442d9801701ce26b44c4833d129d01a602c802b038e01143c68069002e02dc04d8b4d005620f48c48a3080d300ac05d81c7136a262441e89ae80b300ac0e3804500b2032c3eb8b8b01be01a400b8517030216a43c88e37154a08949518bc081bf071c022891e819701140be81c7019501663f28045038e016404d80cb969a21541a2409b8056071c51b8b4f222e2f8202cc1c711f6238c9e68920808b1f94022802b0136005c05b8001035a1674191805907721d741598ef71b3a145c2d487930f6e037c2af83af1ff21b1c3648a5f0d22190c73c80dd0196039409d83c92639039618d823481bf00ac00b80df016f2fcc2bf87dd1eb50166015809b002e016405b814f01ca060c0a0858914b103960158a6901de2e0a05bc02b0b0e367405b80e1a79a286a05bc02b0a2e042c2d4409b808a1674000809b0772010c05b8ab9110a0cda05bc09b0eba161c022800107720c8c01580e114aa03cc3c980b7075e4f547358a5281c3161c00083b9064600ac7e985a70f261edc05b83af1cd61b244ae86431cf2037478c40b7856648841dc859d13ca47f474a8f5b17e6399c8e58b3703a23a5c2e1409b80b2011401580bb01ca053c10f895d0602274202cc7e5008a167402c878d0eba02dc4a240598002011402c83b90b3a0c8c45d91fd1d2a3d6c5f98e670446074474b85c311ed016601580bb1152057c45e40458fca00ac02280590eba3674000801705660ee404d80e10abe0ebc0e187930f6e1b24321919701d6088452c40e1808a01643ae802b1b3a005c7158a6881371d7428b802b1b3a239c0bc89450abe4ea488488d10976249202cc0590776011407d809b047e157c01580010b1621542d387911c6e08945ac830d0311)))) (q (q (q (ReplayFast.packedGroup 6 0x15bc5008cee843f05b4262904883e3067404386ef2096063481590450dda1af43a2859526264bbc1ed8f7706de0dc4330828303e2091c10f823f048635040bc8a08843f29c4535821f13cd091e3a286ed054e1ea43e992fb08920602121c6610286366c6b08cf3047e09cc8148d5083e329a46218b8307de30d20cec087209640ac55281f104860afc0c6819d06e20e4c1c880870dde40ac37286bd0b2a3ddc33088250506346c18481791601090e81581f10dca41e45a641f1810e1bbc81586ed0e8a16547bb866107c90676813808783e20f6c0f8818d20f23a3c98986bd0d760cec12b902b010e08cc179814a810f0dbc98987e50296067415387a90fa618bc2248243010e0b3410c41f1831a0cec12b902b0dca1b64123836f072639c419e81f0848f399c19d8284842b0854123433b830a4bba178c0b704660e2c070418da2961f940c68042859b1b041c8902325c23db422487b109b60a2417842a7884234945e1827318f10636166818d072640ac19d834107a20a9c19ec33d046509d613a80d086830cec16681e90d8206341c88393205641e40ce8243067b02dc96480d086770b340c683930dca41e411982f38dca3bac3ed856d07220e0c81580b701c2032c12880c1073e4e92175c3af0d450b368a582cc848b09147a48037025d0b962e48f52859b06341c881f183e2052a153c2b3210e3bdc76b8f9f063612d417b41f183e20a1619880d084cb05b4353800119e108a610c85391a7906361ed86ed1cce03440c690f5066106360c683da842b191c11c418da02240ac1e983a307720dec1be825905e6185c10a821d0dda06343b180e1048608a4184824684530e2c6a28ce30452050c50d424386120a120c6c18d0e2a0dd409342158dda085211fc23f275a2c7211fc6470c8a2b9a10fc02714e508561e983a306f609641dc83bd0dca404410a8203040e07b40e98027038908561e983b9038f0c24068419d8406081c10f81ed259208520ccc239048e07cc34c8242832b180c175415d99e633bc33c8cec828b2da461a918914a502f60ce92b2813b051411f403582864fda013c56d017a0c02004c59d0fb63d6c5f9833d0012479c1a290a507720b6a004c2570682009c04e833b006a38c47ad800b05ca034474a8e670d1a0e0c32f80b70ada039412882330a26050c02c8009212102765f980ff1eb616746348391011a027421c82a6804f002c0a5833d05b62fcc7ad8175067a0d040ae91a70d5a38c49908195076a167437086e501da0ee485283a9055e09b495487b5004e071c82781a6804f199c08c8645255211643da834921363a1c30f8491084e066404c82a9059a329c0138dc4832b38c43f28239075a06541dc8e95214a0ea41418265055e0f2c189930b07421d220cac7e505fe088a0aec33d05b61f9402190790dca0d043f287db1f063e8c0ae8e31067a2fcc076819b016e09440ca826c869326ac8ab409d800e02721a0c34101c10276047809c868b3acc7e286e286830c0c19ec7db01210cee3ed833785fe0242198c30901c10cbe6958c83036e372a196c42b1bda10dc2168dee865310fc3d643278a9a3f62190c3bf07850c766b287b308110c4668d831118e10c5626691b8862306bc677418383063b1a0d9c697036606bc0dd8d16836731b40d98c58860319143a892a885f7153c6d340b3856a030c059845f1e110bc609f93f685cf1274252816e84af1f94021415d97e603fc780825702b90b9637287db20f20b8e04882db85fe034213fc27f05fe0a1213ac64727ed08de01f812e833f0c0c17f82068333056407c41958b1a11b2063d055018d05660ac844482bb0ee433788e505ad05669e386ed229613ec2db415388e23d648a540d98fca088a053c0a716f103360728385016d03060688229016d02be06580358016052a015c5bd253d002e005859b0422065492e9009006a13943b0802b025d00d601a8c7b008900d6005859b04221e0492e911f077604640578fbf03ea00d492c802b1e7100d6005912d0b36084406091bf077602bc7df81f50232065488f925d201231ec94a8f21145e0cec6a38e31006a09d407040c18016166c10880af1f7e3aec0158120815f002c63d819f0ace02ae14486611b0100d665e80af068100ae01a803327a1002e0058053015600ac7ad91b70b3a46f2015c0ab0776030473382b3019a036416d87c9112e2d0c01540c181560eec80880c10199036e10c8232819b07ec172854b24b90306055800b00a6033401d80c102a61f248db82e281830304066c0ab0016014c6d085490afe221a060c00b00a600ec0608f371eb503061dd823681573d6c00580530776066406082130a9639f46d0803b18d202ac0ae83a88183002c02981930332036c1418c7b1e461fb481582dc80170b9c5f9800b13e6041c06680c109ca0c7416d400b877607d40fd854b0426084407f800b02b2368a173c3bb05ce07d40fd854b1c7e084c108880f10c90b9e06680c117310b960fa81fb1d9a3c12171c59d0426002c10842dd8a72086415c881285b70eec16d8211026e0ea216dc3bb0a961cc46d04205843e05e410242c7877e0ea472a8fa7019e0b1a0cbcd7b18ea10a46b940f381e6065a13bc30301210726147827701c1065e0cb83030391076612581d8858f0e8c92842bd8b2a16e42d8400180024c0215dc0010a31) (ReplayFast.packedGroup 6 0x3c9c75d811083a31eb484f812c838b419445186a719e1062e3538c728183150c2a0917c8103020437681dd0b6e020204bcd6b049635f2045c26511ed02061c981dd01c2071402280970fca030c1cb87a903a2020435382b90182094402c82471b5102060e28045072e030c04b80e103d60204317826e8103075c0ee84db0102022c04b82671d9648e42de8659080e062c1ba41eb81c2030c1cb87a9038a01143f285c92472025c1728efe83a3071402280970c5e071402281d103ba02040f5839701c2030c137c7a91dfd071607080c3038901fe211807e81f310cc07c42658c4203e2131c43501f1092e21880f880f701ec07c407580ea03e2123c51101f1091621680f8848710a407c4241884e03e211ac42501f1000e1e2800283df1f9432741958ad211ba02ac055032905660ac800882d715942b681ee80330ed400c8e4e800b0014007816a8443147c07c414f96fa43840a741e980ce43fa0f3c2b307720ea203cc07901f102be0f480ae835316e418e401d811a020c00e412983ce06a414140cf8082033c09442079ae203e2101c8711e6907ce0db82871fa234b20f8c1bf09e907b613c80f883b318743088196801f004c007811683ab321467b81bb1ba5033e0678ec9000903ee07d845501f1074e224810483973604075c67b1afd03660e580d8814b1f9402186e5014a038486586e501d6011400480a501c2411c74780b70196052c0cd823310ba1644369871101ca38dc0438ee50121071e20780f8814b074c07580451d1e002405b80cb029615b405280871dd64c4c0488251112608ca052c0eb008a002406581d30336164405b8e8f029603943698233014a071a0e9c0eb008a071c059827683970bfc13741c986160c3410341c5860e03420e1c2b904c906f603b80e0836303941198387016d06ae229832d01f1067615d8232832f113c0bed00101f105961f680f882bb456c98e40f982ca2d7c07c904502ba29220b2c74501f105760ae8c1707de30620aec86901f1055e0d98282813b000411a82410292098a000c001013a07ca077c15706da01b42cc815d02ca05f49de80ee82cb166403691e70bc204e40d040ef81de055c2cc836d072a46fc0be900481df05740ab859906da46fc97d80ef0fe62fcc0228fc905da03ac8d383d1264903be1b691bf00da3abc0778fc905da246c370415d82ae16641b6806d02ba05f41cc8f6e81df04b4077415d8732135a0abce931db60574229815725f603e20aec36d03a20a5c92185e5034a1f6c96341579db60db4211832d052e23320a8c0d1077242940a6c30d01c1049e06180d081e70c1404840c381e6030c186804481e73a5407040c39cc6029673387e50732030c093808b03ae077404b862f051e03840a68fcf014a092c26d85bd05721074079414d8732049c04b862f2746030c8da8efe824f030c83c87e50732049c372812f016a035c0a6804314a20c0c0d881ab0602070a0a6c1ed040607140e9813b8ada0c02061d07907324e8c09383b9056605340a882d100520b64067824b0b7a474c36c86db25ce0acc067824b0b7a474c2df80c31f9e1f940ab800f1dee4a5c09d813705de3d5c1458123200203e20abc6090259054615987e505a60b5406180d7205e3eec8e98fb31dee1b6c3348fa302760bbc77c85f502a2136c00785331ede07220a6c2b327460572093c3b91c561c5c02987e5206e21f423280d3274645ec2a6854b03ea049c0a690110732076c0e68d59056e21b4035850303b23e0c8e086e28167055c1598165077e072c905860901660b1c93b812c831b024417e80d0830f056c05b417b8442002c50d417782ee0392083c107013616740bd8f5b030a0d141b483d307460e94860417b8ebe3d6a0aed23b011604940de413d8dda016a082c2a30c5d0406046901280b70f6c1ec83a300b604041cc905520f2021c12285b70a5614c429a81dd059e04b40978fff0bae18bc7e4817a82033ddc08285b70aa207540ed813c80b70f641d1904b010e0634063908503e2016c2b88f7721660bec2a881a5090204f43ea405b83e2021c0638271031a0f641d2905507b641e474786ef20960b7c08c828302ba108c04c85c50b6e04b409781a50a5e040421d86a701d2113c00f803d0532198402d8311104a3d2c0ce807f0dfa045480d8d5f19c20cac6a1415d850607c41ec8087018e42140c683a520aa0f6c83c8e8f0dde412c1218101048e04bc0748f4f02ba0a643c182f70c023e340c383110cfa065a0aec12f04860404074803d20963d3c14187671d6a4004330831104e62aa4821815c84e719ec68c424787b60f641d28087018e090c0c683a320960234304824720860694844424787b216dc1d183db0a7643947bc914a84870bd414b812c83e30f6404380c7210a06341d190791d1e07c482580990b8a04b409781a5020200fc00e80e9027a15447bb41f187b2021c0639085031a0e8c82581f1048608742b88f77003a42cc2a8936e848707c40438407080a17042de90430d7e452a0f8c087018e023411b419d9a2606bc673418d9d1e41547c6816c82f740040bd415d92a60572043c08703e21b941ec83a5031a0f6c1b782f502020bdc1b5837125de41e47479313033a1bbc81586bd0b2a3ddc882821f04861b9486482450302153409e868b10a5090e37285951eee0a0c330823f2192)) (q (ReplayFast.packedGroup 6 0xbc152841d1a8e17bc2f585ed04e200b439381150cfa36e46f8901b0cee013616f8f831c2500be2f785eb0c4a0a6c75a82790cfa091c6f3402d84e2005c33e8dde802f00c48b482c91fde0b0c70a400d81a2191c021400785320a8c2f885ef0bd618941388d4704e6001c13c85e30e4e045408d82710c4a17bc15182990be2351c03a8017000e17b414082730bd609e42f18727022a00b43978759048633f425b802f023a118c006806900f20a0a016cc891b663754666901b038e3782003c075002e17c46a38299054617bc2f585ed0c4a176c138878f009a377c6448db31bc633ec69682c30262095404981af005a379400384ab09ee14ea026c075081a005c28685f11a8e17ac2f686250b7a09c4053804d1c2a09940b28d00809b0a6403a878f014e013400b85f1054617bc1398d470bda18942ed82710bc60b0c39787010eb202fc03e81ad001a0fcc255853b09ee053c25b80e2829f33d466e82551a0900360b8800d00890136027804d1a4d02fe2de85db000e01e408f828308c60fcc1ab8cc1096e3362053c075002e17c41518d470bd617b464c8c9d18aa0b0c19584b71e0605c400680be80eb17c415185ef04e6351c14c85eb0bda18942ed827103da01d4053814f193232542f184b10e5e1d641f98171001a01143388c9b202e49920a7c07503da03e46db8e010bc61c9c08a8ccd1c06405c66a8f250c0e19f470386d904c501d60f68ddb1bbe32246d985e305861c9c39781150e0233346f0901719a63c9480e8607044237947c981f2802f076c0a7801700e904762f88d4704e20a8c2f782730c4a17ac13c85e30e5e1d642ed800d07e501d62f88d4704e20a8c2f782730c4a17ac13c85e30e4e04541418299054617bc3128271023618942f582a30bde0a641388075051e33341178f8305be094c303827b0315005e0a781db0be20a8c2f782731a8e0a642f5862504e2120c01d8017023a0e5479b401788c6176c2558017051e0a4c39a8ccd045e3e0c16f901b1be2375473d85e285273a1476283f30bc6377a00bc5db1912005c08d411d8532053c15185eb0bde443408e81db0be209cc6a3862504e214ec285829319321cdc08d42939ad60b5412186710cfa37cc36c8df8851f36cc1218db484f733341178f830db20b7c80d8df10cfa37e2117c28f1bc1046e6448c8f18fa046c0e6d01b038f0b7c7c1414f8bd618940e3878f03b617c415185ef04e6351c14c86250b7a09c40a78463273a3b0435781cd1fda411495f41cd83b616f42ed853f09560734185837900890736117872f0eb20fcc6448db31a5a09546f2414f8c4a16fc2de814e838f076c265853f1b0216bc33e8d8882cb12dc0d78e5e81c706bc69a40a7993a03e4702400d82e2118c14c82a30be217ac31282711a8e029c15f91690e4e0454071800d02363e0c1dc8fe4801b16fc2de939d1d82164c006846109da16c20a7d39d1d824f5c27640e38c4a0a8c0b880a70aea18942318171054616f413d80e31d8209c42f88d47057e45a43938115053217ac08d8f831fca0c7c7bd411b8236323c63e8fd51935046e121828f199a36d2053c5f108c6351c0b285ef0bd617b42de81cd056e119c23181652522046c16880e7058615d423192910da2029c26a814f00a6071c1418079191d046e1ab8ec12576046a0e6cc9905aa4e741ab8ec109aa335c95d811f058a240a0b8c3950c4a17ac1518171054e1f9416682d482e317c46a382d30c4a059415185ef0bd617b42c984d505ca0b5414084670c8a192416882ed052600ec3f28b7901a605b40b8852b039a49f2176c7e517cd0a4e149832b04863152172c625054f0a8c2de82a685ab37c41218c9885a718949ce862505460b3a168cc51048632e2167cc6b048635d2166c64500850ade3748fb0854f0d5c09642978b22455c38e8ee6852733f41958df4851f090c6f9428b8aea0ff2140cdf5193a090c6f1427998e235bc1218d7884e7351c95380311911099e1c7835284bf099c2cb90a104be417c108853b03260a02137d1b71b4603a2133c5971e7e08440c987ca826704cc63542659c0237c420f8d3084c738246f380f91941088e7ff8833025d025e04b8d7e8387050c0c34177801205dc065417da17a034c6a7417b8fca098a0aec5cf2032484a06ec6a7013a05b415c8cf8806702ec022911f0fa208cc0c3817b0b3a49745f981110066037401f920101ee3d6c85180a90016070c24e815d255e214471e817c82f7447c005859d0fa202ec1318c6108ba47a419c817b09062144430824082f7447c005859d0fa205ec63080bb04c505ee22d911f0fa202ec75d83f9225a002c05281ff04c64a849578525063201040f392ab058a05ec912822284c71a9c04e816d057233c2125c6a7013a05b468442419aea35ac1208d7e848f32841218df883af075c11941eb8d3604b20ebc8690505063615983b91d4239c495e932d1cba0b4c19f82928213093c8c98268800f01a4813811900a6001c0ee86ed0211062e6f28df70486327a099cd7f04c635aa093c2b9031504262ca8119024249942da857110f5001e0038109060a0c2c59f41098e8a030c0c68007800e01a61858126800f001c3769046800f01a40038f3f0212165c63d8119026621cc880874501ce0482099d11f0b2e04cc31781d71cce020490d81aa83af0c3441741118152) (ReplayFast.packedGroup 6 0x4cbc1d4400f8076002c0228061005601dc317808f0772021410180870122002400786c30c16012a03bc02b01860ee4030803b0012002c0228e67020a074c1cd8441011e021410180770b32129425685030a023ab47c0905880ef00240eb828d034a345c18b821880c300ec1518e67005700ec004800b0fca011403b8061050a001c04c86270236182c01592a5051a069429e819d1a7219c469d406180760184044800b008a001c15180990239018601d80770012002c0228089000e0a8c04c8efb02364a94030408980160114043819f012101de0058045012a042a030c37b0636018203ac0a50c8e0b0490a403b801601143f2925500ea00ec04880890776038414f817d00ee002c02290bd072a0e4405280d1016e0394175826d0562063c85b4089a4aa03840a5807504ae0ed401d82e3018602441c18009001601141c88395019602dc11980e502ee0c4c42e82010e2101de3f280d8807701d40448077053e00ec1dc914280771f9402180d1011202943238d9b001601143238077000e01d40448009010e0e641e8809b041a189c056930505ea059c304928305060c4401d812e815b01dc00380750112002c02283990136083405685990d6a1b8c7fb812c815b01dc03a8089001601141cc808700120a340d28d1a8137002c02280870012188c07b853d051a06740d28d38811317ac04d80891f6e39c204dc5eb001601143f2808904ba39c47d180d70f12189a044c7e500561f94208820c80eb01d41528077a4aa038203ac5f10016011473383d3076e3494080824c80d304bc06b91cc80af4514096405384da083c068401180223902020c60f06f100e61208033807208da004c00b00120112005c00b00d208ca005c03300160c2c18281ad0196024405f80d103ce082c8b581371eb5002e005830b02a1002e0d6800b023207fc04d803316fa05e40ad8075034a336c0d886eb1a220c2c18283d1073603440488ef7056606343a981351df24a14020803b2065002e0ad8119013600cc5be87e500a6015c057858f0616002c0d6828d034a31641dd82dd0362036c2bd8f2f276e34446d0839b027e02249448897079a089202bc0af00a61f940ad8119013600cc5be81ad0b1e05e43f482dd05e215ec6d0813f251207041e7870b012238dc88180ed05f20722019c057019603cc08c809b0dd6002c0c383230b3600cc18580d107723bdc5f98211063e02f499086e30b823e8a019c1190065015e079805727321af499185990232026c0ad81ff035a061403b81c9077638ac98882f902fe4cb40f4811080ef04640ad81ff035a01da02bc119035a07fc0ad805700ef01d40cd80f1199233a49968f0d02d1015e08c809b02b61bac02b857b0572223202bc1ad02b640441cd80530776046404d86eb0b3207ec0fc803b05ce155c31b805705721a9c0938d97054619ec6ca405782b6046404d81ad03fe0eec80881f903f600ec17385990aae02b4182809101ee0c2c1cd8f2f1102096c03b86d900ae07a460640779ce2034202bc5990db218140f483e1083a4992029c077208a046402b8053001640441c8828d034a345203bd0450232014c0de823280af046482280bb00ae411403b8e210a4a03e203bc077208a01cc3f282b90d4e267203bc057208a0434087852d01c2411403b8232821f411403d80e0821b4114034904502b61fa402b87e502320eec005810d050601e429282b90d4e043c0fa8cf1035e347c7a78ad7201a079c799410fa08a056c08c800b25a62d94087410d877608b4822815b1f6a0464005810d1e1a05ba086cfb500ae411403987e50a4a3c8c26884cf00d60594140405780ae41143f4814c8193079c3304057a08a002c02b806900e6046414180790192498c7868113250641e4733818d02423c9c20b912081930a0c039811902424e3c95d81a11e4e032202bd04500e61f941dd800b1c563ed4116810d00ae3ab4036806f023e0b9c808839b02e243f41548cad0035047e822815a80af411408c80bb021a3ed473f90450fca015a064c07327d606dc08f4057819205c4353888100ae105c07c405780ae1a9a0b8cd8502cb0ae495080f8823f047c661414f80e607c419741478cc20a246cb4131849e052456940119cda004208ec11b028e189a08dc62f000e39ba08ac1911e6d041e9be80070c5d03e603c823281c7025419240db834a0a3429e82bb1a2d02fe004804501e616740838212814f0ae429c80db0495024e035819680fb16440cd40758386052a02ec1dd1fad0156305804f8c5e001c313404d88f618ea018c27d009e1ce4666402d804a0a1c03f40078bde18940038eb50536005e1678d6a800f00b42f88d47000e17bc2f585ed0c4a16f413880171b9a377c70a8db900623fbc3938115009a10741ab8c9919ae3c7c6cc8054809b001c2f580171b9a17b470a85f11a8e09c42f78ddf00623fbc39381151b7237c402e901b0a12013202ac0551936373c78f80f91c321abc701402f8ce237ca00bc2710bb617b42f585ef000e17c46a382c3002e1c9c3d381150b7a1894152841d005a00bc63286711be6406c6dd402f9f061b6416f8d55203637dc6e48df506b6181c3584017802e085c9df8dc6805b17c46a380070bde17ac2f686250b7a09c401782a5083a00b470b8de71b7a37e400b87270ce204540e68e1a805b16f431280070be2))) (q (q (ReplayFast.packedGroup 6 0x4646a39191004a048c0288d74804b00942f187290059025e05e90991e89010603181d680130224004402f805e025c3d68207008200bc06f8446812f00bc020808f012a02dc419404b89423dca017c041025e025c02581ab00aa3dd46be802f048a326c3388c98805f00bc6f8409780ea011c7ff40418082025a022c7351d8a3fa2020c0410089012e025808f03a1002602980850102027c00440f5894214ea079c19309cd010e021815681e300cc3cd409d813a1a9a072c60f009d038e6128c4325ae296203ec07d017d01160228d7c8003097c00040e18516000206fd315000103760b9800081b721a400040d9843e0002069c13d0001016e02d800081a3060c00040cfa66e0002066c1a90001032e193800081930af400040c382a60002060c141000102fe97d8000817b062400040bba6d6000205bd0a1000102d63d980008167452c00040b1a3de0002057cf77000102b63a280008157414400040a7a0420002052d0c90001027e8218000813b401c000409ba106000204acd65000102462dc8000811f164c00040898b5a0002043c523000102162988000810314bc000407d8a56000203bc529000101d62b7800080c714d400040618b2e000202cc6ed0001014e2db8000809716c400040498ae60002023c571000101166ba82351ad5010e0f181e1012a020201dc7e51f7500de1948035824604b2015d1ed1c2100a62ca8000804f42c4000401980021654083400fa5321d5c016400d84d64272005d08b000100260c08000800f01947d64003a08a00060038019001e06b4052800900161f9402280030296021c0488001014e032c1e78257001a08f499e871f0f6e4aa440f826c801b095c2b6800f274a0942000c003000e002c022800f010e02440a580090002032c0cd8ee501fa1c7c39187130dee030482e40018006001c0058045010e00043f280190122052c05280090472093c0d380270522455a000c019001e06b43f2816d0d4e0ae40008d028007001c00c800d001e06b4004800b008a1f941e280d3010e1fa480893d101220554001934120c60e9c01486bd26461e641c080cf022900a63f280190572003c0d680091e7614e410c8d3d0606081410d4007801a001c73340278012002c065800d008a190c322826d005215dc048819b0946199c0584007806a003400781ad0032002c0228037029605ec12b8177000e009c321864504da035c00c800f035a0e6c00683b90012002c0228e7905b20b5c15a829c804f0064052800f0012052c12b80cb22ae4fdc3da81431c6e09a403e8ee6800f009c24e8599001a0294005804520f2001c33d92150db2181405a83e10c2a00ac76040378032003c0d6800d07720024005804501a642f49e8934102ba4b4c0f7869c806b0064006800f035a002400580450fca0a340d2803501a640449e8934120c60ae411440358012003c0d681a5051a009c0a580a50cf6095c8ab87b50f7e38dc37c8019001e002442e8109047900ae032809e800f001c68c86751a390066718801904ee0382013c0071a310066006800b01660112006c2e30016011404380190296003400780a500121f9402180cb03360a5c0724019801601143f290bd015500363f2800c80233a4c0cb400f801e002c02290bd0506398c00587e5001e011485e82830186388435382b9028d003e119814b0186002c02280d1001e021c19b400f9cc6002406580e5079a029406180d10fca010c72787b5076a02dc18980190e9a024415780e5016e0c4c00480cb079a029406180d100161f940218e4f0f6a38dc022819b004e09b400782512386037c07680cd267e0382007c0e5016e0c4c05280c301a2002c3f280431c9e1eec3a183b5008a001c10e8331012a0e6400782ad04b6089c071805905720524199400f800e002c022809500c5001e007802b05320a5400480370022001c0d2828d0076075c0d88d2305363174012800b2022052c308804f04e2029412b8075006a1cac39787410e020c3c03f82df00923ac201ac5e3006a08aa003c00f0c22013c01d803700560a6c14c801100121f94808817b0a4a1274319825b000e0dcc75692af03ce0a0c144866103620752003c02b000e00dc0078611009e004401d8299202205ec292849d0c66011c2cc87e507c241dc07a86b522e23d047b489dd2542136c9da90cd0192190201dce31005500de815802b25ee095c015800f04b21f940488611009e1fa40a58011014a002406583cf006e00ec29281d70096050c10a823d05d2455a025c0a504e900ee008817a806f1f94048800f0c22013c015829b0532004401b80dd02da027415c86a718ae34240df827e806f0f3c0a580a50fca1ec402981988057002c022800f0056002c022800f0c22021c9d880568023002c0228011010e024406182da8023002c022800f0fea04bc01d800f0c2200dc003862700160114731829903fa004430690a3267d004600580451002002c3f282b9016a05d40a580a5001201149b480ed04ae390400887b5026238dc0b18209079a039201dc00f0c2200dc0038627001601143f281fd0532398c3fa81df03ca04fc299812f057202d40218011829602940b58010806f002c022800f00571fd496e812c801f0184015803b0012002c022800f10be00dc2f883bf018640ac7338f7f0c5e3c1c92983351fea4a940428551034a) (ReplayFast.packedGroup 6 0x41bc2c68b8b013e13ec003809d01b200fa003c05920a90016414816d0389000600083e7001200340054001800a00040038034801b1104000400b801631aa002c00900ee023c067809501ba004c0ac806301a6003c096800d000a010a007c013001201dc0658099001e01dc2f584411efe006a007c00901a6004c06e803b1eca0f9a005c01302b200240318073025a04bc005800f002217ac00a808f00ee037405a8095019e010c02482e1000a3e8c7384015802201cc096929d00010046039812f025a02a40ac8011035601ac0698116802301cc096812f0026013402f800900ee065c01b8e9b004d003e039812f00260024007801500ee01340084015825e00240d580fb1ece3a4c2fa80cc801f002c00980630c22075c00788ad029d002e039812f025a02a400981590012018c8b6800d00ee01340d2800b03b23a4c12c8fb3032d002e0098073001a002c023812f0c6e018c096806702b2002403b81a3027200e2005c12f001a01340048077025a02a40ac916d2146002c01b8079032d002e0ac80630ba20bdc73883a50016012a006c12d025e02a40ac916d2146002400680dd016a0254094804908fa03bc07d81611ce21982006c12d02b2019c00480630ba200348944013802a04bc09680131afa31ac03d81b7037634548518ce8802b002400084410395004e0e5800f801210f4000c0090002016403e400198d601640298019002a35d402880730012018c03b80010886007405d80b1025e004c00f8271053e351c953800f1aaa005c1ac907904dd007e039812f1aaa00841ac8061003e00f442980168043018c063401d802a007200bc0510012046400b400f8012046403f86ff1d8a34b46938025001e45a40188d3108c60afc3008d32803b002403b80731a2a04b402d80630d35004e000801900e60a6402d8056800301ec00a8073032e000405d80b1025a04bc01980ff20f203a2000c073025e3454004808108fa00b403b80130bfa000200cc06303ae005468a8073025a04bc85181b8802b005403d81b51ac5005e39c8f5e802b01cc00a82871a8e404c004801d010201dc00a82871a8e01cc00b81af0031007600a82871a8e09c40ba807300c606ac7fa81b300d20a0a00ac17500e6018c00a801f254e0084011801d03560a7c7fa8fdb195206cc06b8282803b01cc004807701020066004806319d20d0c04d40178082002200ac07b036e35f40d78d7519d200240408051023201fc37f8ec500c60054001816c802b002419183470686351c2ef82310bd2179c70784431bc500362fa80c88013002400a800d01063e943c183e6801b003409980090e1204b2004c019009e002401d805524bd00260048019009e184402a801504e200340978d5518ca35ac6ba8caf0542406c0228d46801300bc00c8055008e0054006800900c6031400b801d0056155c23b925e802b18bc00a4019801a090200ac00d00c60904032901707cd0036036802f001a0064004801500ba01d42608557025a4414339406d801a03c202ec05900b90056111800d803200240178033001a072a004c02f00c6023c004801480bb3624029807d00de01740368d8880bb020c046807100ba015433b8dce80df01f46c4862f0142018c03e806f011e02bc042407d80fa19fc6c4408587b21f941dc866080fb014c2248d7e80f7018c0eb405f80be024a03cc7e502c101c61c190e680c30184045406f80de00bc051406f80c601ea036c67f1afd018e03180b6802f005c072813280c7018c1c9807d0185018e05f80630156076c808406381b6034c05681f6807f228c8328cf08057129407a40158a7600ba009c01300c6021403c4013802601dc0438de9007d004e026802b002606947ae84430a7600542668266809b11f40408f74807f01dc043804c802700ac0d2801326c60052009c02b007e14ec00985f907ee01b4851812c80db06940608321009703a47ef8ed0805700fc030812d0152019c85184e501c204e47b980e9062a4162009c5d10102102c009808903d6059c09c8f72802702840154001835a06940008081002a00241c782ab00e201b41308377032e068c9b680d100961c12000c12f035a14ec2e88013032e02f400080d70491004e0d681a50ba201bc34a80e10026024407482cb058d024606b82491d260e3c1554001809a01dc04b80a7007e102c0488475000206941c782ab04b207aa000c06100022ac2053c5bd04764634154838f00da06943ed8eb0809b14ec27c8197009a3ffa050c67d014d022e079821080f7005429d4079807e10242e08f171ffe00a47b9404d88ea023c09680670099005600a80850102028406a808b00f201ec4c140d5810218bc6bf40a1802a020404280a318d500e60148556802b0204075803901be0024095801501a900e606f808101d6021431780f70072028207bc009024a00540cb40eb8102021c0e840df810e02040e880de80cb04b40958065095d037e040862f048202040428033014201d400484c1080e16fc71c855681ab18bc12040b780b20f6a053c67f1c15025e6c0802d089203aa016c0a7005a04b40978d81232203ac7e292e510a6036c056823e805b31ac03181d700ee020401681010136025c14f81b8812f00b409680b7012e065a05bc077024619ca04dc12d025e05b404d80d521e6093408180bc805b09c40968d8100ee)) (q (ReplayFast.packedGroup 2 0x433080e7039e32ca002c0011272000400280db0012001c00187e500c60a0c4a288d111ce24f40af8924800b00043f28009000601640318004801301d405240078002001c3b7876500b2000c3f280db126a25140ca9079039d001e014800100b21b8406d8bf3220a03b47ad8665000602cc3f28063126a) (q (ReplayFast.packedGroup 1 0x2002c7e501b600140038003015a0512003c003000a118c071800700120fbc0568b828013001400380b908c604ec071400788c629a432280ad0003) (ReplayFast.packedGroup 0 0x7e5000a19f4056800301b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29590 : (runProg 6 (evenMask 217) (s29590,get4 s29590 0) p29590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h16 h24 h40 h56 h60 h80 h88 h96 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u96 (R u93 Z1583 93) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have good : Claims4 f s29590 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4178 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z5075,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1755,(R Z5682 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2587 49),(R (R Z7798 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z172,(R Z4644 u103 103),Z172,Z172⟩,⟨Z997,Z5212,Z997,Z997⟩,⟨(R Z1972 u104 104),Z6817,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u56 (R Z2861 u40 40) 56)⟩,⟨⟨Z329,(R Z4805 u103 103),Z329,Z329⟩,⟨(R u24 Z1207 24),Z5346,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2236,(R (R Z7267 u40 40) u104 104),Z2236,Z2236⟩,Z3357⟩,⟨⟨Z539,Z4947,Z539,Z539⟩,⟨(R Z1412 u95 95),Z5501,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2365 109),(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4247,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5106,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z5786 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 Z2647 56)⟩,⟨⟨Z191,(R (R Z4724 u60 60) u124 124),Z191,Z191⟩,⟨Z1031,Z5241,Z1031,Z1031⟩,⟨(R u109 Z2116 109),(R (R Z6862 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2992⟩,⟨⟨(R u24 Z365 24),Z4836,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1304,(R Z5391 u103 103),Z1304,Z1304⟩,⟨Z2260,(R (R Z7306 u16 16) u80 80),Z2260,Z2260⟩,Z3463⟩,⟨⟨Z559,Z4972,Z559,Z559⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5554,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2456 u40 40),Z7495,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4392 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z928,Z5132,Z928,Z928⟩,⟨Z1854,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1854,Z1854⟩,(R Z2731 u125 125)⟩,⟨⟨Z275,Z4752,Z275,Z275⟩,⟨(R u24 Z1107 24),Z5278,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2164,(R (R Z7045 u40 40) u104 104),Z2164,Z2164⟩,Z3158⟩,⟨⟨Z462,(R (R Z4891 u60 60) u124 124),Z462,Z462⟩,⟨Z1345,Z5431,Z1345,Z1345⟩,⟨(R u45 Z2297 45),Z7391,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3547⟩,⟨⟨(R Z586 u16 16),Z5014,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5590 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z7617,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4567,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z971,Z5176,Z971,Z971⟩,⟨(R Z1920 u103 103),(R (R Z6779 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2784 u120 120)⟩,⟨⟨Z294,Z4775,Z294,Z294⟩,⟨(R u24 Z1153 24),Z5314,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2189,(R (R Z7189 u16 16) u80 80),Z2189,Z2189⟩,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z502,Z4921,Z502,Z502⟩,⟨Z1383,(R Z5473 u103 103),Z1383,Z1383⟩,⟨(R u45 Z2333 45),(R (R Z7422 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3651⟩,⟨⟨(R Z613 u80 80),Z5045,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5630 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z7744 u40 40) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z4089 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4191,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z750 u13 13),Z5082,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1762,Z5691,Z1762,Z1762⟩,⟨(R u49 Z2591 49),(R (R Z7802 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z177,(R (R Z4663 u60 60) u124 124),Z177,Z177⟩,⟨(R u24 Z1002 24),Z5216,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1976 u104 104),(R (R Z6840 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z340,Z4813,Z340,Z340⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5354,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2240,Z7275,Z2240,Z2240⟩,Z3417⟩,⟨⟨Z544,Z4953,Z544,Z544⟩,⟨Z1421,(R Z5513 u103 103),Z1421,Z1421⟩,⟨(R u45 Z2384 45),(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4304 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z894,(R (R Z5112 u60 60) u124 124),Z894,Z894⟩,⟨Z1822,(R (R Z5799 u60 60) u124 124),Z1822,Z1822⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R u65 Z221 65),Z4736,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),Z5248,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2133,(R (R Z6909 u40 40) u104 104),Z2133,Z2133⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4860 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1323,(R (R Z5400 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2273,Z7325,Z2273,Z2273⟩,Z3489⟩,⟨⟨Z563,Z4977,Z563,Z563⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R Z5561 u103 103),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R (R Z2460 u16 16) u40 40),Z7549,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,Z3852⟩⟩,⟨⟨⟨Z88,Z4451,Z88,Z88⟩,⟨Z932,(R (R Z5154 u60 60) u124 124),Z932,Z932⟩,⟨Z1864,(R (R Z5850 u60 60) u124 124),Z1864,Z1864⟩,(R u56 Z2750 56)⟩,⟨⟨Z282,Z4756,Z282,Z282⟩,⟨Z1120,(R Z5285 u103 103),Z1120,Z1120⟩,⟨Z2174,(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),Z2174,Z2174⟩,(R Z3182 u61 61)⟩,⟨⟨Z478,Z4905,Z478,Z478⟩,⟨Z1350,Z5437,Z1350,Z1350⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7404 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3574⟩,⟨⟨(R Z591 u16 16),Z5023,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1536 93),Z5610,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),(R (R Z7697 u40 40) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4603,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z984,(R (R Z5190 u60 60) u124 124),Z984,Z984⟩,⟨(R Z1945 u40 40),(R (R Z6784 u16 16) u80 80),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u127 Z2828 127)⟩,⟨⟨Z298,Z4782,Z298,Z298⟩,⟨Z1160,(R Z5319 u103 103),Z1160,Z1160⟩,⟨Z2212,(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),Z2212,Z2212⟩,(R u127 Z3293 127)⟩,⟨⟨Z506,Z4925,Z506,Z506⟩,⟨Z1389,(R (R Z5478 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u45 Z2337 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3675⟩,⟨⟨Z671,Z5058,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5638,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z7748,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4219,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z773 u77 77) u80 80) u95 95),Z5088,(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨Z1788,(R (R Z5699 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2605 113),(R (R Z7807 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z182,(R (R Z4683 u60 60) u124 124),Z182,Z182⟩,⟨Z1009,Z5222,Z1009,Z1009⟩,⟨(R Z2000 u40 40),Z6849,(R Z2000 u40 40),(R Z2000 u40 40)⟩,Z2946⟩,⟨⟨(R Z349 u103 103),Z4819,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1254,Z5377,Z1254,Z1254⟩,⟨Z2244,(R (R Z7296 u16 16) u80 80),Z2244,Z2244⟩,Z3451⟩,⟨⟨Z548,Z4959,Z548,Z548⟩,⟨(R u96 Z1444 96),Z5523,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2397 45),(R (R Z7471 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4323,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,(R Z5119 u103 103),Z907,Z907⟩,⟨Z1832,(R (R Z5808 u60 60) u124 124),Z1832,Z1832⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u65 Z233 65),Z4741,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),Z5253,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2150,(R (R Z6939 u16 16) u80 80),Z2150,Z2150⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R u1 Z408 1),(R Z4868 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,Z5406,Z1330,Z1330⟩,⟨Z2281,(R (R Z7372 u40 40) u104 104),Z2281,Z2281⟩,Z3496⟩,⟨⟨Z568,Z4986,Z568,Z568⟩,⟨(R u29 Z1508 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7582,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4462,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z941,Z5160,Z941,Z941⟩,⟨Z1868,(R (R Z6723 u40 40) u104 104),Z1868,Z1868⟩,Z2770⟩,⟨⟨Z286,(R (R Z4765 u60 60) u124 124),Z286,Z286⟩,⟨Z1140,Z5292,Z1140,Z1140⟩,⟨Z2178,(R (R Z7079 u16 16) u80 80),Z2178,Z2178⟩,(R Z3206 u125 125)⟩,⟨⟨Z489,Z4909,Z489,Z489⟩,⟨Z1356,Z5445,Z1356,Z1356⟩,⟨(R u109 Z2318 109),(R (R Z7410 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3613⟩,⟨⟨Z599,(R (R (R Z5033 u60 60) u103 103) u124 124),Z599,Z599⟩,⟨(R u96 Z1645 96),Z5619,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2516 113),(R (R Z7711 u40 40) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4031⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,Z5199,Z989,Z989⟩,⟨(R Z1950 u40 40),(R (R Z6788 u16 16) u80 80),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨Z309,Z4789,Z309,Z309⟩,⟨Z1190,(R (R Z5324 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2219,(R (R Z7199 u16 16) u80 80),Z2219,Z2219⟩,Z3317⟩,⟨⟨Z510,Z4932,Z510,Z510⟩,⟨Z1396,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2357 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3684⟩,⟨⟨(R Z696 u13 13),Z5063,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1736,(R (R Z5650 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R (R Z7771 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5096,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),(R (R (R Z5765 u60 60) u103 103) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R (R Z7813 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z186,(R (R Z4700 u60 60) u124 124),Z186,Z186⟩,⟨Z1024,(R (R Z5232 u60 60) u124 124),Z1024,Z1024⟩,⟨Z2083,(R (R Z6858 u40 40) u104 104),Z2083,Z2083⟩,Z2982⟩,⟨⟨Z353,Z4829,Z353,Z353⟩,⟨(R u93 Z1287 93),Z5385,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2251,(R (R Z7301 u16 16) u80 80),Z2251,Z2251⟩,Z3456⟩,⟨⟨Z555,Z4964,Z555,Z555⟩,⟨(R u96 Z1456 96),Z5530,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7481 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4360 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,Z5128,Z922,Z922⟩,⟨Z1847,(R Z5821 u103 103),Z1847,Z1847⟩,(R u113 Z2714 113)⟩,⟨⟨Z262,Z4745,Z262,Z262⟩,⟨(R u93 Z1082 93),Z5271,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2157,(R (R Z7001 u40 40) u104 104),Z2157,Z2157⟩,(R u127 Z3042 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,Z5418,Z1337,Z1337⟩,⟨(R Z2291 u124 124),Z7378,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3505⟩,⟨⟨Z579,(R Z4994 u103 103),Z579,Z579⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R Z5578 u60 60) u124 124),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7607 u40 40) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4487,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z967,(R (R (R Z5169 u60 60) u103 103) u124 124),Z967,Z967⟩,⟨(R u45 Z1873 45),(R (R Z6764 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2780⟩,⟨⟨Z290,Z4770,Z290,Z290⟩,⟨(R Z1145 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2185,(R (R Z7149 u40 40) u104 104),Z2185,Z2185⟩,(R u127 Z3242 127)⟩,⟨⟨Z496,Z4915,Z496,Z496⟩,⟨Z1360,(R (R Z5451 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2329,(R (R Z7417 u16 16) u80 80),Z2329,Z2329⟩,Z3639⟩,⟨⟨Z606,(R (R Z5039 u60 60) u124 124),Z606,Z606⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R Z5625 u103 103),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2521 113),Z7735,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z4062⟩⟩,⟨⟨⟨Z159,(R Z4631 u103 103),Z159,Z159⟩,⟨Z993,(R (R Z5205 u60 60) u124 124),Z993,Z993⟩,⟨Z1967,Z6805,Z1967,Z1967⟩,(R u56 Z2851 56)⟩,⟨⟨Z317,Z4797,Z317,Z317⟩,⟨(R (R Z1198 u88 88) u95 95),Z5333,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2224,Z7245,Z2224,Z2224⟩,Z3337⟩,⟨⟨Z519,Z4938,Z519,Z519⟩,⟨(R Z1407 u95 95),Z5492,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2361 109),(R (R Z7456 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3710⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z5070 u60 60) u124 124),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1751,Z5674,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R (R Z7775 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4179 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z5078,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1756,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R (R Z7799 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z173,Z4651,Z173,Z173⟩,⟨Z998,Z5213,Z998,Z998⟩,⟨(R Z1973 u104 104),(R (R Z6831 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2893⟩,⟨⟨Z331,Z4806,Z331,Z331⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5347,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2237,(R (R Z7269 u40 40) u104 104),Z2237,Z2237⟩,Z3359⟩,⟨⟨Z541,(R (R Z4949 u60 60) u124 124),Z541,Z541⟩,⟨Z1413,(R (R Z5506 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2381,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z2381,Z2381⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5108,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R Z5789 u103 103),Z1818,Z1818⟩,Z2664⟩,⟨⟨Z192,Z4733,Z192,Z192⟩,⟨Z1035,Z5242,Z1035,Z1035⟩,⟨(R u109 Z2121 109),Z6863,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4840,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1307,(R Z5392 u103 103),Z1307,Z1307⟩,⟨Z2269,Z7309,Z2269,Z2269⟩,Z3464⟩,⟨⟨Z560,Z4973,Z560,Z560⟩,⟨(R u93 Z1485 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z7498,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4409 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z929,(R (R Z5135 u60 60) u124 124),Z929,Z929⟩,⟨Z1858,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1858,Z1858⟩,Z2734⟩,⟨⟨Z276,Z4753,Z276,Z276⟩,⟨(R u24 Z1108 24),Z5279,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2165,(R (R Z7053 u16 16) u80 80),Z2165,Z2165⟩,Z3169⟩,⟨⟨Z471,(R (R Z4895 u60 60) u124 124),Z471,Z471⟩,⟨Z1347,Z5434,Z1347,Z1347⟩,⟨(R u45 Z2299 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3566⟩,⟨⟨(R Z587 u16 16),(R (R Z5018 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1533 93),Z5592,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z7622,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4579 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,(R (R Z5180 u60 60) u124 124),Z979,Z979⟩,⟨Z1924,(R (R Z6780 u16 16) u80 80),Z1924,Z1924⟩,(R Z2786 u120 120)⟩,⟨⟨Z295,(R Z4776 u103 103),Z295,Z295⟩,⟨(R u24 Z1154 24),Z5315,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2209,(R (R Z7191 u16 16) u80 80),Z2209,Z2209⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z503,Z4922,Z503,Z503⟩,⟨Z1384,Z5474,Z1384,Z1384⟩,⟨(R u45 Z2334 45),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3671⟩,⟨⟨(R Z614 u80 80),(R (R Z5048 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5633,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7745 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z4091 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4203,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z768,Z5083,Z768,Z768⟩,⟨Z1763,Z5693,Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R (R Z7803 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z178,(R (R Z4664 u60 60) u124 124),Z178,Z178⟩,⟨Z1003,Z5217,Z1003,Z1003⟩,⟨Z1996,Z6841,Z1996,Z1996⟩,(R u113 Z2934 113)⟩,⟨⟨Z343,Z4814,Z343,Z343⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z5355 u103 103),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2241,Z7277,Z2241,Z2241⟩,Z3432⟩,⟨⟨Z545,Z4954,Z545,Z545⟩,⟨Z1427,Z5515,Z1427,Z1427⟩,⟨(R u45 Z2386 45),(R (R Z7468 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4306,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,Z5113,Z904,Z904⟩,⟨Z1826,Z5800,Z1826,Z1826⟩,(R Z2677 u120 120)⟩,⟨⟨(R u65 Z226 65),Z4737,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1040 u88 88),Z5249,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2136,(R (R Z6932 u16 16) u80 80),Z2136,Z2136⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4861,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1327,Z5401,Z1327,Z1327⟩,⟨Z2275,(R (R Z7345 u40 40) u104 104),Z2275,Z2275⟩,Z3491⟩,⟨⟨Z564,Z4981,Z564,Z564⟩,⟨(R u29 Z1505 29),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2461 u16 16) u40 40),Z7551,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4458 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z933,Z5155,Z933,Z933⟩,⟨(R Z1865 u104 104),(R (R Z5854 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2754⟩,⟨⟨Z283,Z4759,Z283,Z283⟩,⟨Z1127,(R Z5286 u103 103),Z1127,Z1127⟩,⟨Z2175,(R (R Z7075 u16 16) u80 80),Z2175,Z2175⟩,(R Z3183 u61 61)⟩,⟨⟨Z483,Z4906,Z483,Z483⟩,⟨Z1353,Z5438,Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3575⟩,⟨⟨Z593,(R (R Z5026 u60 60) u124 124),Z593,Z593⟩,⟨(R u29 Z1564 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R (R Z7705 u40 40) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4611 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,Z5193,Z985,Z985⟩,⟨(R Z1946 u40 40),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u127 Z2831 127)⟩,⟨⟨Z299,Z4784,Z299,Z299⟩,⟨Z1167,Z5320,Z1167,Z1167⟩,⟨Z2213,(R (R Z7195 u16 16) u80 80),Z2213,Z2213⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z507,Z4928,Z507,Z507⟩,⟨Z1390,Z5479,Z1390,Z1390⟩,⟨(R u45 Z2338 45),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3677⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5059,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5640 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z7756,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R Z4110 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4223 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z774 u77 77) u80 80) u95 95),Z5089,(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨Z1789,Z5700,Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R (R Z7808 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z183,(R (R Z4684 u60 60) u124 124),Z183,Z183⟩,⟨Z1017,(R Z5227 u103 103),Z1017,Z1017⟩,⟨(R Z2001 u40 40),Z6850,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2965⟩,⟨⟨(R Z350 u103 103),Z4820,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5379 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2246,(R (R Z7298 u16 16) u80 80),Z2246,Z2246⟩,Z3452⟩,⟨⟨Z550,Z4960,Z550,Z550⟩,⟨(R u96 Z1445 96),Z5525,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u109 Z2409 109),(R (R Z7473 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4336,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z5122,Z908,Z908⟩,⟨Z1833,Z5809,Z1833,Z1833⟩,Z2681⟩,⟨⟨(R Z244 u77 77),Z4742,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1070 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2151,(R (R Z6941 u16 16) u80 80),Z2151,Z2151⟩,(R Z3025 u63 63)⟩,⟨⟨(R u65 Z434 65),Z4869,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1332,(R (R Z5409 u60 60) u124 124),Z1332,Z1332⟩,⟨Z2283,(R (R Z7373 u40 40) u104 104),Z2283,Z2283⟩,Z3498⟩,⟨⟨Z569,(R (R Z4988 u60 60) u124 124),Z569,Z569⟩,⟨(R u29 Z1509 29),Z5570,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2484 u80 80),(R (R Z7589 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4464,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z959,(R (R Z5162 u60 60) u124 124),Z959,Z959⟩,⟨(R Z1869 u104 104),(R (R Z6749 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2777⟩,⟨⟨Z287,Z4766,Z287,Z287⟩,⟨(R Z1142 u88 88),(R (R Z5295 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2182,(R (R Z7129 u40 40) u104 104),Z2182,Z2182⟩,(R Z3207 u125 125)⟩,⟨⟨Z491,Z4911,Z491,Z491⟩,⟨Z1357,Z5447,Z1357,Z1357⟩,⟨(R u109 Z2319 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3620⟩,⟨⟨Z600,(R Z5034 u103 103),Z600,Z600⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5620,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2517 113),Z7713,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z4038 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4623 u103 103),Z141,Z141⟩,⟨(R u24 Z990 24),(R Z5200 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1956,(R (R Z6790 u16 16) u80 80),Z1956,Z1956⟩,(R u56 Z2845 56)⟩,⟨⟨Z310,(R Z4791 u103 103),Z310,Z310⟩,⟨Z1193,Z5325,Z1193,Z1193⟩,⟨Z2220,(R (R Z7201 u16 16) u80 80),Z2220,Z2220⟩,Z3328⟩,⟨⟨Z511,(R (R Z4934 u60 60) u124 124),Z511,Z511⟩,⟨Z1400,(R Z5486 u103 103),Z1400,Z1400⟩,⟨(R u109 Z2358 109),(R (R Z7452 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3686⟩,⟨⟨Z715,Z5064,Z715,Z715⟩,⟨Z1737,Z5666,Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R (R Z7772 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4232,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5099 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1813 u103 103),(R (R Z5771 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R (R Z7814 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z187,Z4703,Z187,Z187⟩,⟨Z1025,Z5233,Z1025,Z1025⟩,⟨(R u45 Z2084 45),(R (R Z6859 u40 40) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2989⟩,⟨⟨Z354,(R Z4830 u103 103),Z354,Z354⟩,⟨(R u93 Z1292 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,(R (R Z7302 u16 16) u80 80),Z2253,Z2253⟩,Z3458⟩,⟨⟨Z556,Z4966,Z556,Z556⟩,⟨(R Z1463 u124 124),Z5546,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2421 109),(R (R Z7482 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4363,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,Z5129,Z924,Z924⟩,⟨Z1848,(R Z5823 u103 103),Z1848,Z1848⟩,(R u113 Z2719 113)⟩,⟨⟨Z263,(R (R Z4748 u60 60) u124 124),Z263,Z263⟩,⟨(R u93 Z1083 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2158,(R (R Z7011 u40 40) u104 104),Z2158,Z2158⟩,(R u127 Z3043 127)⟩,⟨⟨(R u65 Z452 65),(R Z4881 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z5424,Z1341,Z1341⟩,⟨(R Z2292 u124 124),Z7379,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3506⟩,⟨⟨Z580,Z4997,Z580,Z580⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5579,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u49 Z2505 49),(R (R Z7608 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4492,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z968,(R Z5170 u103 103),Z968,Z968⟩,⟨(R u109 Z1905 109),Z6766,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2781 u120 120)⟩,⟨⟨Z291,Z4771,Z291,Z291⟩,⟨Z1146,Z5301,Z1146,Z1146⟩,⟨Z2186,(R (R Z7173 u16 16) u80 80),Z2186,Z2186⟩,(R u127 Z3245 127)⟩,⟨⟨Z497,Z4916,Z497,Z497⟩,⟨Z1369,Z5452,Z1369,Z1369⟩,⟨(R u45 Z2330 45),(R (R Z7418 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3641⟩,⟨⟨Z607,Z5040,Z607,Z607⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z5626 u103 103),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨Z2522,(R (R Z7741 u40 40) u104 104),Z2522,Z2522⟩,Z4064⟩⟩,⟨⟨⟨Z160,(R (R (R Z4639 u60 60) u103 103) u124 124),Z160,Z160⟩,⟨(R u24 Z994 24),Z5206,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1968,Z6809,Z1968,Z1968⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨Z318,Z4800,Z318,Z318⟩,⟨(R (R Z1199 u88 88) u95 95),(R (R Z5337 u60 60) u124 124),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2225,(R (R Z7249 u40 40) u104 104),Z2225,Z2225⟩,Z3339⟩,⟨⟨Z522,Z4939,Z522,Z522⟩,⟨(R Z1408 u95 95),(R (R Z5496 u60 60) u124 124),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2362 109),(R (R Z7460 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3712⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5071,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1752,(R (R Z5677 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2557 113),Z7776,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4180 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z747 u13 13) u16 16),(R Z5080 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1760,(R Z5685 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2589 49),(R (R Z7800 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z174,Z4655,Z174,Z174⟩,⟨(R u24 Z1000 24),(R Z5214 u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1974 u104 104),Z6834,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u49 Z2895 49)⟩,⟨⟨Z332,(R (R Z4810 u60 60) u124 124),Z332,Z332⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z5349 u60 60) u124 124),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2238,(R (R Z7270 u40 40) u104 104),Z2238,Z2238⟩,Z3372⟩,⟨⟨Z542,Z4950,Z542,Z542⟩,⟨Z1415,Z5509,Z1415,Z1415⟩,⟨Z2382,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z2382,Z2382⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4256,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5109,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1820,Z1820⟩,Z2670⟩,⟨⟨Z193,Z4734,Z193,Z193⟩,⟨(R Z1036 u88 88),(R (R Z5244 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z2122 109),Z6873,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2994 u124 124)⟩,⟨⟨Z380,(R (R Z4846 u60 60) u124 124),Z380,Z380⟩,⟨Z1315,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1315,Z1315⟩,⟨Z2270,Z7323,Z2270,Z2270⟩,Z3467⟩,⟨⟨Z561,Z4974,Z561,Z561⟩,⟨(R u93 Z1486 93),(R Z5559 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2458 u16 16),Z7500,(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4439 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z930,Z5136,Z930,Z930⟩,⟨Z1859,(R (R Z5840 u60 60) u124 124),Z1859,Z1859⟩,(R u56 Z2748 56)⟩,⟨⟨Z277,Z4754,Z277,Z277⟩,⟨(R u24 Z1111 24),(R (R Z5282 u60 60) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2166,Z7061,Z2166,Z2166⟩,(R Z3179 u61 61)⟩,⟨⟨Z472,(R (R Z4901 u60 60) u124 124),Z472,Z472⟩,⟨Z1348,(R Z5435 u103 103),Z1348,Z1348⟩,⟨(R u45 Z2302 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3569⟩,⟨⟨(R Z588 u16 16),(R Z5021 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1534 93),Z5593,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z7623,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4580 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,Z5181,Z980,Z980⟩,⟨Z1931,(R (R Z6782 u16 16) u80 80),Z1931,Z1931⟩,Z2787⟩,⟨⟨Z296,Z4777,Z296,Z296⟩,⟨(R u24 Z1155 24),Z5317,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2210,(R (R Z7192 u16 16) u80 80),Z2210,Z2210⟩,Z3264⟩,⟨⟨Z504,Z4923,Z504,Z504⟩,⟨Z1385,Z5475,Z1385,Z1385⟩,⟨(R u45 Z2335 45),(R (R Z7437 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3672⟩,⟨⟨(R Z616 u80 80),(R (R Z5054 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5635 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7746 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z4092 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4207,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z771 u77 77) u80 80) u95 95),(R (R Z5085 u60 60) u124 124),(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,⟨Z1765,(R (R Z5695 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R (R Z7804 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z179,Z4667,Z179,Z179⟩,⟨(R u24 Z1007 24),(R (R Z5219 u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1998 u40 40),Z6842,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u113 Z2939 113)⟩,⟨⟨Z347,Z4816,Z347,Z347⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5361,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2242,(R (R Z7293 u16 16) u80 80),Z2242,Z2242⟩,Z3433⟩,⟨⟨Z546,Z4957,Z546,Z546⟩,⟨(R u96 Z1440 96),(R (R Z5518 u60 60) u124 124),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2393 45),(R (R Z7469 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4308,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z905,Z5115,Z905,Z905⟩,⟨Z1827,(R (R Z5804 u60 60) u124 124),Z1827,Z1827⟩,(R Z2678 u124 124)⟩,⟨⟨(R u65 Z227 65),Z4738,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1041 u88 88),Z5251,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2138,(R (R Z6935 u16 16) u80 80),Z2138,Z2138⟩,Z2999⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4865 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1328,Z5403,Z1328,Z1328⟩,⟨Z2277,(R (R Z7354 u40 40) u104 104),Z2277,Z2277⟩,Z3493⟩,⟨⟨Z565,Z4982,Z565,Z565⟩,⟨(R u29 Z1506 29),(R Z5564 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2467,Z7554,Z2467,Z2467⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4459 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z934,(R Z5157 u103 103),Z934,Z934⟩,⟨(R Z1866 u104 104),(R (R Z5860 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2768⟩,⟨⟨Z284,(R Z4760 u103 103),Z284,Z284⟩,⟨Z1128,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1128,Z1128⟩,⟨Z2176,(R (R Z7077 u16 16) u80 80),Z2176,Z2176⟩,Z3198⟩,⟨⟨Z486,Z4907,Z486,Z486⟩,⟨Z1354,(R (R Z5440 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2314 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3589⟩,⟨⟨Z594,Z5027,Z594,Z594⟩,⟨(R u29 Z1565 29),(R Z5617 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R (R Z7707 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4612 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,Z5194,Z986,Z986⟩,⟨(R Z1947 u40 40),(R (R Z6786 u16 16) u80 80),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z300,Z4785,Z300,Z300⟩,⟨Z1186,Z5321,Z1186,Z1186⟩,⟨Z2217,(R (R Z7196 u16 16) u80 80),Z2217,Z2217⟩,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨Z508,(R Z4929 u103 103),Z508,Z508⟩,⟨Z1394,(R Z5481 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2339 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3680⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5060,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1723,(R (R Z5644 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R (R Z7769 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R Z4111 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4224 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z776 u77 77) u95 95),Z5090,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1799,(R (R Z5705 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2613 113),(R (R Z7809 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z184,Z4687,Z184,Z184⟩,⟨Z1019,Z5228,Z1019,Z1019⟩,⟨(R Z2002 u40 40),(R (R Z6856 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2978⟩,⟨⟨(R Z351 u103 103),(R (R Z4823 u60 60) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1281 93),Z5380,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2247,(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),Z2247,Z2247⟩,Z3454⟩,⟨⟨Z551,Z4961,Z551,Z551⟩,⟨(R u96 Z1450 96),Z5526,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7476 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4337 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z920,(R (R Z5124 u60 60) u124 124),Z920,Z920⟩,⟨Z1834,(R (R Z5814 u60 60) u124 124),Z1834,Z1834⟩,(R u113 Z2708 113)⟩,⟨⟨Z247,(R Z4743 u103 103),Z247,Z247⟩,⟨(R u93 Z1076 93),Z5256,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2152,(R (R Z6945 u16 16) u80 80),Z2152,Z2152⟩,(R u127 Z3037 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4873 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5410,Z1335,Z1335⟩,⟨Z2286,(R (R Z7374 u40 40) u104 104),Z2286,Z2286⟩,Z3500⟩,⟨⟨Z573,Z4989,Z573,Z573⟩,⟨(R u29 Z1510 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7597 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4479,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z960,Z5163,Z960,Z960⟩,⟨(R Z1870 u104 104),(R (R Z6756 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2778⟩,⟨⟨Z288,Z4768,Z288,Z288⟩,⟨(R Z1143 u88 88),Z5296,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2183,(R (R Z7145 u40 40) u104 104),Z2183,Z2183⟩,(R Z3208 u125 125)⟩,⟨⟨Z492,Z4912,Z492,Z492⟩,⟨Z1358,Z5448,Z1358,Z1358⟩,⟨(R u109 Z2322 109),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3632⟩,⟨⟨Z601,Z5036,Z601,Z601⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z5622 u60 60) u124 124),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2518 113),(R (R Z7733 u40 40) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R Z4040 u60 60) u124 124)⟩⟩,⟨⟨⟨Z150,(R Z4625 u103 103),Z150,Z150⟩,⟨Z991,Z5202,Z991,Z991⟩,⟨Z1957,(R (R Z6792 u16 16) u80 80),Z1957,Z1957⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨Z314,Z4792,Z314,Z314⟩,⟨(R (R Z1195 u88 88) u95 95),Z5328,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2222,(R (R Z7219 u40 40) u104 104),Z2222,Z2222⟩,Z3333⟩,⟨⟨Z512,Z4935,Z512,Z512⟩,⟨Z1402,Z5488,Z1402,Z1402⟩,⟨(R u109 Z2359 109),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3707⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z5065 u103 103),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1749,(R (R Z5669 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R (R Z7773 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4235,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5100,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1814 u103 103),(R (R Z5776 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),Z7820,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z188,(R (R Z4722 u60 60) u124 124),Z188,Z188⟩,⟨Z1029,Z5238,Z1029,Z1029⟩,⟨(R u109 Z2110 109),(R (R Z6860 u40 40) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2990⟩,⟨⟨(R u24 Z356 24),Z4831,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1293 93),Z5388,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2255,(R (R Z7303 u16 16) u80 80),Z2255,Z2255⟩,Z3460⟩,⟨⟨Z557,Z4969,Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7487 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4364,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R Z5130 u103 103),Z926,Z926⟩,⟨Z1852,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1852,Z1852⟩,(R u113 Z2720 113)⟩,⟨⟨Z267,Z4749,Z267,Z267⟩,⟨Z1091,Z5275,Z1091,Z1091⟩,⟨Z2159,(R (R Z7012 u40 40) u104 104),Z2159,Z2159⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z455 u77 77),(R (R Z4886 u60 60) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1343,Z5425,Z1343,Z1343⟩,⟨(R Z2293 u124 124),Z7380,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3531⟩,⟨⟨Z581,(R (R Z4999 u60 60) u124 124),Z581,Z581⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R Z5584 u60 60) u124 124),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u113 Z2506 113),(R (R Z7611 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4503 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z969,Z5173,Z969,Z969⟩,⟨(R u109 Z1906 109),Z6768,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2782 u120 120)⟩,⟨⟨Z292,Z4772,Z292,Z292⟩,⟨(R Z1147 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2187,(R (R Z7180 u40 40) u104 104),Z2187,Z2187⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨Z498,(R (R Z4918 u60 60) u124 124),Z498,Z498⟩,⟨Z1380,(R Z5465 u103 103),Z1380,Z1380⟩,⟨(R u45 Z2331 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3642⟩,⟨⟨Z611,Z5042,Z611,Z611⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7742 u40 40) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4087⟩⟩,⟨⟨⟨Z162,(R (R (R Z4640 u60 60) u103 103) u124 124),Z162,Z162⟩,⟨(R u24 Z995 24),Z5209,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1969,(R (R Z6810 u40 40) u104 104),Z1969,Z1969⟩,(R u56 (R u24 Z2855 24) 56)⟩,⟨⟨Z320,Z4801,Z320,Z320⟩,⟨(R u24 Z1204 24),Z5338,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2230,(R (R Z7257 u40 40) u104 104),Z2230,Z2230⟩,Z3351⟩,⟨⟨Z529,Z4940,Z529,Z529⟩,⟨(R Z1409 u95 95),Z5497,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2363 109),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3715⟩,⟨⟨(R Z722 u77 77),Z5073,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1753,Z5678,Z1753,Z1753⟩,⟨(R u113 Z2558 113),Z7784,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4182,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z5081,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1761,(R (R Z5690 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R (R Z7801 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z176,(R (R Z4662 u60 60) u124 124),Z176,Z176⟩,⟨(R u24 Z1001 24),Z5215,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1975,Z6839,Z1975,Z1975⟩,(R u113 Z2921 113)⟩,⟨⟨Z334,Z4811,Z334,Z334⟩,⟨(R u24 Z1213 24),Z5350,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2239,(R (R Z7271 u40 40) u104 104),Z2239,Z2239⟩,Z3395⟩,⟨⟨Z543,Z4952,Z543,Z543⟩,⟨Z1416,Z5512,Z1416,Z1416⟩,⟨(R u45 Z2383 45),(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4302 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,Z5110,Z883,Z883⟩,⟨Z1821,(R Z5794 u103 103),Z1821,Z1821⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u1 Z195 1),Z4735,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),Z5245,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z2128 109),Z6874,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2995 u124 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4847,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1322,(R Z5395 u103 103),Z1322,Z1322⟩,⟨Z2272,(R (R Z7324 u40 40) u104 104),Z2272,Z2272⟩,Z3488⟩,⟨⟨Z562,(R (R Z4976 u60 60) u124 124),Z562,Z562⟩,⟨(R u93 Z1493 93),(R Z5560 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u40 40),Z7516,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,Z3850⟩⟩,⟨⟨⟨Z87,Z4447,Z87,Z87⟩,⟨Z931,Z5150,Z931,Z931⟩,⟨Z1860,(R (R Z5844 u60 60) u124 124),Z1860,Z1860⟩,(R u56 Z2749 56)⟩,⟨⟨Z281,Z4755,Z281,Z281⟩,⟨Z1114,Z5283,Z1114,Z1114⟩,⟨Z2173,(R (R Z7069 u16 16) u80 80),Z2173,Z2173⟩,(R Z3181 u61 61)⟩,⟨⟨Z475,Z4904,Z475,Z475⟩,⟨Z1349,Z5436,Z1349,Z1349⟩,⟨(R u45 Z2303 45),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3572⟩,⟨⟨(R Z590 u16 16),Z5022,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),(R (R Z7689 u40 40) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4595,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z983,(R (R Z5184 u60 60) u124 124),Z983,Z983⟩,⟨Z1943,(R (R Z6783 u16 16) u80 80),Z1943,Z1943⟩,(R u56 Z2797 56)⟩,⟨⟨Z297,(R (R Z4781 u60 60) u124 124),Z297,Z297⟩,⟨(R u24 Z1158 24),Z5318,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2211,(R (R Z7193 u16 16) u80 80),Z2211,Z2211⟩,(R u56 Z3278 56)⟩,⟨⟨Z505,Z4924,Z505,Z505⟩,⟨Z1388,Z5476,Z1388,Z1388⟩,⟨(R u45 Z2336 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3674⟩,⟨⟨(R Z617 u80 80),Z5057,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5636,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7747 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4208,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z5086,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1770,Z5696,Z1770,Z1770⟩,⟨(R u113 Z2604 113),(R (R Z7805 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z180,Z4668,Z180,Z180⟩,⟨(R u24 Z1008 24),Z5220,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1999 u40 40),(R (R Z6848 u40 40) u104 104),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z348 u103 103),Z4817,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R u24 Z1222 24) u32 32),(R Z5374 u103 103),(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨Z2243,(R (R Z7294 u16 16) u80 80),Z2243,Z2243⟩,Z3434⟩,⟨⟨Z547,(R Z4958 u103 103),Z547,Z547⟩,⟨Z1441,Z5519,Z1441,Z1441⟩,⟨(R u45 Z2395 45),(R (R Z7470 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4318,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,Z5117,Z906,Z906⟩,⟨Z1828,Z5805,Z1828,Z1828⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R u65 Z232 65),Z4739,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,Z5252,Z1042,Z1042⟩,⟨Z2144,(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),Z2144,Z2144⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4866,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1329,(R (R Z5405 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2279,(R (R Z7370 u40 40) u104 104),Z2279,Z2279⟩,Z3495⟩,⟨⟨Z567,(R Z4983 u103 103),Z567,Z567⟩,⟨(R u29 Z1507 29),Z5566,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2473,Z7558,Z2473,Z2473⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4460 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z5159,Z936,Z936⟩,⟨(R Z1867 u104 104),(R (R Z5866 u60 60) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2769⟩,⟨⟨Z285,Z4761,Z285,Z285⟩,⟨Z1131,(R Z5290 u103 103),Z1131,Z1131⟩,⟨Z2177,(R (R Z7078 u16 16) u80 80),Z2177,Z2177⟩,(R Z3205 u125 125)⟩,⟨⟨Z488,Z4908,Z488,Z488⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R u109 Z2315 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3591⟩,⟨⟨Z595,(R Z5030 u103 103),Z595,Z595⟩,⟨(R u29 Z1567 29),Z5618,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),(R (R Z7708 u40 40) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z4020 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4615,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z988,Z5196,Z988,Z988⟩,⟨(R Z1948 u40 40),(R (R Z6787 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u56 Z2842 56)⟩,⟨⟨Z308,Z4787,Z308,Z308⟩,⟨Z1187,Z5322,Z1187,Z1187⟩,⟨Z2218,(R (R Z7197 u16 16) u80 80),Z2218,Z2218⟩,(R u96 Z3306 96)⟩,⟨⟨Z509,Z4931,Z509,Z509⟩,⟨Z1395,(R Z5482 u103 103),Z1395,Z1395⟩,⟨(R u109 Z2356 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3682⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5061,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1735,Z5645,Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R (R Z7770 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R (R Z4112 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4227,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5094 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,(R (R Z5758 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R (R Z7811 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z185,(R (R Z4699 u60 60) u124 124),Z185,Z185⟩,⟨Z1023,Z5229,Z1023,Z1023⟩,⟨Z2003,(R (R Z6857 u40 40) u104 104),Z2003,Z2003⟩,Z2979⟩,⟨⟨(R Z352 u103 103),Z4824,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),Z5384,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2249,(R (R Z7300 u16 16) u80 80),Z2249,Z2249⟩,Z3455⟩,⟨⟨Z554,(R (R Z4963 u60 60) u124 124),Z554,Z554⟩,⟨(R u96 Z1451 96),(R (R Z5529 u60 60) u124 124),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u109 Z2412 109),(R (R Z7480 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4358 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,Z5125,Z921,Z921⟩,⟨Z1838,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1838,Z1838⟩,(R u113 Z2713 113)⟩,⟨⟨Z261,Z4744,Z261,Z261⟩,⟨(R u93 Z1077 93),Z5270,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2156,Z6956,Z2156,Z2156⟩,(R u127 Z3038 127)⟩,⟨⟨(R u65 Z446 65),Z4874,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,(R (R Z5415 u60 60) u124 124),Z1336,Z1336⟩,⟨(R Z2289 u124 124),(R (R Z7376 u40 40) u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3503⟩,⟨⟨Z574,Z4993,Z574,Z574⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5575,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7605 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4481 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z962,(R Z5166 u103 103),Z962,Z962⟩,⟨Z1871,Z6761,Z1871,Z1871⟩,Z2779⟩,⟨⟨Z289,Z4769,Z289,Z289⟩,⟨(R Z1144 u88 88),Z5298,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2184,(R (R Z7147 u40 40) u104 104),Z2184,Z2184⟩,(R Z3209 u125 125)⟩,⟨⟨Z495,(R Z4913 u103 103),Z495,Z495⟩,⟨Z1359,Z5449,Z1359,Z1359⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7416 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3633⟩,⟨⟨Z605,Z5037,Z605,Z605⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5623,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2519 113),Z7734,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4043⟩⟩,⟨⟨⟨Z158,(R Z4627 u103 103),Z158,Z158⟩,⟨Z992,Z5203,Z992,Z992⟩,⟨Z1960,Z6803,Z1960,Z1960⟩,(R u56 (R u24 Z2849 24) 56)⟩,⟨⟨Z315,(R (R Z4796 u60 60) u124 124),Z315,Z315⟩,⟨(R (R Z1196 u88 88) u95 95),(R Z5332 u103 103),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2223,Z7243,Z2223,Z2223⟩,Z3335⟩,⟨⟨Z518,Z4937,Z518,Z518⟩,⟨Z1406,(R (R Z5491 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2360 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3708⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5067,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1750,(R Z5672 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2555 113),(R (R Z7774 u40 40) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4243 u60 60) u124 124),Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z5103,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,(R (R Z5780 u60 60) u124 124),Z1815,Z1815⟩,⟨Z2628,Z7822,Z2628,Z2628⟩⟩,⟨⟨Z189,(R (R Z4723 u60 60) u124 124),Z189,Z189⟩,⟨Z1030,(R Z5239 u103 103),Z1030,Z1030⟩,⟨(R u109 Z2115 109),(R (R Z6861 u40 40) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2991⟩,⟨⟨(R u24 Z359 24),(R (R Z4835 u60 60) u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1299 93),(R Z5390 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2257,(R (R Z7304 u16 16) u80 80),Z2257,Z2257⟩,Z3462⟩,⟨⟨Z558,(R Z4971 u103 103),Z558,Z558⟩,⟨(R u29 Z1473 29),Z5553,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,Z7490,Z2435,Z2435⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4370,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,Z5131,Z927,Z927⟩,⟨Z1853,(R Z5826 u103 103),Z1853,Z1853⟩,(R u113 Z2726 113)⟩,⟨⟨Z270,Z4751,Z270,Z270⟩,⟨Z1095,(R Z5277 u103 103),Z1095,Z1095⟩,⟨Z2161,(R (R Z7015 u40 40) u104 104),Z2161,Z2161⟩,(R Z3049 u124 124)⟩,⟨⟨Z459,Z4887,Z459,Z459⟩,⟨Z1344,(R (R Z5428 u60 60) u124 124),Z1344,Z1344⟩,⟨(R Z2294 u124 124),Z7382,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3546⟩,⟨⟨Z585,Z5000,Z585,Z585⟩,⟨(R u93 Z1531 93),Z5589,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z7612,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4508,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,(R (R Z5175 u60 60) u124 124),Z970,Z970⟩,⟨(R u109 Z1917 109),Z6770,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2783 u120 120)⟩,⟨⟨Z293,Z4774,Z293,Z293⟩,⟨Z1148,(R (R Z5310 u60 60) u124 124),Z1148,Z1148⟩,⟨Z2188,(R (R Z7188 u16 16) u80 80),Z2188,Z2188⟩,(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩,⟨⟨Z500,Z4919,Z500,Z500⟩,⟨Z1381,(R (R Z5470 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u45 Z2332 45),(R (R Z7420 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3649⟩,⟨⟨(R Z612 u80 80),(R (R Z5044 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7743 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4088⟩⟩,⟨⟨⟨Z164,(R Z4643 u103 103),Z164,Z164⟩,⟨(R u24 Z996 24),Z5210,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1971 u104 104),Z6815,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u56 (R u24 Z2858 24) 56)⟩,⟨⟨Z328,Z4804,Z328,Z328⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5345,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2235,(R (R Z7265 u40 40) u104 104),Z2235,Z2235⟩,Z3352⟩,⟨⟨Z531,Z4943,Z531,Z531⟩,⟨(R Z1411 u95 95),(R (R Z5500 u60 60) u124 124),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2364 109),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3716⟩,⟨⟨Z724,Z5074,Z724,Z724⟩,⟨Z1754,(R Z5681 u103 103),Z1754,Z1754⟩,⟨Z2574,(R (R Z7797 u40 40) u104 104),Z2574,Z2574⟩,Z4171⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29590 ok29590)
