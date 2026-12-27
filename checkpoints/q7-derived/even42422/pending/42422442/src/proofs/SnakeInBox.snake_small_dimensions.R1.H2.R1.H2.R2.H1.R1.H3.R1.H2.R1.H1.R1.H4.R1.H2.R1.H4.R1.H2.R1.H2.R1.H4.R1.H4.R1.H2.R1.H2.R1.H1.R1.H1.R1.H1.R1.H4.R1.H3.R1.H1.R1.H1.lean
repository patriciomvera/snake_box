import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s35946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 107762072190996) (lf 57349)) (node (lf 417827) (lf 1135012670153392192) (lf 417827) (lf 417827)) (node (lf 1564843) (lf 8264961087021922041886) (lf 1564843) (lf 1564843)) (node (lf 70925010329681) (lf 9298167936022699835476) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 13355901063) (lf 3539291) (lf 11006246948) (lf 13355901063)) (node (lf 92919941079177) (lf 6198817661073102192664) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 9298167911833444024360) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 11007123492) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722761) (lf 756694358065217564) (lf 15571026024) (lf 9597722761)) (node (lf 131403384938639) (lf 9298059816646293913624) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 864786791201767470) (lf 13758980235) (lf 13758980235)) (node (lf 1958063) (lf 107760730013723) (lf 1958063) (lf 1958063))) (node (node (lf 711652314142883974) (lf 954857684640227372) (lf 1098979471933243440) (lf 711652314142883974)) (node (lf 93696104730989123407757334) (lf 7527091322972686172188) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307415701) (lf 112162400469046) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 747672313524437000) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3391803) (lf 81369229557780) (lf 1204363)) (node (lf 99517413499013) (lf 1008918473160097859) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107741) (lf 86867190595614) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 1062934733338279944) (lf 876647) (lf 876647))) (node (node (lf 92919001325701) (lf 3195245) (lf 11140726822) (lf 92919001325701)) (node (lf 11745468587) (lf 7822176175558769311768) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 9297969755648862617644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621353597059760168) (lf 1769595) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 29139004465171) (lf 774706001822973982) (lf 7305658340891777351716) (lf 29139004465171)) (node (lf 3691421747) (lf 138548666662936) (lf 3691421747) (lf 3691421747)) (node (lf 130306960629957) (lf 11677646894) (lf 130306960629957) (lf 130306960629957)) (node (lf 1108019665060905138) (lf 10402922576) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 101715094462613) (lf 918841538044854318) (lf 118759604486200) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 112160655638556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 109964048269376) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260681) (lf 1044953869933412360) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 91269531746326) (lf 4630814725)) (node (lf 100616656707719) (lf 116554004594755) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309039) (lf 7527055300772736909352) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 10403037198) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888517) (lf 3187075) (lf 16509747248) (lf 24740957888517)) (node (lf 90673421238059478307651620) (lf 6715398552731947221016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035937878814244998) (lf 109962706092076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943819) (lf 1071946881670430756) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657349) (lf 774711505823563816) (lf 8707691955289546227748) (lf 86321931657349)) (node (lf 64325255864357) (lf 7822176177757792567324) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465414) (lf 900818886755680308) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135041812513849524) (lf 7231790284410349322248) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 237595) (lf 107214463942708) (lf 118760544403526) (lf 237595)) (node (lf 35737953443865) (lf 8264898036627138740254) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 1008911876090413120) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 118756651696140) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3375445) (lf 9002749780780306956310) (lf 4764803079)) (node (lf 26940786663433) (lf 16912769148) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228421268288241712) (lf 9298023796645367906344) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906709733) (lf 891797948303196180) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049477) (lf 878297595049787416) (lf 135253084520516) (lf 95118293049477)) (node (lf 26941189349415) (lf 7527091320773662916632) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906183) (lf 11543429164) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676941) (lf 14496784432) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 1135014319756378152) (lf 91268055433254) (lf 1237015)) (node (lf 9002857885867424759972) (lf 7084333436405832597532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7718232147) (lf 1008905279020646452) (lf 7718232147) (lf 7718232147)) (node (lf 14020102025499227553852) (lf 129751499767816) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 8117414155484147122316) (lf 900825489529700416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 833265998702641304) (lf 783713202352799774) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832803997) (lf 116561923440716) (lf 14832803997) (lf 14832803997)) (node (lf 3326245) (lf 7231862345302922264590) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3195187) (lf 127553281785876) (lf 155659)) (node (lf 1466531) (lf 109964249645128) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 864777995108745246) (lf 1400987) (lf 1400987)) (node (lf 1585337444088922192) (lf 16912449622) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 9740205143286557491204) (lf 3440993) (lf 11006509092) (lf 9740205143286557491204)) (node (lf 128104447402121) (lf 7526983234382605828120) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 783720898397323308) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 1269808) (lf 16040927463) (lf 16040927463))) (node (node (lf 1163404) (lf 783715955829489692) (lf 16510550134) (lf 1163404)) (node (lf 1071952929991475342) (lf 112160387203096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 42336231399437) (lf 105564793733166) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973843176) (lf 1062958374113345606) (lf 15973843176) (lf 15973843176))) (node (node (lf 819742003734659206) (lf 11544059948) (lf 14496170032) (lf 819742003734659206)) (node (lf 135802102669491) (lf 864776895597117468) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 12214452278) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3227907) (lf 118756382998536) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3375425) (lf 7305793440084505690132) (lf 1597587)) (node (lf 8412490009117514285188) (lf 13691805772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980123837) (lf 116558836432926) (lf 16980123837) (lf 16980123837)) (node (lf 942147) (lf 9396248588) (lf 942147) (lf 942147))) (node (node (lf 110512261243017) (lf 3244399) (lf 130853024677926) (lf 110512261243017)) (node (lf 15772016811) (lf 9297915701458217795608) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 819749695953223724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621353596925313064) (lf 15973179502) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 46731190542357) (lf 864780749256523806) (lf 9002758795676143108132) (lf 46731190542357)) (node (lf 16308936883) (lf 6641539521041959993372) (lf 16308936883) (lf 16308936883)) (node (lf 990904631520952460) (lf 138550143057966) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727329169461) (lf 1062977065811017832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119309428007063) (lf 11678277678) (lf 891820483728162884) (lf 119309428007063)) (node (lf 9076653869361651826838) (lf 8265096193911231774748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622395033) (lf 8265060184905422045248) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244301) (lf 81373255860236) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 10066984982) (lf 13221568645)) (node (lf 127005875298439) (lf 14227767363) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575599) (lf 7084360464600666636328) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 882790748645785614) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121271134789636) (lf 3416479) (lf 12348686392) (lf 9887797121271134789636)) (node (lf 130303739125925) (lf 783709903817916440) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259987013) (lf 112161729380396) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792478797) (lf 891803996086911014) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108257235077) (lf 810740302842593320) (lf 8707755005684329529380) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 6641602571436743295004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929432590) (lf 7822338320538517733428) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 82472499068936) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 12080144436) (lf 1099008059235991632) (lf 1269907)) (node (lf 101717107974313) (lf 6641602572536254922782) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827019) (lf 138551351017536) (lf 1827019) (lf 1827019)) (node (lf 3522845) (lf 6051198666989325418510) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 972878684648570902) (lf 2617434119)) (node (lf 57727112241161) (lf 6198808653873847435288) (lf 57727112241161) (lf 57727112241161)) (node (lf 11806492703664571351088) (lf 109962437656616) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16443613413) (lf 1071941933398343700) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 864780748853870616) (lf 127556637229126) (lf 1171471)) (node (lf 61026184060967) (lf 100065759117336) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502109321) (lf 7084360467899201519662) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906480301) (lf 135250333057072) (lf 15906480301) (lf 15906480301))) (node (node (lf 47830836371475) (lf 810742495423397932) (lf 8560118003799113007142) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 783712102841171996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089987672217763986) (lf 138550545711156) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 139104597409980) (lf 6789140484234552836104) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 10551960965571011592206) (lf 105564055650368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499739) (lf 7084360459103108497438) (lf 499739) (lf 499739)) (node (lf 9298167940976408625308) (lf 9298167931624653324364) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3260711) (lf 9002749776382260445198) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 135249863294996) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1135017070347386952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575917) (lf 105563719991326) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095064) (lf 698134917183275016) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9740205152083657170948) (lf 3162467) (lf 130852890460196) (lf 9740205152083657170948)) (node (lf 128105521160329) (lf 8264852997332330070040) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115943859833552900) (lf 95669054717996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 13154607172) (lf 16577847527) (lf 16577847527))) (node (node (lf 10134659219) (lf 864780749122306076) (lf 135255768875116) (lf 10134659219)) (node (lf 26941189365801) (lf 1134990677303214104) (lf 26941189365801) (lf 26941189365801)) (node (lf 59928820162573) (lf 112161863598126) (lf 59928820162573) (lf 59928820162573)) (node (lf 1933544) (lf 108860242092102) (lf 1933544) (lf 1933544))) (node (node (lf 31337759301641) (lf 1135001672419401772) (lf 129756868476976) (lf 31337759301641)) (node (lf 135802102669479) (lf 9298023790048298139676) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 9298113876334496874550) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3449251) (lf 7231952413996934955016) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 9002902902068126203924) (lf 1409359877)) (node (lf 30239724216359) (lf 116553870327875) (lf 30239724216359) (lf 30239724216359)) (node (lf 12684992669) (lf 1134993975838162974) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 828747552983023628) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3482023) (lf 13153894448) (lf 11476770955)) (node (lf 59926672416811) (lf 7084324427007554584600) (lf 59926672416811) (lf 59926672416811)) (node (lf 56630687883271) (lf 7822284272944942678060) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638241481) (lf 16509788278) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 107212987547678) (lf 118758262046756) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 7526983236581629083676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062970472097415308) (lf 100067638165556) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104664576181) (lf 1071986464089030764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119309428007049) (lf 1135014320159031342) (lf 1044953873959944260) (lf 119309428007049)) (node (lf 31339772813353) (lf 123155772080156) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311240331416) (lf 105558888267840) (lf 119311240331416) (lf 119311240331416)) (node (lf 3178773) (lf 9395634188) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 10067378198) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 1335382) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292319) (lf 7379517376979811090472) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 1062934733740933134) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 3539325) (lf 135252279214136) (lf 95118293049483)) (node (lf 130303739076749) (lf 7084360455804573614104) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 1008900880974069804) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845393964) (lf 1062940781927301158) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 117110136348821) (lf 92369916117032) (lf 118758262702116) (lf 117110136348821)) (node (lf 103916265447589) (lf 7527046286976412385308) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750412361) (lf 9298077846437966217268) (lf 53331750412361) (lf 53331750412361)) (node (lf 135805928259766) (lf 91268592222216) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1279055281468424212) (lf 864791188308672547) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 101717107875993) (lf 7822194193255813709854) (lf 101717107875993) (lf 101717107875993)) (node (lf 1663131) (lf 1135017065582280776) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 90169483231246) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 118757322784790) (lf 9597689991)) (node (lf 31338833158153) (lf 6715317487938654404632) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953567420) (lf 92364748734504) (lf 12953567420) (lf 12953567420)) (node (lf 16443547813) (lf 85222217875478) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105863866925062) (lf 107212584894488) (lf 13288603718) (lf 9961593105863866925062)) (node (lf 91277957943850287122169894) (lf 7822284261949826400280) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 972888033719779464) (lf 98967723868206) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9298226494919463764140) (lf 1044936279022436408) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87421443301523) (lf 878307491996762156) (lf 1044953871946678310) (lf 87421443301523)) (node (lf 31339772698647) (lf 7084360458003596869660) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 7822284278442500816950) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577847487) (lf 738665114269679624) (lf 16577847487) (lf 16577847487))) (node (node (lf 122606218043535) (lf 105558888153123) (lf 122606218043535) (lf 122606218043535)) (node (lf 1007679) (lf 8264952079822667284510) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 123151745466446) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 118756785913870) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 7231871355800711905300) (lf 1138823)) (node (lf 125905692598437) (lf 954875282128011340) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094074909) (lf 918821190637289502) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 85221278351368) (lf 843877) (lf 843877))) (node (node (lf 92919001325703) (lf 3228009) (lf 11140464678) (lf 92919001325703)) (node (lf 1044936279962468488) (lf 6641584554839210524696) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 117111478853765) (lf 7527082324569524437036) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 13288562758) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161207443) (lf 10940022812) (lf 16375611508) (lf 14161207443)) (node (lf 1369121227842879528) (lf 1008889885857857560) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12249124497688531386380) (lf 11677581358) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16443662547) (lf 134148203872283) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261038683667218452) (lf 864786796906020910) (lf 127551939608624) (lf 1261038683667218452)) (node (lf 135801968418967) (lf 9298059818845317169180) (lf 135801968418967) (lf 135801968418967)) (node (lf 12617996332616565440534) (lf 138550679928886) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3358983) (lf 9002902895471056437256) (lf 3358983) (lf 3358983)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 8707908119275567382548) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 1335374) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 7379472340983537303592) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 1044920335097200652) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3211639) (lf 15570108464) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 774702704563159064) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217821735768159698950) (lf 9298023798844391161900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1049465172316979368) (lf 882795697320525860) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117108257235091) (lf 10940039198) (lf 7231952429390097743908) (lf 117108257235091)) (node (lf 29140480991253) (lf 86871887822876) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523106831) (lf 864790090273521716) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664330421) (lf 8707502788712033533960) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7969822186296669536392) (lf 900827139937992756) (lf 118760544010310) (lf 7969822186296669536392)) (node (lf 31339772715033) (lf 6715371534432717832222) (lf 31339772715033) (lf 31339772715033)) (node (lf 680011) (lf 954868679890862144) (lf 680011) (lf 680011)) (node (lf 3408153) (lf 972867688861040652) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3539279) (lf 7231862349700968775702) (lf 1105927)) (node (lf 31338833174565) (lf 15033720928) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564831) (lf 7822284270745919422504) (lf 1564831) (lf 1564831)) (node (lf 7315693605) (lf 738675560972320788) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758472325) (lf 878294296514854936) (lf 14497120324) (lf 13758472325)) (node (lf 1062944631225090188) (lf 8264952076524132401176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729796874249) (lf 8265096202707324796972) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 101165472088112) (lf 15906726061) (lf 15906726061))) (node (node (lf 7822230220957885309074) (lf 11275624488) (lf 91264834207782) (lf 7822230220957885309074)) (node (lf 134702591025301) (lf 94568469331996) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513262256791076936) (lf 1135006070466002996) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2072701) (lf 108860778528776) (lf 2072701) (lf 2072701))) (node (node (lf 846763051944411276) (lf 12215148598) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288604825) (lf 7084333437505344225310) (lf 106115288604825) (lf 106115288604825)) (node (lf 16980386013) (lf 138551887888456) (lf 16980386013) (lf 16980386013)) (node (lf 3195173) (lf 135249460641806) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 1098997066401480726) (lf 10134610055)) (node (lf 57728186064937) (lf 702645109988229144) (lf 57728186064937) (lf 57728186064937)) (node (lf 581699) (lf 116559507521576) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 85222218137622) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480967) (lf 10201096216) (lf 15972810832) (lf 10671480967)) (node (lf 131403384971431) (lf 9298023787849274884120) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296242312) (lf 819750795464851502) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1958123) (lf 107762542051396) (lf 1958123) (lf 1958123))) (node (node (lf 100615582834823) (lf 918841537910636588) (lf 891813885987192880) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 8264952078723155656732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307530437) (lf 9298023804341949300790) (lf 119311307530437) (lf 119311307530437)) (node (lf 16510599358) (lf 747672310303211528) (lf 16510599358) (lf 16510599358))) (node (node (lf 999903581552459918) (lf 1008913531800387648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548467) (lf 7527091324072197799966) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 1135030259721961550) (lf 1843423) (lf 1843423)) (node (lf 3408175) (lf 90169885884436) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 108861583835156) (lf 90117)) (node (lf 1351843) (lf 1135012667535679552) (lf 1351843) (lf 1351843)) (node (lf 1564827) (lf 100066161770526) (lf 1564827) (lf 1564827)) (node (lf 1585337444088922192) (lf 138552693194836) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 13356032135) (lf 3318163) (lf 101166076067876) (lf 13356032135)) (node (lf 128104447402149) (lf 6346391613663047041048) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 138549740404776) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 11006861348) (lf 7986798663) (lf 7986798663))) (node (node (lf 9530605704) (lf 878294296783290396) (lf 15839461484) (lf 9530605704)) (node (lf 131404458745999) (lf 918817892102406168) (lf 131404458745999) (lf 131404458745999)) (node (lf 1053954476615417994) (lf 7822284274044454305838) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943791) (lf 107760730464324) (lf 16040943791) (lf 16040943791))) (node (node (lf 819742003801809042) (lf 1008900885470511148) (lf 101163660148784) (lf 819742003801809042)) (node (lf 93696104730988573316399126) (lf 819740899860201500) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771093) (lf 9298077847537477845046) (lf 134704738771093) (lf 134704738771093)) (node (lf 3187075) (lf 828737101985349640) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3506491) (lf 1044916484390125588) (lf 1335435)) (node (lf 125906229502117) (lf 1008918479804039244) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559221) (lf 10603839518) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 698136016963354636) (lf 843843) (lf 843843))) (node (node (lf 11342651529) (lf 3244397) (lf 14496874534) (lf 11342651529)) (node (lf 11611234443) (lf 756688306053644312) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 7084369473998944649260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 15570526312) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190509587) (lf 878296495940796446) (lf 972868789983297572) (lf 46731190509587)) (node (lf 92487031301390908245950482) (lf 6198817663272125448220) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121509793800333) (lf 1135002771931185198) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 127557845606504) (lf 2007157) (lf 2007157))) (node (node (lf 119307280507029) (lf 95668451000366) (lf 1098979471933440056) (lf 119307280507029)) (node (lf 9076653869361651925158) (lf 954848888547295260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493385) (lf 918839882334961728) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 1098997065461956616) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 10066722838) (lf 9463472261)) (node (lf 127005875314855) (lf 1008922871206674499) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228309023) (lf 783718699374067752) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 738675560569667598) (lf 1990851) (lf 1990851))) (node (node (lf 42333143932933) (lf 3219847) (lf 1048624) (lf 42333143932933)) (node (lf 90673421238059478307651596) (lf 7527055291976643887128) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 126457193447558) (lf 918828887218683948) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040943787) (lf 1098968479434702884) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339658901) (lf 878296496611885096) (lf 7305793448880598712356) (lf 99516339658901)) (node (lf 64325255864341) (lf 8264898035527627112476) (lf 64325255864341) (lf 64325255864341)) (node (lf 100948774286038799349235726) (lf 7822320306140008218676) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1103514964915290292) (lf 7305577260705321746440) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 253979) (lf 98961818411060) (lf 127557845188688) (lf 253979)) (node (lf 11511025036863824265240) (lf 92369580261406) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810635) (lf 12885606464) (lf 1810635) (lf 1810635)) (node (lf 3440925) (lf 1098955282677628940) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3391829) (lf 972868789043773462) (lf 1543626759)) (node (lf 57727649128487) (lf 16912449603) (lf 57727649128487) (lf 57727649128487)) (node (lf 11806492703664705601592) (lf 7527172394363048755240) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443580645) (lf 85222083919892) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093893) (lf 810737553325326360) (lf 13154385988) (lf 112710479093893)) (node (lf 26941189349391) (lf 819738700300075032) (lf 26941189349391) (lf 26941189349391)) (node (lf 119310502125705) (lf 123156845821996) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906676909) (lf 127553751547952) (lf 15906676909) (lf 15906676909))) (node (node (lf 30238650343447) (lf 783720904101576748) (lf 7231952430489609371686) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 7379481341585722294300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 12080300084) (lf 16309199059) (lf 16309199059)) (node (lf 14020088513050675347516) (lf 134149546344456) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302559) (lf 918839888039215168) (lf 1302559) (lf 1302559)) (node (lf 864792845495894168) (lf 8264925058224903012382) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16980353229) (lf 13690912844) (lf 16980353229) (lf 16980353229)) (node (lf 3162407) (lf 7305649321597894688782) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3277107) (lf 129752305074196) (lf 548883)) (node (lf 1351717) (lf 13423108168) (lf 1351717) (lf 1351717)) (node (lf 855787295240175770) (lf 7822284265248361283614) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 193522637217872) (lf 138553498501216) (lf 193522637217872) (lf 193522637217872))) (node (node (lf 9740205152082650513412) (lf 3490145) (lf 14496858148) (lf 9740205152082650513412)) (node (lf 101716168319113) (lf 711652309242986520) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926090784102505085681668) (lf 7822203208151649861676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577798375) (lf 1007664) (lf 16577798375) (lf 16577798375))) (node (node (lf 1163400) (lf 878297595318222876) (lf 1769600) (lf 1163400)) (node (lf 1071961176664260750) (lf 9298077831044803428376) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928551710733) (lf 9298023799943902789678) (lf 59928551710733) (lf 59928551710733)) (node (lf 15973843176) (lf 1071965573368102982) (lf 15973843176) (lf 15973843176))) (node (node (lf 1253401) (lf 13087637548) (lf 129749620490288) (lf 1253401)) (node (lf 105015777091751) (lf 7822284264148849655836) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 1135007169977630774) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260675) (lf 1044909887320358920) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 882786896194338836) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 1135019264605519907) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058221) (lf 9298113863140357341214) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 738675560435449868) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 134151559610406) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 6420241640352802766872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834058006599) (lf 8264961094718503436332) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 16375513115) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801155093) (lf 864777994370547742) (lf 747687706687225892) (lf 46732801155093)) (node (lf 12282388627) (lf 6715326497336932417564) (lf 12282388627) (lf 12282388627)) (node (lf 1062962225558880396) (lf 7527091336166825705524) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13724936101522781798452) (lf 1071984265065775208) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101715094446217) (lf 11677491246) (lf 9002902928456405270596) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 116558702215196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866671304) (lf 112163071557696) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211535) (lf 9002677717688710758412) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 14496743446) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 14228676692) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575583) (lf 7822230227550390878248) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 891797947900542990) (lf 1876069) (lf 1876069))) (node (node (lf 10537246859) (lf 3441021) (lf 14497022008) (lf 10537246859)) (node (lf 130303739125901) (lf 95667712540696) (lf 130303739125901) (lf 130303739125901)) (node (lf 40136939708425) (lf 9298077842039919706156) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792429645) (lf 91269867634726) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136316053) (lf 878300894658461736) (lf 1044953871812460580) (lf 117110136316053)) (node (lf 93091568025198314593222676) (lf 6715389547731715719196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644899552838074382) (lf 918833285802065972) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1684411689229664310) (lf 972859992011096072) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 1269899) (lf 13087703092) (lf 1099009158747635792) (lf 1269899)) (node (lf 101717107974297) (lf 6715389548831227346974) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 112163608428616) (lf 1826971) (lf 1826971)) (node (lf 3359007) (lf 9002677718788222386190) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 9002839852772854530070) (lf 4764917767)) (node (lf 31339370061861) (lf 6346382606463792283672) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115624304824) (lf 8265060171711282511912) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 10403102742) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603750411) (lf 918823944382414872) (lf 129755660517446) (lf 25840603750411)) (node (lf 61026184060943) (lf 9297978751853001097240) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 7527082325669036064814) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 882806692436803640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836371463) (lf 878300894926897196) (lf 8707691956389057855526) (lf 47830836371463)) (node (lf 1499191) (lf 8264925057125391384604) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7379562420672666271798) (lf 1744981) (lf 1744981)) (node (lf 139104597278908) (lf 972867688592605192) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 10551960982613777399830) (lf 105558351306816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007677) (lf 7527082316872943042590) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 138552156323916) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 9076536752677232869390) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 9933160468) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 112155421147171) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575901) (lf 9298023791147809767454) (lf 4362575901) (lf 4362575901)) (node (lf 15101313244) (lf 10402988040) (lf 15101313244) (lf 15101313244))) (node (node (lf 10268778631) (lf 3309923) (lf 134151425392676) (lf 10268778631)) (node (lf 828755251310133384) (lf 86871619387416) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 117111747322053) (lf 9297942734051098345516) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 13154345028) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 918820090991370268) (lf 15838740588) (lf 12013707411)) (node (lf 35737416622125) (lf 8265096191712208519192) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 9298077843139431333934) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 127553751547984) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 1135014320024813612) (lf 14496563248) (lf 31337759285257)) (node (lf 135802102669463) (lf 900805692616146972) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 1008906378532274230) (lf 65426781003799) (lf 65426781003799)) (node (lf 3482023) (lf 8707691939896383438856) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 1098959680724140052) (lf 2483101701)) (node (lf 56628003266567) (lf 5772001347) (lf 56628003266567) (lf 56628003266567)) (node (lf 16980091053) (lf 123155906297886) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 882790748511567884) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3178869) (lf 13288128560) (lf 13624254603)) (node (lf 24741897609229) (lf 7527046284777389129752) (lf 24741897609229) (lf 24741897609229)) (node (lf 98530627489893313900199942) (lf 864785692227010604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241449) (lf 747687708499165220) (lf 15638241449) (lf 15638241449))) (node (node (lf 83418980840614172431630340) (lf 954849988058832926) (lf 1044925280483147812) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 711654508266242076) (lf 1482805) (lf 1482805)) (node (lf 44535523139655) (lf 7527136372163099492404) (lf 44535523139655) (lf 44535523139655)) (node (lf 134706483601589) (lf 1099009161364930670) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 828746454143238280) (lf 819754099167117364) (lf 1062968272469459012) (lf 828746454143238280)) (node (lf 31339772813337) (lf 138548935098396) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159866572952) (lf 1008911876090347584) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195157) (lf 101164465455116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 6125057705276382412822) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 704579) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564855) (lf 819747496929968168) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 1071941932995690510) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093899) (lf 3383707) (lf 12349079608) (lf 112710479093899)) (node (lf 130304812884109) (lf 7379508360984463310872) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874309) (lf 11543363628) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788191944442740780) (lf 1071947981182058534) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 117110136283269) (lf 107213658636328) (lf 1044925282094219300) (lf 117110136283269)) (node (lf 103916265447573) (lf 774704903049543708) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 98961818501172) (lf 53331750395977) (lf 53331750395977)) (node (lf 1024123) (lf 9127198728) (lf 1024123) (lf 1024123))) (node (node (lf 1279055281468424204) (lf 864791194952532022) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 106115288703145) (lf 774706003098042398) (lf 106115288703145) (lf 106115288703145)) (node (lf 999920077649821850) (lf 116561655005256) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3490079) (lf 9529851918) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 1071939182068891670) (lf 10134560903)) (node (lf 57728185999397) (lf 7084252369413516525592) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953567416) (lf 1008898681950814248) (lf 12953567416) (lf 12953567416)) (node (lf 15369543845) (lf 828744803063103510) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593105864873598982) (lf 83568655622168) (lf 1769552) (lf 9961593105864873598982)) (node (lf 91277957943850287122169870) (lf 864774697110732824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044945627757707400) (lf 7084369475098456277038) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 1071957876786708536) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 900814494413422636) (lf 8707908129171172032550) (lf 100615582834835)) (node (lf 65424767508519) (lf 7379508363183486566428) (lf 65424767508519) (lf 65424767508519)) (node (lf 1531287650685304900) (lf 864791189785149494) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16040845503) (lf 747672308155727880) (lf 16040845503) (lf 16040845503))) (node (node (lf 855771350710796430) (lf 105564055715904) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 417835) (lf 98966650126366) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 704590) (lf 6376054863) (lf 6376054863)) (node (lf 3457325) (lf 1044953870336065550) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 828743699055116308) (lf 1204359)) (node (lf 99517145063557) (lf 954875276826345539) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107765) (lf 7822338308443889827870) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 882790748243132424) (lf 876645) (lf 876645))) (node (node (lf 10268778629) (lf 3309929) (lf 101166210285606) (lf 10268778629)) (node (lf 1044936279962452104) (lf 6715371531134182948888) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 125908377247941) (lf 810742496161595436) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 1269840) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 16509829238) (lf 7748434236364146507923)) (node (lf 1369129474381430824) (lf 10201251864) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12249124496039062568972) (lf 954858784286212142) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443662515) (lf 134150821412944) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261038683667218440) (lf 900815593925050414) (lf 972885284000137272) (lf 1261038683667218440)) (node (lf 105015642742935) (lf 918820091125661724) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672278) (lf 7527172407557188288576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178761) (lf 118756383260680) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 9003056024455457079316) (lf 4630618117)) (node (lf 100617059377319) (lf 639043) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592311) (lf 8264916056523206393896) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 1062934733606715404) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3252619) (lf 15838576688) (lf 1155085)) (node (lf 59926672416781) (lf 8264916047727113371672) (lf 59926672416781) (lf 59926672416781)) (node (lf 126457260597442) (lf 7527172396562072010796) (lf 126457260597442) (lf 126457260597442)) (node (lf 7449976939) (lf 891802896575283236) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 10603749406) (lf 7305739405685070168100) (lf 99516339626131)) (node (lf 64324987412517) (lf 9297870667660967264284) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028331806735) (lf 8265006135112823734324) (lf 61028331806735) (lf 61028331806735)) (node (lf 134705544077493) (lf 81372987424776) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 972878684850667656) (lf 918833285130903604) (lf 1098987168514834502) (lf 972878684850667656)) (node (lf 35737953542185) (lf 7084306415907579953182) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007699) (lf 8265096213702441074752) (lf 1007699) (lf 1007699)) (node (lf 3424537) (lf 828739301008605196) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 7305649325995941199894) (lf 1006706695)) (node (lf 22542605918217) (lf 15033172035) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 864783493203755048) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 747682760227078164) (lf 7852564549) (lf 7852564549))) (node (node (lf 11611119757) (lf 774708756306296856) (lf 127556503011396) (lf 11611119757)) (node (lf 1062952877763674252) (lf 98966247473176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119310502125765) (lf 116559775957036) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127639757) (lf 107762541953072) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230218758660702340) (lf 11274838056) (lf 118758396264486) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 9297933718055750565916) (lf 134702859460773) (lf 134702859460773)) (node (lf 1513262256791060552) (lf 8265096207105371308084) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 70926889558125) (lf 9127460872) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 990878240020267148) (lf 12214362166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7084382990303170461848) (lf 7527055295275178770462) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101304989) (lf 954875276826361932) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 6125057700878335901710) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 8707908120375079010326) (lf 11208351879)) (node (lf 57727649128457) (lf 8264843990133075312664) (lf 57727649128457) (lf 57727649128457)) (node (lf 614467) (lf 1008898681950879784) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1044920335768289302) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222791) (lf 13087473688) (lf 16375513168) (lf 11745222791)) (node (lf 131403384971407) (lf 900803493592891416) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302231115) (lf 8264961095818015064110) (lf 5302231115) (lf 5302231115)) (node (lf 16040943791) (lf 1044942876092203076) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985488019) (lf 94568939372588) (lf 101160438923312) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 98966515908636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771155) (lf 900819986267308086) (lf 134704738771155) (lf 134704738771155)) (node (lf 15973728446) (lf 972868788104249352) (lf 15973728446) (lf 15973728446))) (node (node (lf 303139) (lf 12886237248) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 819741998834958366) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 16912449614) (lf 15101321375) (lf 15101321375)) (node (lf 3440943) (lf 91269397528596) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 9932767252) (lf 548869)) (node (lf 1368227) (lf 918844288233209928) (lf 1368227) (lf 1368227)) (node (lf 1466539) (lf 9297978755151535980574) (lf 1466539) (lf 1466539)) (node (lf 193520556818512) (lf 15033172054) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1122313) (lf 3375457) (lf 107763145932836) (lf 1122313)) (node (lf 101716168335497) (lf 6641539518842936737816) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728707) (lf 6641611587432091074604) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 11141341222) (lf 7986798631) (lf 7986798631))) (node (node (lf 9530605704) (lf 774708756574732316) (lf 15973679214) (lf 9530605704)) (node (lf 855780147877691534) (lf 7822338305145354944536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679437) (lf 864786791738638382) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 108862053679174) (lf 16040911023) (lf 16040911023))) (node (node (lf 819738705199775878) (lf 1008900880973979692) (lf 118760409694256) (lf 819738705199775878)) (node (lf 101717107957927) (lf 100066027552796) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 100061330128950) (lf 134704470204565) (lf 134704470204565)) (node (lf 3195139) (lf 882780298319101960) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3522875) (lf 828743700665794580) (lf 1597579)) (node (lf 6641602578041397330052) (lf 13691543628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559213) (lf 1134993975838097438) (lf 12953559213) (lf 12953559213)) (node (lf 843811) (lf 698139315498287116) (lf 843811) (lf 843811))) (node (node (lf 13490135177) (lf 3309933) (lf 127554489745446) (lf 13490135177)) (node (lf 15772000427) (lf 8264898033328603856920) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 819749695416352812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 15838961772) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 15944596496389) (lf 783715955963707422) (lf 8560036937906308562980) (lf 15944596496389)) (node (lf 12282405043) (lf 6346391615862070296604) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 123156980039726) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329415253) (lf 14496563227) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 101715094462601) (lf 107214061289518) (lf 1062968271664152632) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 85767678967836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493337) (lf 7822338327135587500096) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326217) (lf 1044909888931430408) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 101165136543766) (lf 10000343173)) (node (lf 100617059360903) (lf 1008922877850550356) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228243487) (lf 8264925063722461151272) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 747682759824424974) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3375485) (lf 107764488110136) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 783709903281045528) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 7822338316140471222316) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 91269867372582) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117108525703317) (lf 783718705078321192) (lf 9002893903664964468772) (lf 117108525703317)) (node (lf 64324987297813) (lf 92369446043676) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364581849158054887438) (lf 109963242962996) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9298262528114529304756) (lf 666607517010395144) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286299) (lf 1008905279020490804) (lf 129756868477008) (lf 1286299)) (node (lf 11511056563710483300376) (lf 9297915704756752678942) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810587) (lf 1135012667535835200) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 1062968268711362572) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 118757322522646) (lf 2617368583)) (node (lf 31338833174537) (lf 16913031292) (lf 31338833174537) (lf 31338833174537)) (node (lf 11806492703664705601584) (lf 900812289685913640) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15638241477) (lf 118757188919316) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 819744752580083736) (lf 13288210502) (lf 112711552966797)) (node (lf 34637904994343) (lf 7822239225953552613400) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595147913) (lf 9298167914032467279916) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484301) (lf 129752774836272) (lf 16980484301) (lf 16980484301))) (node (node (lf 47830836387863) (lf 878297596391964716) (lf 7305739406784581795878) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 7527055294175667142684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 123157382692916) (lf 14295916691) (lf 14295916691)) (node (lf 139104664395965) (lf 135249057988616) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 34636696838159) (lf 918839882200670272) (lf 34636696838159) (lf 34636696838159)) (node (lf 864792845361676440) (lf 95668115193886) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14832738461) (lf 1135019264605601868) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 8560027918612425900046) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 130851816718356) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 13422362691) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 864777995645616158) (lf 1548349) (lf 1548349)) (node (lf 123709958095064) (lf 90170356359204) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 127554355527716) (lf 79791760605869319544422404)) (node (lf 128105521160357) (lf 7822131139562495524888) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681079912863791333380) (lf 783720898934194220) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 12349300792) (lf 15638257863) (lf 15638257863))) (node (node (lf 1147016) (lf 810733698323603484) (lf 135255500439656) (lf 1147016)) (node (lf 1071961176664227982) (lf 83568655712280) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162629) (lf 109962840309806) (lf 59928820162629) (lf 59928820162629)) (node (lf 1949932) (lf 1098987171132375110) (lf 1949932) (lf 1949932))) (node (node (lf 13745439023113) (lf 1135001672419213347) (lf 134148203872304) (lf 13745439023113)) (node (lf 135802505339063) (lf 864776896133988380) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 954863182332723254) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293443) (lf 1098953083654111240) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3440961) (lf 9002893894868871446548) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1135019264605519939) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058205) (lf 1008893184392740894) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 747682759690207244) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3309935) (lf 135251071254566) (lf 1006739467)) (node (lf 1417261) (lf 6641602569237720039448) (lf 1417261) (lf 1417261)) (node (lf 56630687948871) (lf 100067101294636) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 16509747227) (lf 15638257833) (lf 15638257833))) (node (node (lf 29139004465157) (lf 918821190502998046) (lf 828752495148138532) (lf 29139004465157)) (node (lf 16308953267) (lf 7084261378811794538524) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097464460) (lf 819754093462863924) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13724904574675183108148) (lf 1099005862830047336) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 119307280490633) (lf 13087653934) (lf 118760409792580) (lf 119307280490633)) (node (lf 1515577) (lf 10469687324) (lf 1515577) (lf 1515577)) (node (lf 1008925627771322520) (lf 9298077853035035983936) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3244303) (lf 6051207673089068548108) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 129752439291926) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 1135023662652096579) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581247) (lf 8264952085320225423400) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 85221681266702) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988683) (lf 3473789) (lf 127555697705016) (lf 11610988683)) (node (lf 103915460010125) (lf 9297942723055982067736) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874311) (lf 954857684640317484) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 118758397141030) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626117) (lf 900827139132686376) (lf 1062968270321975332) (lf 99516339626117)) (node (lf 101716973740197) (lf 7084324429206577840156) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523156041) (lf 8265060178308352278580) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880247) (lf 8707538817509052563464) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 1135006073083625524) (lf 134154915151988) (lf 1286173)) (node (lf 106115288719529) (lf 7084324430306089467934) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 109956934778952) (lf 1728715) (lf 1728715)) (node (lf 3408159) (lf 6051207674188580175886) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 972885281718435862) (lf 4765048839)) (node (lf 26940786647049) (lf 6420169582758764707864) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115624304824) (lf 112161460944936) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 738675561106538518) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750407) (lf 918841536568459288) (lf 134153707094086) (lf 25840603750407)) (node (lf 61026049777679) (lf 7527136356769936703512) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 810743595673223214) (lf 128107668906121) (lf 128107668906121)) (node (lf 130307497500845) (lf 891813891691561016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832447049751) (lf 864785697394393132) (lf 9076689888258703278118) (lf 47832447049751)) (node (lf 31339772796967) (lf 95667980976156) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135158341) (lf 7527136373262611120182) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104060407996) (lf 8707601867903835865096) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10551960982613777399822) (lf 954868685058244672) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516147) (lf 810734799580200990) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 1008922871206674510) (lf 6510338135) (lf 6510338135)) (node (lf 3326247) (lf 828740400520232974) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 972867689397911572) (lf 1335429)) (node (lf 99517413531813) (lf 112161125417036) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389140541) (lf 900806792127774750) (lf 8389140541) (lf 8389140541)) (node (lf 15101313240) (lf 738675560167014408) (lf 15101313240) (lf 15101313240))) (node (node (lf 11342520455) (lf 3178857) (lf 135250937036836) (lf 11342520455)) (node (lf 1044936279962468516) (lf 9297870665461944008728) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 125907840344261) (lf 6715425585324827770924) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 13288128539) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 85767142006812) (lf 135255903092846) (lf 14161191059)) (node (lf 35737416622121) (lf 116558433779736) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249124497688531386436) (lf 954858784151945262) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7986896947) (lf 129752774836304) (lf 7986896947) (lf 7986896947))) (node (node (lf 10330428896601853558792) (lf 878300895061114926) (lf 1062977062656868400) (lf 10330428896601853558792)) (node (lf 100617327796375) (lf 7822320292945868685340) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 12214517814) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 9002893888271801679880) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 1098997066267262996) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 13086933070) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980091037) (lf 138549069316126) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 891797947766325260) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3195253) (lf 655408) (lf 11476787339)) (node (lf 59926403964941) (lf 774702704026288152) (lf 59926403964941) (lf 59926403964941)) (node (lf 98531217785703672605851654) (lf 8265006130714777223212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474212521) (lf 90170355744804) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86321931657363) (lf 86867190505502) (lf 1098968476816900132) (lf 86321931657363)) (node (lf 31339638579221) (lf 7822131141761518780444) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523139599) (lf 864790089736650804) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104664461525) (lf 1108016360619688046) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972861642219094152) (lf 864790095440904244) (lf 1098997069488488516) (lf 972861642219094152)) (node (lf 35737953558569) (lf 6346436652957855711262) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008925627771322520) (lf 12885540928) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3277077) (lf 129751768203276) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3440975) (lf 738672805482364950) (lf 13221798021)) (node (lf 1384489) (lf 1597526) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 8264961092519480180776) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 698140415546802196) (lf 7852630117) (lf 7852630117))) (node (node (lf 10537246853) (lf 734172511369134104) (lf 108864805060676) (lf 10537246853)) (node (lf 846771849111306380) (lf 7527082313574408159256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535120437257) (lf 1135001672419491884) (lf 44535120437257) (lf 44535120437257)) (node (lf 16980484331) (lf 1098969578946330662) (lf 16980484331) (lf 16980484331))) (node (node (lf 6641530511650192507012) (lf 954870334661230632) (lf 828753594659766310) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 7822194192156302082076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513254010252525640) (lf 1008905279020580916) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1007731) (lf 101164197019656) (lf 1007731) (lf 1007731))) (node (node (lf 10478020865789331144716) (lf 954863182198366262) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288703129) (lf 94568603549726) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 13422477384) (lf 15101305045) (lf 15101305045)) (node (lf 3522847) (lf 101164599672846) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 82471962673174) (lf 11208302727)) (node (lf 57727112224777) (lf 7379400274593406222360) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953551032) (lf 11274928168) (lf 12953551032) (lf 12953551032)) (node (lf 1892455) (lf 882790749182656534) (lf 1892455) (lf 1892455))) (node (node (lf 10671480971) (lf 10200834072) (lf 15570108496) (lf 10671480971)) (node (lf 91277957943849737030778894) (lf 8265006119719660945432) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8560262138234951729288) (lf 819750794927980590) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13503516619794991923246) (lf 891820483057057819) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 87421443301511) (lf 900827139401121836) (lf 1044926381605847078) (lf 87421443301511)) (node (lf 65424767508503) (lf 7527082315773431414812) (lf 65424767508503) (lf 65424767508503)) (node (lf 1531270608053633044) (lf 8265006136212335362102) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16510730462) (lf 6789149491433807593480) (lf 16510730462) (lf 16510730462))) (node (node (lf 999886538786652302) (lf 1008911880586788928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 94905178124558540946620442) (lf 9297969747952281223198) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 138546787303502) (lf 6376054815) (lf 6376054815)) (node (lf 3506477) (lf 6051207677487115059220) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335431) (lf 3277113) (lf 882786895388868628) (lf 1335431)) (node (lf 125906229469349) (lf 954875284275494988) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094009373) (lf 918821191174160414) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 891787501265010696) (lf 827459) (lf 827459))) (node (node (lf 11342520453) (lf 3342697) (lf 107763280150566) (lf 11342520453)) (node (lf 1400875) (lf 7379454317788934766616) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 8264952087519248678956) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1769499) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 13087506460) (lf 747687701318516772) (lf 1220629)) (node (lf 1369129474381414440) (lf 1134990677303279640) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 130305886871749) (lf 116559910174766) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880275) (lf 134148673929296) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261038683667202056) (lf 900827139535339566) (lf 9002893914660080746552) (lf 1261038683667202056)) (node (lf 135802505322663) (lf 7822338307344378200092) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419007622332438) (lf 900825483825446976) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211529) (lf 1062924286098538504) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 9003074038853966594068) (lf 2483200005)) (node (lf 96218610196615) (lf 1597518) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592303) (lf 94569274638376) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 1071941932861472780) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 3342711) (lf 15972810800) (lf 24740957888523)) (node (lf 59926403915789) (lf 94568200896536) (lf 59926403915789) (lf 59926403915789)) (node (lf 109964519030918) (lf 900814488709169196) (lf 109964519030918) (lf 109964519030918)) (node (lf 16040960235) (lf 1044925283906158628) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 13087522846) (lf 972878685588095012) (lf 117108525670547)) (node (lf 64324987412501) (lf 6641584557038233780252) (lf 64324987412501) (lf 64324987412501)) (node (lf 43435743043599) (lf 105565196386356) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135041812513980628) (lf 6051198663690790535176) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 972878684850651272) (lf 918841538447507508) (lf 1044953874094161990) (lf 972878684850651272)) (node (lf 35737953542169) (lf 7379454321087469649950) (lf 35737953542169) (lf 35737953542169)) (node (lf 12765696389844098957338) (lf 116561118134336) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3522841) (lf 118756651433996) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1543577607) (lf 3211601) (lf 8560027923010472411158) (lf 1543577607)) (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 70922862534705) (lf 8265006128515753967656) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852564517) (lf 85222083657748) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758603405) (lf 878296495538143256) (lf 129755526299716) (lf 13758603405)) (node (lf 1062952877763625100) (lf 9297969744653746339864) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147973) (lf 9298113870836938735660) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307900154029) (lf 108862053597232) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230220957683957892) (lf 13087604776) (lf 1044926379994775590) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 6641611578635998052380) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 116560312827956) (lf 1728595) (lf 1728595)) (node (lf 70926889558077) (lf 14496628744) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 990895282651873428) (lf 13087719478) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864792845495992488) (lf 783713201815928862) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14832804045) (lf 13690847308) (lf 14832804045) (lf 14832804045)) (node (lf 3260709) (lf 738668407435853838) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 1071939183277096982) (lf 13355835527)) (node (lf 57728185999369) (lf 85772107743256) (lf 57728185999369) (lf 57728185999369)) (node (lf 680003) (lf 11274993704) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1071941933532561430) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745353871) (lf 1134996726496591896) (lf 16509747280) (lf 11745353871)) (node (lf 105015105872015) (lf 7822320290746845429784) (lf 105015105872015) (lf 105015105872015)) (node (lf 7181295691) (lf 100067235512366) (lf 7181295691) (lf 7181295691)) (node (lf 1958119) (lf 1062957274601717828) (lf 1958119) (lf 1958119))) (node (node (lf 100615985488007) (lf 94563235029036) (lf 118759604289584) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 9297969746852769595420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007239381) (lf 109963377180726) (lf 134705007239381) (lf 134705007239381)) (node (lf 135255903944894) (lf 8707610875103090622472) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 319523) (lf 12885450816) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 7822239229252087496734) (lf 1548443) (lf 1548443)) (node (lf 1826975) (lf 14227783764) (lf 1826975) (lf 1826975)) (node (lf 3457327) (lf 9932505108) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90119) (lf 3162419) (lf 14496727060) (lf 90119)) (node (lf 1400995) (lf 109962102161480) (lf 1400995) (lf 1400995)) (node (lf 1466523) (lf 7527136360068471586846) (lf 1466523) (lf 1466523)) (node (lf 193522637217886) (lf 1135030259721961558) (lf 193522637217886) (lf 193522637217886))) (node (node (lf 9740061028098481635332) (lf 3408225) (lf 108862657576996) (lf 9740061028098481635332)) (node (lf 128105521160359) (lf 7084261376612771282968) (lf 128105521160359) (lf 128105521160359)) (node (lf 1613893) (lf 6715398563727063498796) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 393243) (lf 6912794663) (lf 6912794663))) (node (node (lf 9530605704) (lf 878296495806578716) (lf 16376332404) (lf 9530605704)) (node (lf 1071961176664260774) (lf 918817892639277080) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388921925) (lf 8265006131814288850990) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960233) (lf 1044943975603830854) (lf 16040960233) (lf 16040960233))) (node (node (lf 819742003801809030) (lf 11543085091) (lf 1098986069003108400) (lf 819742003801809030)) (node (lf 101717107957911) (lf 9297978754052024352796) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 1008906378532208694) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3219847) (lf 74772159791112) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3350935) (lf 9002839851673342902292) (lf 1335443)) (node (lf 8412526040113757855906) (lf 13690830915) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559197) (lf 8265096195010743402526) (lf 12953559197) (lf 12953559197)) (node (lf 942187) (lf 10403020812) (lf 942187) (lf 942187))) (node (node (lf 13490266249) (lf 3162479) (lf 129753513033766) (lf 13490266249)) (node (lf 11745452171) (lf 92369177608216) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 7822239236948668891180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059530792) (lf 15838699628) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 29139004497941) (lf 810734798842003486) (lf 8707610890496253411364) (lf 29139004497941)) (node (lf 12148170899) (lf 6420178592157042720796) (lf 12148170899) (lf 12148170899)) (node (lf 1062970472097464516) (lf 9298167915131978907694) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727329415221) (lf 14496563323) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 119307280507017) (lf 1008901980485607470) (lf 1098997068683182136) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 10469621788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307448473) (lf 918839882871832640) (lf 119311307448473) (lf 119311307448473)) (node (lf 3195149) (lf 8781713103371979554824) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 108861718052886) (lf 11074084997)) (node (lf 127005875364007) (lf 14228414548) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575607) (lf 95668786282536) (lf 12953575607) (lf 12953575607)) (node (lf 1597603) (lf 85221681004558) (lf 1597603) (lf 1597603))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 108863999754296) (lf 9887797121270128132100)) (node (lf 95119232770189) (lf 7822203197156533583896) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 8265060173910305767468) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 882796796832153638) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190661) (lf 878297596123529256) (lf 8560181053094384680996) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 6420241642551826022428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465358) (lf 918833285265195060) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041811574325428) (lf 8707529810309797806088) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1302683) (lf 12080930868) (lf 14496563280) (lf 1302683)) (node (lf 106115288719541) (lf 6420241643651337650206) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 123158187999296) (lf 1827027) (lf 1827027)) (node (lf 3490077) (lf 81373390077966) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3473749) (lf 1098960780235505686) (lf 4764852231)) (node (lf 57728185999399) (lf 5829873772398985314328) (lf 57728185999399) (lf 57728185999399)) (node (lf 11806492703664705568816) (lf 900812290222784552) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15638241445) (lf 1044920335634071572) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980775231620) (lf 864774695634100248) (lf 14497136710) (lf 7527046286980775231620)) (node (lf 26941189316623) (lf 8264961083723387158552) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906181) (lf 138550008840236) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484269) (lf 130852286480432) (lf 16980484269) (lf 16980484269))) (node (node (lf 47832447000599) (lf 810742501865848876) (lf 972878685722312742) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 783712102304301084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 9298167918430513791028) (lf 16309182611) (lf 16309182611)) (node (lf 139104597410012) (lf 738665108900970504) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 10551816850382935736334) (lf 105558351282211) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516157) (lf 9297942726354516951070) (lf 516157) (lf 516157)) (node (lf 16980353181) (lf 123158993305676) (lf 16980353181) (lf 16980353181)) (node (lf 3227943) (lf 8781388847497343172622) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 134150351650836) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 13423370312) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575925) (lf 8265006123018195828766) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095064) (lf 129752774959212) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9740205152083657170950) (lf 3539297) (lf 129753378816036) (lf 9740205152083657170950)) (node (lf 128104447385737) (lf 711652309779857432) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 8264925065921484406828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 13153894427) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 878300893853155356) (lf 130857722298476) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 10201186328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 7822338317239982850094) (lf 44535388872717) (lf 44535388872717)) (node (lf 1949928) (lf 1107994370387132486) (lf 1949928) (lf 1949928))) (node (node (lf 31337759301653) (lf 1135001675037114412) (lf 127557845188656) (lf 31337759301653)) (node (lf 101717107859607) (lf 105563585773596) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 116560447045686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 74775381016584) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3506497) (lf 891794095449096212) (lf 872488965)) (node (lf 1368103) (lf 1135019269370642508) (lf 1368103) (lf 1368103)) (node (lf 16980091061) (lf 10603905054) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 85221546786828) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3342703) (lf 12348489776) (lf 9597722763)) (node (lf 26941055131661) (lf 6715389545532692463640) (lf 26941055131661) (lf 26941055131661)) (node (lf 47834057990151) (lf 864785691690139692) (lf 47834057990151) (lf 47834057990151)) (node (lf 128108608430249) (lf 16510050422) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46731190509573) (lf 86866653634590) (lf 891802890870849572) (lf 46731190509573)) (node (lf 16308920467) (lf 7379409283991684235292) (lf 16308920467) (lf 16308920467)) (node (lf 8707854107422429315212) (lf 8264961099116549947444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576213) (lf 1108013062084804712) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119309428007061) (lf 1135002774548742190) (lf 1098986069003206724) (lf 119309428007061)) (node (lf 35737953558581) (lf 1134992876326535196) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866671256) (lf 954868679756595264) (lf 123159866671256) (lf 123159866671256)) (node (lf 3326223) (lf 90169349013516) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 135249997512726) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 1135023667417153620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292335) (lf 98967321215016) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1044920335231418382) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758472331) (lf 3506557) (lf 129754720993336) (lf 13758472331)) (node (lf 130304812884133) (lf 6715425574329711493144) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120453641) (lf 94563771990060) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429720636300764741676) (lf 1044926383417786406) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108525670533) (lf 918841537642201128) (lf 1098997067341004836) (lf 117108525670533)) (node (lf 134702322573477) (lf 7379472334386467536924) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412365) (lf 112162266251316) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781943) (lf 90169080578056) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279038238836817932) (lf 1135006070465912884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288719513) (lf 774706002561171486) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 13422411848) (lf 1728667) (lf 1728667)) (node (lf 3440927) (lf 675618018021261326) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79187223900077411688054791) (lf 3424599) (lf 972886381230080022) (lf 79187223900077411688054791)) (node (lf 57727649128485) (lf 6641530511643681980440) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115624304824) (lf 9298077839840896450600) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 747682760361295894) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 83568118751256) (lf 135253218738246) (lf 43433863667727)) (node (lf 91276186993368266130636814) (lf 864774696573861912) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044953874296258756) (lf 8264952088618760306734) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127393965) (lf 101165472284728) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517546404981246148614) (lf 864785690951942188) (lf 1098969576328790054) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 9297942725255005323292) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135158293) (lf 864791189248278582) (lf 64327135158293) (lf 64327135158293)) (node (lf 1139544861982818492) (lf 9002749773083725561864) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 105014031999119) (lf 954868679756505152) (lf 105014031999119) (lf 105014031999119)) (node (lf 516123) (lf 810734800117071902) (lf 516123) (lf 516123)) (node (lf 6510338127) (lf 14227767374) (lf 6510338127) (lf 6510338127)) (node (lf 3375405) (lf 972886380693209102) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 8707601874500905631764) (lf 1597573)) (node (lf 95119098552453) (lf 112155421147203) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074925) (lf 109961766567966) (lf 4094074925) (lf 4094074925)) (node (lf 15101296856) (lf 747682759421771784) (lf 15101296856) (lf 15101296856))) (node (node (lf 13490004103) (lf 3211625) (lf 11006902308) (lf 13490004103)) (node (lf 1044928033423917192) (lf 6346436649659320827928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713432342661) (lf 7084360466799689891884) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 13288824902) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013723795) (lf 85767678877724) (lf 135256305746036) (lf 12013723795)) (node (lf 35737416605737) (lf 9298113859841822457880) (lf 35737416605737) (lf 35737416605737)) (node (lf 12248998395249496195084) (lf 95663283617838) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577896691) (lf 130852286480464) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261021641035644936) (lf 819750800632234030) (lf 1099005860212703280) (lf 1261021641035644936)) (node (lf 135801968418983) (lf 109961632350236) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672326) (lf 123157516910646) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3547567) (lf 972886380290555912) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 118757188960276) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 123151745400899) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9298023808193998979228) (lf 6420241649148895789096) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990887) (lf 85221547048972) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3277173) (lf 1769520) (lf 13624270987)) (node (lf 26941055082509) (lf 7822194189957278826520) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 105564659515436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638012073) (lf 828752501791981604) (lf 15638012073) (lf 15638012073))) (node (node (lf 99516071190675) (lf 1008893184392585246) (lf 90168543805476) (lf 99516071190675)) (node (lf 64325255864371) (lf 711654508803112988) (lf 64325255864371) (lf 64325255864371)) (node (lf 61028331806791) (lf 7822284277342989189172) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664461493) (lf 134149009530996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972878684850667668) (lf 864790088998453300) (lf 118760410185796) (lf 972878684850667668)) (node (lf 35737953558553) (lf 6420223629252828135454) (lf 35737953558553) (lf 35737953558553)) (node (lf 778323) (lf 1135012667535769664) (lf 778323) (lf 778323)) (node (lf 3277079) (lf 135249326424076) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7231862348606289805445) (lf 3457359) (lf 6789140491931134230550) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 138546787303491) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564847) (lf 100066832859176) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 9932333076) (lf 7315693637) (lf 7315693637))) (node (node (lf 11610988677) (lf 756694357796782104) (lf 13153992772) (lf 11610988677)) (node (lf 1062952877763674276) (lf 810731501045317656) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259970569) (lf 954857684774584364) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726093) (lf 1107976778201088038) (lf 15906726093) (lf 15906726093))) (node (node (lf 7822122132367603810436) (lf 107213658701864) (lf 882796790993518630) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 774704903586414620) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513262256791076940) (lf 12080234548) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1007723) (lf 107761266884616) (lf 1007723) (lf 1007723))) (node (node (lf 103914386137229) (lf 1008906378532118582) (lf 103914386137229) (lf 103914386137229)) (node (lf 101716973658265) (lf 9297933719155262193694) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101305037) (lf 123158724870216) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 107761669537806) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 1071975468637208598) (lf 13355786375)) (node (lf 31339370061833) (lf 7526974227183351070744) (lf 31339370061833) (lf 31339370061833)) (node (lf 565315) (lf 8265096200508301541416) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 891797948437413910) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222795) (lf 10939990040) (lf 15838576720) (lf 11745222795)) (node (lf 96218744414351) (lf 105563317338136) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258696) (lf 7822239238048180518958) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1648378493358686254) (lf 891820488761327684) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 100615985504407) (lf 918828892922937388) (lf 882806686598234160) (lf 100615985504407)) (node (lf 65424633159703) (lf 810733700068573212) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531287650685304852) (lf 105565330604086) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16510730430) (lf 7231871349203642138632) (lf 16510730430) (lf 16510730430))) (node (node (lf 999903581552459926) (lf 1008911876090257472) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564861) (lf 7084369466302363254814) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 15033172046) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 6789077440436839301140) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 891794094777827348) (lf 1597575)) (node (lf 125905424130181) (lf 112155958018115) (lf 125905424130181) (lf 125905424130181)) (node (lf 8389107757) (lf 112160789856286) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 85221278613512) (lf 827427) (lf 827427))) (node (node (lf 13490004101) (lf 3178861) (lf 108862791794726) (lf 13490004101)) (node (lf 3154485291) (lf 7527028270378879615000) (lf 3154485291) (lf 3154485291)) (node (lf 125907840311429) (lf 98967589650476) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621353597059760200) (lf 1769627) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 15944596496403) (lf 878294296917508126) (lf 6789149506826970382372) (lf 15944596496403)) (node (lf 1466419) (lf 123155503644696) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 1008901980485763118) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 135250333057104) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 918829992434565166) (lf 9076689898154307928120) (lf 84122774184073)) (node (lf 135801968320663) (lf 918820091662532636) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248573974) (lf 7822320312737077985344) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227913) (lf 1098953083654373384) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 90170020102166) (lf 4630683653)) (node (lf 127005338443943) (lf 138546787237955) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592287) (lf 7379481348182792060968) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 698140415144149006) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 3449251) (lf 16375513136) (lf 42333143932939)) (node (lf 90671650296583557193433100) (lf 9297933715856727310360) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035937878814244998) (lf 900814489246040108) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 1062939682415673380) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 1134993975838007326) (lf 8560118002699601379364) (lf 117110136283283)) (node (lf 31339638464533) (lf 7084306414808068325404) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 9298023803242437673012) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041812513980596) (lf 666607514862911496) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269787) (lf 98961281540148) (lf 1098997069622706246) (lf 1269787)) (node (lf 31339638497305) (lf 7822176178857304195102) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 9298113881832055013440) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 972885281047347212) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 8781388851895389683734) (lf 2617319431)) (node (lf 31339370061863) (lf 1135030259721961539) (lf 31339370061863) (lf 31339370061863)) (node (lf 11806208975238779568176) (lf 105564391079976) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 882790749048438804) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758734477) (lf 783715955561054232) (lf 134153572876356) (lf 13758734477)) (node (lf 1433647) (lf 7084369463003828371480) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 1008900880974135340) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484325) (lf 10402529328) (lf 16980484325) (lf 16980484325))) (node (node (lf 7822230220957885309060) (lf 1134999476013858856) (lf 1098969576328527910) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 6715398554930970476572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 9298113875234985246772) (lf 5839167571) (lf 5839167571)) (node (lf 14020102025499227619388) (lf 127552476479496) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 990895282651873420) (lf 1135007169977540662) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864792845495992472) (lf 7822203200455068467230) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353237) (lf 8265096220299510841420) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 6789140487533087719438) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 91270471270436) (lf 11208417415)) (node (lf 101716168335525) (lf 9297861658262689251352) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 123156577386536) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 1098963531296833558) (lf 7449927751) (lf 7449927751))) (node (node (lf 783713206178758790) (lf 1134990677303123992) (lf 1048656) (lf 783713206178758790)) (node (lf 131404458746023) (lf 109961363914776) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 7527136368864564609070) (lf 15772262603) (lf 15772262603)) (node (lf 16040911023) (lf 1071964473856475204) (lf 16040911023) (lf 16040911023))) (node (node (lf 6715326495144419672198) (lf 107213927071788) (lf 1044936275599491120) (lf 6715326495144419672198)) (node (lf 93696104703966975552176150) (lf 7084369465202851627036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 918834385313693750) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926889394241) (lf 9002758780282980319240) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 352291) (lf 13087801408) (lf 352291) (lf 352291)) (node (lf 1564851) (lf 819741999371829278) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 123159530176596) (lf 1843297) (lf 1843297)) (node (lf 3506479) (lf 101165002326036) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p35946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fa99ec459267717f40fb489d913a1fb2420d22f10814ce63529337a572225299ac2e904694cce04187caa6631c5c3378648a65f19bc2bf92bea3cb11fc8f2489d904e2274350532d811a1e8e44187a2a657069c03980aaa6531a5c1d4c07709810e9e1d383ff07514c9e33186b8a55b07ec95647b783fa1eda992c44d241d4c8e0fe837304ce08dc96586a68f5b22ec3d653218026003c0bf531f801e06023dbc67d00d208da25dc481097505be0fe810f031e0dc411b816f0fd222ac3db436980fa12fa1b2c36907f20d92916c083245934fe98e8d3f083e325a98ec415081e1044650531b8b7e4c662298778830f432c0c990068307061c00d8182a62f0eec9885119a232425c1a290129e773cec7b183451e9d4c56101804d04494c4e21f85f1252d4c4656d83c11a794c3e0888154a61b1ca45d5530b8baa1d1e2d1860e8e831d1c3178740a3df008406991eea61323343f9c8b10fe54c1e33d86a4a60b0a7c17953038ce608b2980c7170e7d0e3638b866f0e7d0e261c683890815094e228845504a54bfe22783a0a5fb04440c052fb9096232442952f9904e2272108c1fb00720af410852f78222056a97ac15106c54bce35e86f0a5e31c5c3a152bd87ea4af446251ff838e47fc2e952ef840a4bb634c82528c2f11fc2ea85d70951185630b85bf0c2920961fa88331049205645f8814a5d711fc33784a90bc2161423441df838a077a974c5fb0c1d4b9e2b18720916b230c45a52e5840e0a8c01552c780c24b1a971d1db07b20552970c687096b11e425a52df88f201b425b48b78fba22ac45b52dd864a102a96dc05302ad4b6610286950c914b5e11b92d591221e6a969c2850d2a01d412745798af24afa968c08b0fb31f64967c8c30f39226644c880591762012966c6a3046a4b2e44888949007230440152c9a572216a963c479096a4b16045883f907e23043cd52c38ae64b064658865917e219295fc47f09d2012425352bd91a6207a230c43d08c14aee4438606891b11dc24652b9918220fa95bd2b72572429412b908ca57309bc131907ea56f420485c825d21314ad62e285d10a514ace0fd8210a56311dc32884d30919032606492af8f521f6a956c33f0ca600f410952ab8e721daa954c11102ad4a9e27d8516a54b17f422c877aa3cf11448f35297a52e181a951c5dd092614a2950c77707220c3294fc1c30886058c0f5529d8386111407781eca4df10f493747358e6a1cbc324529b883e1b343b052998c124a5e23292959116223441741f7838e07da949c44d0bf21de434884290bb21db435e815ea52317e4947c44d0ef54a362cd928b8f221f3a944c5e30ed9057e3b5876d0e2e19a4324415982b2004c0af44758406011c3388357051608aa239c47507ee11ca3c3c05309451e1600687870f094a1e36085028987020426147bb917e1eea261c4810d2e130a942c4570ef94a0e33284a0a50308141c7828704a149fe3298210a4fb114c3bb527b8b0616ba93cc71707261d4293bc32d081549d62ee852ca4e70c941d1527180a6056a937c41508c949b60108180a4d704440c2481d91562072934c47f04060154015526789ba4962932c66b0a4212a2931d2630d491ece46187b2914f23044534e539ca6174a931d25f112d49863398055094920ee441883aa4bf230c3ec525d8e2e1d4292dc33307bd496634692568227044c20547e180a20d740ad478f8f1e1f8205cc1cb017112f624084bca4af120425f524f8d261a6c18347cb8902493a3cbc7d50c121e5c447414f829e1f2a92ac54324a71e4c3e8525184a61a5434c877ca49f1a6c25f524d8d320942925c20504a54926088817ea48f10c40ee485190a2053e4698884827b053c09e802a829304e40a4802aa48b0a8418541dd8bc20772921c5dd0b11490624084c2a47f120434d84c2a44b0714912523d840a1a6c129523b884e11c291cc8370f5322ec3d45237885211c2911c1c5244548d64698850907320e43dac8ab0f69228e45d88a2a4671c5c39e52318bae14a2407c797101d48be4618834a45b1a6c128522b910a21ae469886a90af1f0444347938f26215a3f8c8c90fe148a643588d3118921ce44688728f231e44437522790e6223440c521b838a486a912c5e52447109c0ef52219076220c3ef51d58bca475290fc80d117e1f0a90dc5e72435487641a88c3112d486e21a81dea433203445f88caa42f0a8418352158f2a233a909c0bb0d8e482a908c42508d5483e1ea91d8861f0eac202830ea41b081c104840aa4170a8416d520987f60c1a3afc7530ebd47ae21d91eaa40f47cc231520590561f0646487c0a4070854900c42b05a947fe08c81f6a3fb120c24285d2a3f7157c2cd51f9864a47d28fbc41508262e628fac2a10856102a0e8c1c103a147ce463882aa3e310b40a18468a3df077c0ed842d02b547b617983f306f947ae190837ca3d3052c0de51e7838e05dc0fb51e58cde129a448c8c10fc520c63cb883090031e5c40047838f06224431547fd91621ff23fbc8d30fed478e088802a83f3071c0fc48c79192231a8f0c82923bf234c3e547d3911a1f4a8eec0bb05b5476e1e991d9884611aa8ebc42b05ad47560e280e50862077a8e9c5ef0be2308a3cac7950f8d07760e2814503b911a60e281dc88cf11a41f38466a3a3070420981d0a39f070c2f8843f03d5) (ReplayFast.packedGroup 6 0x4eec084864b22720a147ef8539227544e612a84bd211244e429c8fd0a273451c7f19121225e19f49da8891112a1a8c9d7864d2286148c8a4464b80e612f412a93bf050a3f7c89f913b00ce19ec25a88432572217c44a85550d464ebc282864b094a44e29dfc255097a4b5a9dec1a521054eee0399317a62e42229dcc3fb08d14ede33d84b4a76b0194173867d04694ebe32886a2a7373f942668fe2a6d33f942698fe0a68b19ec25a92c90ab123060399089097a2304845932b26830a2412a8fd1210e420483f806705ce1a1c11a87e7100a4d1484b533184be4202460c8c12656422a991c50f256123069918073097a3f44843853911814c8e0399317897a4a6a96bcfd1210e41fc8408067259b1a1c17387ed8fda4b82953c66b0949230646082551fa242348438067254319ec25a92b9112a1a9a460c073275e1f2c7e8908d20fe425403288c0a53742342669086a527032c015527fa76a1a1c17387eca4a317ec0fc51eb8bb6076a7f3c5390a6e3f9a3f6c8470fda08d2892d1eb2266097c89251eb84ce09e488e48d38d2a093a464c7b50019230e038925681e7019407948c18cfa4c8a45fc26525ad22ee22992a0916319f496648ab8c9a4e6a449c20524a1223602d93408c3f01a430f488b88fe4cc2441c06d26d1220622d931690ff07ec93f487d8ea64a6a43dd293252121e62a792a683cf070c0f341ed838607b23b1c7530ec5083e0fd820e842707ec10941d38382074a0eac1c103a9073e0e081ce891711dc245449188ee1242419c3af23d507ae0e181ea83d3070c0f444b788f212da11ac1fd046912ce23c84b2897311e425c47618ea61d823eac8330fa91f2641987c88f7b20cc3de480b911a202a427c88d1115209e446884e8f4b209c3d2478d91061e32422c88310892136458884c901b22fc406480991922022403c8c9100d212e464884a9043234c410406f91a601ba408c8d310211e2e455878a90bf22ec42f432391860c8a3d3c8c30f4d1e6646087988f0323043c0462b912618aa2dec8810b7921de43d85bc904721f42de482190ee16f2405c87f0b79202643c85bc87eb208c1fa480790420fd2191c80906451e6640383228f17202c191406f8f3201ba006c78b00191e263c4800c8f031e04006478d8f1a00329dac68700da14e425a5363838a4d8a9d9c69309754db6033936ca68f01b49a3436989020da2129c20504a54c0e10193028423196410852e180da4b82943c483250d4a762fb929ca55b09cc956478788fe1e1a932c47f24c94a0e23f92828237072408d42ab840e0aaa127c205049d0936102824c8a07120c28141d9838a07620edc1c503b507860e281e0845b080c116422b840608aa113c203044d08a610182288497081412544a388fe128a254c47f09510cc610483308ad312142b44225840608920fac1c703e907ce0e381f2a76310843af44a588fe1292250c47f0941493603f924ca75f1a5c260528180fe4a0291ec0832479498623f9260a75b019c0368fdaa757101420083a2a7530f8421183e2a74f00ac31c824ea74b05c401542dd81ea00aa11bc67d03fa4e4c11b42d985b20fec16e53a389be495a9d0c07724814b3613192cca6531a4c92b52d389c647e624093288f8f210425a45238cd6148a17fc44f23f10be63e383f5111a208a128c28500ea0814969869505f20bfc128539f8666056a9cec075050a4d3a3f6c8270fd94e6e13c86a2a7331404296425184a24e5e1c2840aa59b07f417492cca72b0124274932aa7274b2c352524d840a0e7c92653918ca24c1a9c7c20507221a6412651ef8bca47ba9a7c205269d4e3644388639192218a9c5d20508bd4e2634c839124b94e1e040923ea70b020c91f448f88ee123a9c1c64f0d494e060fe8236a5db01fc102839f25d948b6102922ca66b07f499a486f8b7a21bc45f887aa45b0e3c91653418cfa4d029bfc07d24814df632886770d454d3e34c934ea6eb124c2d752f98f4a4be43515359a5f21e92457c1ab26e922a696a80868f5f02049ac44c189020204260416f80d205ba37ac5dd0b150ea6346823989020ea2079c2e70d0e07f423c853f0dea22a445788bb104e210c3f387af097208e40b680f28deb14fc35dc6bb0de9228646188a0a6f722ec454535d8576195c289935c8fc71f8c18c5379804203fa401c1fd10054dde0d69375808a02aa9a1c66526854dce2fc8612a68716049a1481f91a6207c1fa5371889a11c29a0c1fd04c24d029b7c3430ae204ca9b6c67f0a7e12d29b5c42f06bd4da61b89346897f120434684e5097d1646102922c8b1b16342e08590894f11fc2535367896a4d9607887ad10854d8e2f081da900708d418d87e390061f8a9b0c68f05124d4e2759352a6bf0e4c0c2461f8c3e18641b882368a4711fc0278522a6bb1aec367535b8e3e102a9acc68d0902138426053578c7218ec01545238a4a129228fc5230a3e174a1cec71b08150e5e1cb839d08154d561028250a6a7199435c53518042039a048c4570815023e047800101214d3e1c88250a69b11dc01a848ea4d70684935534b817604329a1c47f26854d263e087cca59f0aa42054835a59e20d20aec1d702b91a160fe868506ee08da9a1c05326854d1e0fe8687046d4a063479280a68b117418d534389ce129a96bc1fd03220dc496b808ea6830b9c11a533f85be)) (q (ReplayFast.packedGroup 6 0x4fca848c65f21210f1622e83c482bb012c0ae54198ce60154965541780fe0e3c9aa541580a219c41ae822aa82721b42cb5411809e128a2abc4db0aad503e32993d8a81b19cc02a84a8a50f111c90740b381664a1a9a2d345011d502e04593458f464d12a04c67b09a200cca03c65327f5501636182aaa80700d4046540180b6022a9ffc27f24591f2e26d87caa7fb015425353fba5f2022a3eec7dd04254fe6282848ca67319dc29b9338a7ef015496651e580a647929fac48f091a157c411c519109a208a966c28325994cd63409334a7e70a3433393f186aa08aa9f7c08324cd4fb632f848ca43b197c90e53eb8cfe00bc29b92c6a7d313fc36253e7864a0e923eec7dd02651fa63da87e8a7cb199427386b8a7c7022c96a8234a7c31a3427086b8a7bf1a3c35c52d78d36093a1a8c35125ad4f7603a80aaa7b713343514c638a1e318a99cd33909694f6601c82b725654f5e01f833f04254cae2768047051e4caa9eac06906e24e029e9c86510ed4f46338822aa293452444b53cf864a113c1d248998632226430c53cd8c5a495a9e3c62d04514e7e215920aa73b037c295539b851e011c03a92cca6d3199c11453658d364e8a9a2c89b0c314d0629c9344a64720f43c78212a62f0194173867d10054b5e1668224a59b1a3c33392cba6aa093c11582ff04514a6e339822aa4ff19cc1145271808e089291cd2ad23f3194c9315149a4be084a8a3c077097d1f763da87dca287050c89cc42d2243179423450918082123c109856b273d1f1e33e87c6902719f413482348a63204c1be452b8a56170c29847ed8d0e01b417485370fd94236180905f8d2a492a16ec11105ba4bf2469c30111a53f4689c889c81e703cc7e8505d879e11aa165c2cb0d7e02c282cc03b0a1e416282dc6071012221a82cc55510ba216c91792b922914156033936d05d64d92829c11124e140fe192835e9fc71a641274fdb865a4b9a341c2a90c9103ce7f18067211214e47ed80f3207e4e74262908b212a13b42748683211a421425a86512572225434f484190824db281fcfe300ce422429c80f3098a420c84584ed09d2423484292cd0f113fae2c284a89fd31b0c058c0b105553f8e7f190869fcb141c4104fe39fb601d491f4fe1889611c27edcfd120fe03cc7ed84ed21153f6e07984c51fb6422484088c104c642327efc657015a00ec15d80c7247212327edd07f01e63f8407984c51fbe138c7ed4fe189ca421a7edd1211fb53f7e898914b0d4f098c3534fdba25e1a9c8a34fc988a6102a6e6c7c123a135ee1fd81de870f0e1c0c24c158d264902460c06524fd1f1e46093b48d4f4ed444886a68f1319ec25a865126711aa622c864b8bfa07e225cc5d70a4d03ce7e884b900ea1aa482990890c961aa407984b90f8e01d43e58789210d2a7609f811a913b00ec99147c780ea1f2c44e80ab0092010c3e3489d80ea1f2c82d80670a72095482e44b99fa212e4354864b01e640fc3c4d0890a721e2457d47b78cb6123a25cc4b90752421a3c4cdcd02ce05946bd8d2d182912e625c8fd08aaf160425344b9a112192c07993c10f121aa43db92b7097234b42ab47b7a78203cc844914304aa4b5a3c4d05b0a7241522abca9d18ce05945de44b9953a319c0b38c5082df0b9c11a40f38d524224079816f1fb601d43e58fe12736012414480aa82df192c0798fcd21161aa484480690f120ea47f18fe10d0e1994453850502de4cc42d993531fd617fc34485951fce12e4964855682df192c0798fcd21121aa4845878907523f849a18fc9265e3fa47f1868704aa0a447ef8365031e0d0c0b784ab15ad1e269cd8fe526d201dc8fc867d00924cbc7f580ab1fd20ddc12a864f113a1eda079c6a901e61e2403a905385124b2c055478981e601d484487cb25351bde3c480f081e71aa49a093172782422c32590890b6617fc9e686f720fe042484493c721024d4c2918689211e03cc84848a78092199425246f78a72416482980490cca4d4c34384a50d12141482f855705da216c45386f6a79b4f048435341a62e0a4484193c126824c5a9e5c5c90c254cc634586b88d533f4484581b1035a4f0435490892796028c843853926621a3c99383651ff2424c6a0834321054cc68448539210641fc99892d6a79706c484490870a72028c8418c65259a42329e4c42708d14a8622581f2a0bb4a8482e52cd84f2420282ad05300ca416c82e905504c64b32696c45103e51aa684493c91fa21aa40d6908a8d534f043259089211606c49978365262e4d8435490871ff2420c83f90930a720dc41a18d2d074e1a2c05193528d530d9482d86a90a72355a89fc32b02354496892913f223e098c89653c9a7824f1e84384c72109416682d84c720b11e263d68788a78b1774830c58920af17342944fad8b92183a3e3cfad20ba416c82c867b0a72019c01d87c726453fd642f88368d533fd482b834320c11a9e44a86198d52186435353c3821e00dc0568784a3cb16148f253c180ee12f29dfcdd502da35f298bd089262e01dc94d53bd8a0202e29ddcebb0ba50c3e227830e8c97192c965c04302114876287848ca293123430c84b49fc33f8c2638fe0a243451c8908263225d450e29c9086a27348749d748c1a5964eba325c0731182192c89c82912105192e03988c10c9644e69de80aa8c9701cc84488c1097a) (q (ReplayFast.packedGroup 6 0x7240e580a7043d3c5626f84dd052d39461fe840905b6080c75f8e3b056e17442e284870a5e55944bb4e0f814e0a5a4b2c3fd08120b6c7188ed11c761bcc0e581c708fe120477e8f0900761a1c03689651d7e0adc32f82572566383c3eb49659da21204784806d0d0e11fc77e803b0c62072c0e3822904aa2594794828f1c42132c045879b1c1f22440b78235267e39424b2c2551da21204784806d0d0e11fc77e803b1c1e10240df81c5080613243288f1510762114247848d113a12d425b85090abe17cc40488530a8e03a41738305121603144b24f158d0e226c9ed8f149c6317440e485c503960814015847f090218c42978e311c763bf4784803b2ace3afc114825505020a0c7108f2909ae018433d95698ca24feaab3c47f1dfa0adc4bc95658a1e3c52aafc47f1dfa197c15b803b09023c244a182891c42132caaf556389023c2423f8efd099209bc43f897512861f7c05387a31c425586030808a9c6317142e8847f0a5e38c4712526384de498c43f4e318b8a174423f852f057225e47188e330a1a38da718c47f1c61557e030942caabb497c44b86a09c4b18c4240847f1c4a0aec4bc8e318a26144477c4e25839207147198e351c56195c114825504fe0a041418e311c2238e401a84d700c219ec3518897113648bc3d1848f011a15ac0c5819302ae3892458ce3d1c7619341fe840905b638bc0e48403039638b418382e92ab60ae4715820324d200ac71984811c6a01b426488b0aab707240e5896512c600aaaacc2b91c55555e0b281e8a557177c21792aaa8331a6c0419418aaab0d5c1135553818a074aaa8c23b07a20a6210fc6b7052e080c015821f0c91553e36b86e10c9151362a780c503a6513428c482d902a20b2aa6d21b0096540a1aec35d2a3d552e153830aaa9311fc2418526aa8f1b7c36a8648aa8b1cc439b8648aa8718dc3168742aa8313e4278868d248154fe228817703e554f62a1953b8f2621c2a9cc45102fa07caa9bc6e50a5d54d642b8606aa67038c0f0553183da54be0a78606aa5b08ec184552b8c5a18d4378870aaa531ca43b192c12a45549e04a810aaa4b10d43b555238abe15daa6bc5e729ad540e2f395028587104418982c2a9370fec1fb823d29355486051810c8e8b18f43a2551f8ce208b2a84c5e72a11547611e8292aa370f4412082929b3b16e42838574861b153c6ce4309861a10041845519828a4d8aa78c42d29e1545ea3b887caa2b0c44161c29f0585544e05d8104aa231b94293550f8abe2082a86c7012a154eae227823b27560c1aa85c4570ef554260a19502aa0f037490d55058bb24dcaa81c43508d1540606e81daa9ff21343e854fd8bb21db2a7dc699049953e63948348a9ef1134235505d884e4172a7ac4290ed952ae2ed842708d211342fc94ab08dd534e03d824a9197534c46554f381460412a78c14303b1200617988010a8d521608e9484a9df112490754ed883a516439487c911a25362a75c71d0ad153a6211945ca9c7538c17954e780fe092aa72c66d044d538e3e987fea9c30ce40ea54df8bae4dcaa6ec23b060d536e3ca81d4a44b037491254d98d9a1d8aa6bc4350ed9535621a81dc8a3313ec28c54d390ca15daa68c1610b35533e12292fea99b1d343a794cb8dc61b6432454c98136043282ec44720b9531e20d87290ebd531610a832706bd530e21880db03b204d40a0809301464b94a4954a78866529aa5ec0d7297953061508457061552fe10a835ea97b033401554bb842a0a4aa5cc32506c552de2e4852ca96b14042968529296719ac253480b9016233aa58c241074152be8f98760a95b037c086451589f61452308c5f90c2152ae0d78610a433106c90c875ea95320543e754a78bb251e2a52c6950499528e3808457060e528603d830aa92b10c4a4a549f8aca046aa4ec25b22b9526e07d8304a9331f244345497918e1d7aa4ac5db288d524e06d81d905b60b540a0866d045552462128470a91f10843638760a91b050c1b1548b842a0d82a44c42528b9521e06d921aa90b1c8c1b1437b84620deaa41c0db03b1520604980fea8ff13ec2a3547d82960d8aa3dc07b005551e6373876ca8ef233c4278602a897042408682d500e20a2ca2554758dd2037c16d5473a4a6151aa38c5fb23cd51be214945ca8af1154a2b546d8d2e12eaa35c42526e151a609381d0a43348641a45467880a0b5aa32c0bb03a9518e0a88468a8c315bc3b1545f90ca15caa2ec44908e115ee2bd85d2a8b7176c9e4433b86760b12a2cc417018a04c40ea545781fa4942a2ac5a50baa1842a29c3d908e55146226923aa89f1a3c1264801900221620cac7b90329513642687c4a897011c05554498ce2089aa23c0db03bd1ee63e087b8a3b3111c1e391d8a88b0144112544384760c12a20c667044d488e2ed9222a87f089c112862d001e093aa1ec5db03bd50ee04084bca7b3197c9ec5439833e4bf2a1bc667286b011c114543384d64f62a18c05b010d1f660c993d70fb2023a8f1c07923c550be3438234a85b4b449ec5405845a03940ac5379a80a102a846c07b21191f862c187e0831301e49bc8188a85700cc968940ea85319f4a13c6530d4550962fc8778a65301f49945423809a04323dbc5710f6d234e03d88d2a84319f4352541f884e11aaa0ec04d0451506e26c8618a7fb19cc9fe53f380a2) (ReplayFast.packedGroup 6 0x4eb472186870a7202b4173936692e707240e5802b12ee385c50a49418806102418289a10392072c024802b1336391438395651282029c4b98e17140d38c629c8e40928325044a88e17856e14e4721499b9336029c70b8944934307240e584c718c6012401589a10e0e39144b189a3056e3f9a631ceb91c923b1c15b853905ce3222502c96507fa102493482d51d360434744821f0ba2171471389752af2281429489f9099a131c77d49f9aaca27e404f809d18c63a424fcd5650392072c4fc802a940b55940e481cb009200ac4d089f993f23a0415b8e3093f325cc4d2c2b71d0126861fe8407098a1334a598ebd1e4615fc2c082b71e5a399c1b3834512cd25d62048403255d25961fe840924d20b5474d8e89043e172c20185c508fe005c4ba8e331c5a38ac4b284c700da1a1c02087ed1c7a1c1c71c93af112e2254917925f11224ae4958887f046a4b84189854f08e2184c4fc497593420ff4204926905aa087c2e885c508fe14a400b8e9b021a3a242019571060e1c1cab28975134a0adc75c49a58a1e131c50280a7129d26862049269043e17442e2847f0a523a6c7448403060a55fc4d08e450e0e55944d28ecf1d8e19ec2668fd0934b1a1c1738e49098e393c1318fd0934326844d2850f0a723922abfce2d1c4614e417389a4a4d33a6c0e581c924d217442e2852904060434023802b2afa3a2471381cb0392080c023802b24d255fc748558189da1ae2abfc50f098e2814053894f1d0a098c75184ed1d3d55f62408e96a0b307240e58941128600aa790c31906363c8415682b708ba42247778047051625fa42ec5cb08061c1c3bd4007898e00ec2aa905910ba001c3d380c6aaf70f5c14955798e0e087a454c05f11524cd2abbcecb1d8e3acc28782b719753bc613b8ef0aaeb1a2c3be52af860e55c270fc67f258d386e95780c686bb01441ae48b19c36135c4584e1b9c3e134c70d555fa58a557aab9c38f053555b677b94091d7155a631e86f0a8130184a0455638116018474b5055815a14fc82a556180ce4d9aa07c26f281d557e03084b6aab707240e2805102ad556635e92d8a6af097475a522d8392071c0c04fdf84420b52798c06100be017476e8ec5245a39c277ec25504fa09d476c93f11d69394e0e481cb26ad087e744821f1d49384602e818d010d25ee05680c6843f0ff420482db043e3c24709897b00923a442e285d1009214bc15d8efc92f717442e28e110092011c2978e5312f53ca6030864d04f6134433d93fa9e1302140864efd8a2633224bdc97b19913b962468ed1906a022a180c1cb038e0c0407f4ebf8a263f7a452c8a51076123275bc7db100a0c6271dc38f264138960e481c70316064c0c68eb71cda0e3c0bf4e218be254c24ced3590115248e347824e9163136477c421f87fa102416d85d10392100c2e281cb043e3afc101820b24d225fcab0802b0a5e12044918e210576389471e8e331c6a38b4458830705d238e414786b71c22132c4ce4e21890217142e8852f081207142018e3b1e623bf47848e21060e3b4417489a1018a242a710c67f0076095414082831c423ca426580612ad1248e75283fd08120b6c2e285d10396072475f92690a5e080c01595610416087c2018e25060e248a75fc21f07fa102416d81c90806072c772956d1ca63afc1838205131600aa75fce530392072caad955912463cc475f82e900723b44102802b0c72558c1278f2904aa557a491d55b0396071c07f81c903963914102802b08fe248aaacd55b0396071c71e82eb01fe388a729ce532ab238eaab6cee5043e0ff420482db0ba2072420185c5039614bc23f802b040a0c1cab88e452ab6394cab68e3a9ca70adc15d8ebe9c8b391417582e71da539162e885cb0b8a173c72282e91ca555c60e581c701fd3b9610f83fd08120b6c2e881c9080617140e581c71dca38bc7738eb52ae20af4297847f005608141838ec52ab60bb407f8e46843f0ff420482db0ba2171410f8ee51c5e558429695719d6a0af44bb85111dbd55867178ee507fa102416d85d1039217140e5820324d225fc015852f1db6095424085130cae00ec76e9571140a1234053883d1c321e94ab055718992132c771828f1c3155be76382e71c9155b67168e231c560b9c15c955a92ff07240e5897e92cb0954716825704c638ac9b48e38843f25941fe840905b617440e485c50396087c15c82bb1c56080c934802b0a5e38cc24086311c6a08a44bd8e37098e2814ab5c0a72acf1adc27953e38396071c07f82df27c54cfe96a808a843f25941fe840905b617442e2821f0a5e25ec4bb497f8452080c318802a92f310fc23149778392072c4bb8979005525ee4bd85110a1a38ca4bdce370a263be24bac1c9039638c44bd802b12fe25e499f897492f725ec4bb8973267f153474d4923838e25fc4bc892301de39242898e229c6307240e58e310056029c4a14e31814e250210fc3fd08120b6c71881c9039611fc934802b267e385c4a080a71282190431d86450392072c10f4e17aaca13ac70ace1504ae09b470b4e159d66098470a5565aaca09bc1318eb2aacb3af412b8ecea67f072c0e4847f005618cc2e885c52ac9394631086a092cb0ff420482db1c6217440e485c5039638ec76889650056080c3198ebf056e095c4a08e511dfa4cfcab2c52d09494cfe320863b0c8a)))) (q (q (ReplayFast.packedGroup 6 0x4eba0dfc65108ee03c40df80610cf6022c963879b0f464ae444d84b7129a1d543ab8e0d03f61e0a4bdc5050a4a3b7c9588eda8f5707140e587aa929b17cc33d865127b6123427d93f4908f039c16890888f5b149477c47a7838a072c72487a71c851eae016803500663b6c75a87a78a4a0b4407347858ca21232312cecf1da64df476345959d960b9c72640f19d4a095442e8625129a1e144b1821f0106095442e86250f0a258c10f8e3f129a01ec03f840908061e9c13d8f071cf6393c3d580f11c320c2c7958f2f05d616523d5cf070a723c4a3d3c85d0c4a253412a878512c6087c03d807f1dba391c42385391dbd1e163c28ee304ea3ad23c2c27b04da3af2312c8c31c2503c635e885d04aa101c2e7894d0d2a38fca0b884704f609b47838e4f1cf63af423c80610cda258c10f8e39003e003c01780ad25b208ac114835506ae0ab47338721031a043c9c782df01e21eac3d687a70f0a210c3cf897b0c4a38d404485051df61314930484790ba38fc12a8a051ce23b747718f3104ea19ec75a84b50cda258c423821f1c5e1e94007802f01123bf40c68e5c9c7f38fc13e827b1db138fe7788ee292c701344b14e198812100c9c794a1269d385670a8ec51d6a096c70c49a381fe04124b1c66d05a208a2461ce3f1d0a01d44d182551d12087c4b188c29c7f268c746825f1d11268e4d181b11d3d3456080821e9347095420484030b8a173c4d18e4500e201d403b8073060a39bc7388e3f1cee098c12b82e71cf639b4383943727e611d473e8ea91caa39fc2c7853f1cea15c468a4e45934607240e381811cd5258e16889629347268c68bc00f0086087a4d1ce4502c209541fe8403080e345c03880751d6e19844d18e5309da4cc41d5847107c5394e766825701e5268e383866100ee01d403889a3012e4cc268bce4504aa02ac10f81011a2e3adc2768ecd01e6095c7704d179ca609542048403049e0c2c0798e8904de1c1c75149a3880610241828edf1c8e3b747628ee71dd2268c17685958b2a345a75bd5651dc64d5c7624e4584aa19b472282289d5313ac37488a69c8b0b4410f809708120ff4a2547dd8cba0d143ee4e3d851a4f8271ac4cb096938ce0e481cb040a020c0154e2d8cbe0104715d2d12565389e13e8191011d388e12d808a9c2f16a425d4c6584b6136433e940698c7394c92b4c4380fa55c2620c00f01fd30fe7fa848c986f01ec07f4bbd88421d8250ad1e108c5281677184d11db927e620185cb0ef526966328c3f01de2ef24d1c53b0a723c2a4d0c08325ad267e415845e933713349a0497381de39024a6c94d1d8a09ec767494d84c209a4771491f9d6e503a455d3591155232626793ea8fc70ba43f193349077232409945098a122082272c0410cbe267c9ec421f843e13944b9883b0e0e3c4a41dc10d107608144d189731df2139434a8e89043e07242e285cf0396266c4d0866d008e08ac01584811e0a132448f82791dde4d3ca0b847506aa3c7c73c8f1b1cc6163c2ca85711bf9247e0e481c7123e253405288d90302255c0b28e78934325cc71b8e89107613944cd8695049e0b7c086908904de503c3ed88051e41266e086883b040a268c4b98ef90ca238dc74481c90396095414282811dde4224a19925f112e027401584811e0a25d6264939092e7043441d820513463a240e481cb1c4e25d412a82890502266c24089729337266c77d8ebd1e0e143c01d82b70cbe4acc263899fa44212324cdc5d10b9617142e78977133622747e8883d0cf61e3ca0793ba93373bdc75c867b12ff47e4a074977899a134c77b497590761394469810889cb13943874963808e25fa272c10d10763a2414484e5055a50dc4b144e58812100c41d868f021a0a24127830b040a268c2728e9b1c4e3a5c7548e91000f14dc2878006928304aca9448c39d0209ac74644e589ca230a41dc83b128225d24b1c9a51c4d250641d8941021a258c74b896589be4ca24b1ce89021a3a6c93483fd08120b544a095790ba21714294957d1c4e3a4475184d313f124262e885cb0b8a173c71a82b7277520ee4a083fd081249a416a8e9b021a3a2410f897712123914383956512c600e415b8965281e1f6c3ef87a91076266c44e956e933719ac0249059014e1294282897b1c96012472993a292cb393c1738ece92c73acc1738e4292133a244bb840308120c144a083fd24d20b5408681c512ca18ec4b18909056e031475d899f27464ad24b2ce9b1d1225dc2018409060a25041fe926905aa04340e481cb1346266cabe84c500562594ab289a1056e3ae42698ebc9343027461b49658ba2172c2e285cf12ca49644d049a38392072c23f80490055266e744897708061024182894107fa49a416a810d0ba207242e585c50b9e072c294957d0056266cab289a309ca26864d08ec8934755942e885cb0b8a173c92c95771343095c9dd499b813e027461f497788061024182894124d23a6c0868e891c6a38b47118e2b04ae0b9c24081c903962594729802b24ae029c4a249658ba217140248529013e02746218c3f0a9a31024a0d2691d36043474484090392100c0e58965140a0c144a08e2d1c4638ac12b853905ce310c4d18973813a00aa4a0c4030812281418285d112ca0ff493482d51d360434744821f0b8a26844a0852918c6143c4b98977056e027c65d49779d66) (ReplayFast.packedGroup 6 0xfc3db4e4d80e650e2725c41f29b1392621894469c8f1784a314e458bb218422abc0530aad0d4602683508f9702043e54e4384c64ed2720c44b24a11aee29f867f05d61aea71fc42703b9148633685208f1f19bc3c74e33890238ca71dc05524fd38e621494fc9c6f179ca924e35851e50da453c4eb114d38c602a93029c5f17f4952894723ce1a443a84e25a716554a70fc463240a554a70cc46903be02bc09e4e1388421f0446381d1290a4ec2706c1291a2f10840e84d1584764bfa632c5f92631318e06d94f098870374a8c4a0982c6473a503c5ed0c0d281694681ea934b10041fb82d692f710b40ee483b815a00dc41d49778bea05940f54953a41211b24a8c0e903d925362279442928f17f422c8778928b13ec2de490982ee11441d048b1880a0fe410a82d691330c1c18580af28f52236215946706c1217620083f70dd20b6a423c5e503bd1bbe3779288907b115c3808776906f085414d481388b207ca1b6c43b06260a7c22f83f506da0bba290c04d05a208b228ec51d0a42174a1c0c6692ab10dfe1c083ed06fd094e12981f68fb317cc2af953d0b31057602581d726a205723d6c05f10251eae33682cf04511e9e917925f21211e3e0298fea875313ac1d447858082197c247475580e604440cf81848c4b05940b38c028b2b0d141094235a72608d211bc371046d101e03c80fe88070f64149408381063a7a0fec65f00821d52041c785010601dc2718d1718c5020e0418e130c4a16547528d1703fa087c29184031d2e3a6c20385391a2a3902203c1c90396281c504802a880725dc78284c91df107f668b86250b2a03c4752840907fa100c20381c700ea01c418287a703fa3b247828e4b276a0b9c3f3878f100a25dc18c866b265e4afc29182ad12121604114822d05160d8a0fec0711c8203c42ca86250f4e100c03a840900e20c140398059038e1e3c23c80f11d4a13242668ef91d9639e433592bf0a4607f49da85811c6e1f949e18e628f4f100c03a840900e20c140e38edd1dbe391c266878f812a2692312c6251d451d563db8345264516560418e130f1e131431280f109d21d542ca8f071dba3b2477b81010f8e392a3aac097043d165607884090392100c0e58043014e040404b83050eaa1654718895112a600aa2cac5951dbd1e3e07881c9039608143c28075043e010c01580a71a2a254c74d8e311d2d1e160418e128eaf010432f92b28eab07240e58945128e00aa353c28312c5172e2e58193265a1f7a33cc5371c3d020e041862590ba3a922e7c65f0fb1172e32f93d686030a1c9f04083810a3a947848083098a148c4588ea28107020c75141fb8a724b1a0dfd22f27f2039a041cf091d4a07140e581fb010600b401a80330f5a211a041c1fb037e3c2418080830b9e1204719804f1df1020e07880590106172a180c1fb037e03c4180862500b2172e03e8edf0b963b2a312c30103f6173e765805f1dbe03c433e93e30b97393499f888c860303c40df84811c663c24025804d0ca2189404181fb010a172c180810a8b974df478b41fb9e1203c40fd85cb001e013c025804d0b9e3a2434983010d4e1944312937d275e3b0473486790fb23cd4779839125de0b7c3aa8837107a20143d2878f0636023c109845b0316496a3aad37d0f6e4e247994625801e225c44d922f24be1e8c247808b011e01740c58625245a3952312c6251c491a9e0e38eb91cbe194c77f86770d46225c44d925f0f464ab40478e111dd6062c71d8e748d27021408546258256084a2e7c5cb001e07ec07885cf0116023c02f805d031648b473745cf9e12172c026804b009e00540fd81bf01e21e8c44d85cf0c4a017c63246258f46226c3ce922f090203c47528ec70c4a396c35e86930f6e4ebc76a86790cd23b5c38b86488b9f3ae475986512841172e0fd81bf09023c240788ea50392072c71985cb0a0a14942e786a701161e743cd922f112225ec9588eb91d8e080c446802b00fa1e9a353c1c90396016402f802b04063aca2e7cf0903f6172c0df84811c6603c42e78ea50a4a1414078879d0f4648bc44d92b128523b1a2e5c1bf090238cc0fd8f0901e207140e580e7055a172c43f87df0f46173e045805f1d09172e75281cb038a039c16884811c6603c475a8eb300be19f4045879b0f46224444d888d10264ebc2e541fb837e1204784808501e23a940e281cb005a00d401980310f5638cc0fd852501ce0ab41688eb30d4e22642e5c7a705be310a0fdceb91cbe19b44b182d1045a0d5414c41bf9e12021475281bf005a00d4019803103f6149474841fb838a072c07382d11d72396433585230952160427b41bf837e07ec0788ea51e0a0184045879d245e172c28287850f59172e078806101161e7492f8ea5038a072c07382ad05a221fc84441bf83f603c40df879d2ac506fe05d80f11d4a17440e285cb0b8a173c0e5922f24be1d5474892b10a0a039c15682d110fe06fc9dd4755810a03c475285d1038a172c2e285cf039619ac29285230952039c27b857f055a0b4443f93bb1d86018433d864f01164d649ed41fb809a012c02780bb01e2071c0fd879d0116023c030805f00ba062c77b8e611d763b2473b86510fb238ec77641fb81e255b492f922f01e23a94328848f0ad606fc7308ebb0f6e084c7868333025619a404787430f461c5c44d8f0f0cf2)) (q (ReplayFast.packedGroup 6 0x7a2069c2a701a64ef2a9bc6670cc60d92a99ce3b0a5530b60b38163185954a631e86350ea1490e2499242aa4f1ddca92c6990ea1546e1038205060d53f612294cf00f20c22a0ec42d1d960544a0e54e3a9520de2984c35f290a08a2162d3090589536611f830882fb05f40bd802aa9a3534403f8304a9a30c2c18294c38d2a4d52a5bc42326e144ce8998e36a6eb179c0e294d726ea1af4952528d8bca10b49465367885a05349b34e739ce6201a797c32508a23cbaa58c41108c9528611783a0a93b1f3ca46c7bb0331522e391811d2a455076a42941d06bd52161af867106c54f0e22893c29d770c9475d547b823a540a77ecefd081551a62f186e50edd519e11783a2a6af051c9ab546380f205faa27c42329ed51362f9923510d616e62a385b90b35512e8f98464a4b7143472a42bfa4b60afa8aec27322b950b63e4942ca80b50141d24fe3a85e3f8c1d253a38df24e8a9fad3f51eaa426c13490cca88f17f48fe53eb8d1255d2899c3592a05447690284629f17157c502c5f514091ee63dc819c9ecf3d9c899949d1f153d9e7b3826904ea4472573cae727d63172a21c413287304a40e8543782f2533a1a7c405069e0b5aa15c2c906c14dd64a392a50bfa1a449ba46d18da2371a7c7cf8f22c2096c89b4f7388560d34a154f679ece09747b95433802e00a40ab446f889611ba9f5d3eb1b2d1bae21587370dd61da27bbc25f1eed25462fa89509f4b3e047c782631f4950be19283a09e13108478453e381764f8aa16c8d10ec550ae164840aa85307dc03c81f8a82f10ac0a680e103b13f4e84c8fd305da42f2a04c6ad0c91501e20282d4a80b1a6403d824e9f9f05947e753f9a7f209c4132907ea7f33d4412c8f4ea7eb4fd413382651ebd4fd6852827d1ea10656210819503a14fb640887bea7d70ee458f53e38f2a39629d2d3a527c301cc0c253dba94a53ec3bb53d780ea4d521c1d4a907054bbe14d829500ea4bba82fc07520bd4f0e0be94b0a777058c1be4ecb8bc23b2a9dac5110ec14eb621d83b708c53c260e893b1023a3c22573cae707820edc62a4ae795ce0ed455248b7916e1cb2449c5fd08b2224a9d2c32702220d7a8f6c5fd254a251c0fb81f90de61d240b080e923d91b4e20a875e8da32c7c1e08c7e8c371b4c30d86d0a7471b5c9f453a182960d929c8c0bb271f085416c53898dd20b629bec74929a14dd68fe815ea6cf086c1af535784360d92382c4570e0a0c1c34c8ecca6a34554a27917ea6831be405a533f828e0d7a944c6e525114ce637987491d994cb60d481f6a64712ac859531982960c9c958531790561192981c2091e2d3c1615084570e0220f47828699242d4bfe38092a4848f091c90b52f5a42a396296cc5bf296d4b5e152840aa5a305d49d24f0b81ca3c2a95ac4ab21c9192e22c80e90c954ac60b8949e911b0854363872311194abe0b685f508be47840f5437b90221fdc11883b506f547d60e4832723e949fe210927f03a14ab6110814706c94a360a695329fdb3fb4a699154a4ff48549d852698586496e3f987c4a45b31fc1da8d9686f70dec1f982eea44301fc127521d8bfa479a8ffc5e90ba547e639e8362a3df04ec0a6802aa2cf1adc38750918e7a0d9274dc6b71d3541662fb929e9fd7365c1db8b1e9fcf48142324fd1892614aa79ac3651c761632799c42d25e93cc60b6904497c710f421f8be29127224c03d864a9e5f0d8c1b0955b08153cb61189154963302ec72c4683880a0fec204868295232c640b68a909e5710141fd836081530874054829a9e4704dc0154f2183ee47fc0c24c0195ce364c0b28c009e3f0ca43904f1b86c20d8c02882289e2f0c9c0154f138bba124c75985869e1f4a7422294e29e1b1efc8ef81ec9e1717940f04f098e460d9a764c74f1d913c1e76b800f0092490427b4f05860e3bc41854eff885a07141928ef89dfb13fc28082aa9df713cc9ba84f69df3115c3a7874d0d074834341840a9def10fc21d8c009de701349b44cfb887a33ea778c07b26a93bbe1f18eed842a0a5a67dc43b19f53bae194840a83cf05b40f34ee98c5e18b43a84ee78816483415286489dc7088c16c4ee1942a4a7a76fd1e108bd3b7602784a89db700840c24ed98e3a192276bc4f9274213ba76ac07504953b4e2498526816b02d41554ecf8926169c2c64ecd8bfa11643be4ecb82a20782764c74d0c9138662f08e189d8f171c3be4ec59062118a761c7010d6e1c2a760c5f503d93af60b181e68e071c0c9f44ebb88a2102a75cc2a50d893ade3ea89449c8f10b47234eb582da17d40f54eb38b9a149a754c21d05353a96153894c904f0f0423347f5904e1fd2751c23122cd3a7e21684689d3702a441b46fb8df61bfc3244e9784da50b2748c04b28093a3663194c292a711244a948a984c222a2742c41d289939fe137942a9cfb133499c4e7b84c64c5a73cc67b27b539de2698fd08f8f134c3e3478989921e2245fc05f117d39d600891ee9ce317b48fd45958cba16524a0c41b128139be04c951a9cdb03eca9345198a9e1462735c5f52aad38460188e109cd3178ca9b4e67885a5232731c41928d13986215948a9cbf09d4a044e5d807248721c3c117070d05be032816e8f3308043cc478b84021e2a191c2010645396e20e95529cb310840e94e5580824fb2729c06d285d393e33895548f6f) (q (ReplayFast.packedGroup 6 0x4ac22cac2a90e05159e01e8594865f0cbc2b343fd8812020c36383fd05b5546e019908886db1ffc1b64899aa362262a49c43129250b7603c82dc9c4b1074712565589322a74015511d882644727b5cf6b2ca95a0e1b091e506bd5a0620f875eacd310740e94b4d90fa2d329d3c41d2cd14ab600c800f01cd458e10293a6a23b44740e951599f0e096c8ac4f918cca4ab27bbcf7722c609847c84f7784ee3dda8abcf8522ae09948bb567f8f823832b3ec57f06c5485690a887cacf710fc4bb56798f82396405d842b05b6101470951dd9c26396420291dcacef582c1d25675ac66182276ec5251db959ce2e685c30b1559c620e81d0acdf0ffc1fb8360822b04540ab4f7984ae09b47bc42d784060b5ab36c5e70edd59ae2d384f6acd3108465c50b9a47a0a62765c42d1d952a762b28a9ca1333d4c85c8269213115f6194857caccf09b48444ebb838e3aea70fc41d1c3d59968f7846890070ba440152ad809e129a1a7c42b04424ab41a7835eacc7104c0e942d7840e0b5a7c4d17d1f1209c48985661a7fa14aab2fc6c701055976356924a90071a04401565b8cca129ab2cd1e129610d3e215834eacaf107418b8e24acab44c48ad825b1f11594e2f18526aad318bcab44f7b885a4c0c1b18361040647ba7b5d6531ef6095c7b5565384da0984891565182c254ba129c69925da094ab1ec2032c791e5e2f8879703d1593e603964d979a396c5964bd397a630c43668c1cac9703640155649864a591e22983a0953b0c9c54e54358cda50d2973c183023515f639992e68af715f42bd422986ca0d8c21582289dcf10ac77356459b5632dc72d8b8eac87029c08556419af23ad46e2563f9aee3ad46e14f2380963c8ab1ec205052558ee3e08e5aac73111467f4f9ba372470c2688f9a9ecf0c447b356378cd6128276ec66b1db958d61938366ac2b3044b0a8bc297b358345ec43a388a61d341d14b5b8826104420a8b5aac67053c0f5552f8be254bc0f556319d921df27e4c3251f9158be7749232ac5b01a411b562b82ca412ab14c40507f60d9ab13c327026e046ab12c6672661588e03c807b285d588621681c51e2f483478b840aa1530bac17390a8ac3f18dc316873ca8971054a2586d2ac3b0f04641557b842a55ea423c0dd108d2f665dd8bd906222f327decfbd057a44c2b0dc5f1087e5866304814f03d9585e21681c50c7a02d47755615876a300ab09ca1503d958462228e20ac1f10f493794b117ad5836b068bb706262ed2b06c315062e2f1aa98c5f1087e54c2b05c3630e2e47e6a4291f8ac1317b42cb4edb80323b6ab03c6430c721d42b02c5e11c91580eac39601a6923ad2affce5b240a52c2afec6430c621d0aafdc0a3021557e671d94e5262a14aaafbc5df0e6a1daaaddc4210f82231c72c8761017656ea600c3212b992a465488c00a777110c9dd55f5894a16322e5c0350b9530b6336822c822f045c2054a91985a2a429bcc02106564de2abad57518aa31341d78c5cabe711640e28435241a4dd2af8c0e12bdf05040ec55ed87260f7a08bc399022d20b621d882cabd706940fb4ed9a3fa3b642e952f1a5e21de2af3c1291ab5045e08b95e6abd30f5c10d80a10525579e38f8330abcb0c84a54c4432951578e1068c5c81c717940a080e2a68305cc9a051f3a3e61182af0c3cf08e53c2e2188f0aabbf0eec6e355dd84d245825d4c1271751576e0949012abb3425caebd44929ca1da2aeac20d210155c619095708693103c1a440e381c6076aae9c4150ec157461708378ab9f04aca9153bb8f9e20549dd55cd853e105c40353bb86420ecc9dd55cb88361d8aae4c3b30691571e008802102b5519e3e687d1100e1ff418f946705dd3f862138fe08ddf10cc37755c5875e3b7aae1c43308155706ac587cc8433086416c482d875e20b2a04c6b3281156fe09381551ff955c620c95712b0d52861f9831f29420bbaadec3b306f956ee36382d8a9f31c6c39f42f99cc6110419082f8868f106409383471cc5487e20c9587243e53e2ad2cdc72b4a365a1d1c32d074556e611d844f242d159e2b38720ab6f1b1c3918762ab6b497c95955b38f82561a5d4c12b175156c6ac39215298d56be1de911d1cc556b610b80a1053556aeac58ec4aae304c4ab855a986560e92ad3c44b292156961d78d64ab4705940cc42b5856a207aad0c6b70e210bce32582f2ab3f112c91b559da3c23ad24a6c94d080a3452a46d48d0f85562e210958aa6830cac68a42fb85f64d02a02c3cd08e52426a9f8177280a2422ac8c66d2b21566e1228304ab330b5cacbc04d2b2b199c115559381764a8aac8c047045506560938194ab1f199c16c558da4861734951558b8f82231c0e88343276120b64168832a9f304c4a7c55898d1e3bc2416c82d08bd561e20c813103a1561641595838876118a909c4210f82231c9094eb588863ad2abfc62d0e7d484e72c92130ec155f6a7d94a50ef955e63e081d0a537015494d43478f8620341a354a982da17d41be94a903d555de40687ceaaeb55d469783bb1ae955d61d883b51a7555c690f8348a85b1084a168e58aadf0b6c16b93d1809a4f42ab6c48508fe161aab2c04d00960d7aab1d3491cb5556e35b829aaaaf0d8c0288360a67f086c99f452f8bba14bc2e6858eaaab4c24023835eaaa7131472a4feb9fd6371aa9ed1df02c2) (ReplayFast.packedGroup 6 0xfeca7b49538e0208ec4a949dd889a581c3bb49318bde17c449848ed8c0a215c7314347829e18120cec8ed2daa5bec1a389ff2bc224741998029002e5bec0aa95110bfe18c4321873f13ba16bc8db83330c62190c39f8029002e055400f847f25ea08ac47d8e63024e1f0c3dd9541206a405404283410339277623f84850bba163a4e0c4530bfa07dc4a3839308e526e62229692868f5b5447696fb123a28f42a8834711f623c64b88a0e868f5bec1998029002e062c0aa8e630f861eec093818b0666283c4ee92f507660c841f0895d033a406c136834691db23b44ee89ff23b2272a476c9b911da23c24dcd6d508fe264e374939c91e35b54b7d891c91db0dac47689ff089a264c2a889c1241e23c24c9c44d11f625c490789b892e3007c3218025014a042c7179607107a03fa476d4732daa25c44b5968f132610844765473adaa51cc4ff570582ce5ab2a39c41d139623b6511893d090611fc2f8929f0f9a1f04a1c81d3017614a42ee8a4a91c317c447688e111e24a7427d80ef0a9e51cab81c4330dce1da2a3cc43328f15c0621e845eadff083418b912caa23178ca885499ab0e52642bb5219a43223441f68ec4adfb0a7c787c0ef1e1d5bee241847f0bca037429456f981ba3b2aa7ac6310c861cfc3a185df0dce53d2b7bc70106155bd607f95fa9d6f17dc0e1855f1d6e59eab79c43503c14d7e014801f26bd54062f29500a33f0ddc8cf5135885e0d8a894c4cb1ebd3dbe89a912904c23dbab78c8b11cc15bbe20a93acaddb153ca8b56eb842a0d929fcc8570c153f9e9fc8fe6add3221c46394c6adcf1dfc532569d82525a72b72c7c912895446241847f2a215b8e147822aadbf17649cb45718ae229929c6c1c52dbd45c6137825722e146de8c28a0ea36311748595189a18a117485842358cb208d28c2d6e3090211fc8c4938d23620a448c296e5236e11744ff91892dc611fc9c691b1052211cab72d19b098e46829c6c48121cd4626240938d21cd46168c484c723094e3626286390c621ae423f91b0a3870adc7e251b1a36246b426491c2a363133426391b0949f4e342ba4a2f949e122451756e3890211fc86c90e709963d72b3ac5f1088659d22b8c57112395b8622a81f8aa93175caa456df8bb64e5ab6ec4c721fd5b6626490f48ae343fcb6c8570adb7120423f96db21aa133486d56db898e134c87456d9890211fc87184c721e15b5e0949006a97f0c9421594bea42b485472d56d383fe080440350fb8e7a43ea2b8c57121fd0f1e19283c71c2555b60748e6aaad71774ab652f5890211fcab54571941e15c4b6f96db25ea29742d18a4aa5eb5b7cb6d842114ba29542d4855f11f650e40948a458f8621942ba4a2388b2287621184708ae3283cb698571143a288cb6b8887118e2ef423f87c12db2396250ed6df0b465b7450e4a23948a288c2ee92f48ae35b4c2b888872dc22974b6bd6d70c0d5b86b6e8a28adbf1854b6d8a5cadbb175c97a56db88fe5b5c30388870f82231c9da8e59177a5b6605d86c70a5628a2b6bc5ef0bda28d29dac4210f82231c9da8e58adab28a42a78a3cada7143c2868f768ae31f044638d170ae24ec2b68c723023a49fa9cbc5f923f94bd6241847f2a9214a4363915781763dde97a8bbc91433ddc8ab44918ae212421c5c38b272d189e32782bb0d42225c45088b50d9e189c3964b418256049c5a04c4b98962cf40948a98915f01d445756cf80b6136404556cd80ba5b32715c061006638aab66c033032209c404656cb80be450441a803aad93109ca2e56c79dba1e3c0f0547d8e7251f2272c50f09c900ee32b803aad8b440487984cd21cd5b0e874826f2165506632c9418ad83498406f8e3a917f1a1c26788be891f01042475419857209ac9594e3380aa38cca0c52078842481c5de516b84d219f48b556bf836202aa3d6c2e90f595ade0338539276d00ee01d96b6a45748ac30253f180a24fc2b3ec5812cf912ce41f84b2ad7b13ec2f993d2a6b3194426b934ca2d71a8c9ac916aad7704440d18184ad7300bc04556b78a261232a01c4d7280530fe2868657187e156a11ac2b925650196032826305ce08d27dcc2b91f715ad621381d8ad671a2434a8296ad63131c2868657096a000424656af8d1a1ae282bc5dd20ae163a11ac67d04695ab6094948d28715aae374870cad5310fc2f89298ac63113cb1856a7905e5a964278606ad4717ec22581f6a7a3058c94f83b32939471e01a8657091d47061ab93d0a36f47048db84c7238d4d7606e852aa5bf09648b05141805e4502711c0331c4545ae02f914184c2022a893c68725bd2296289803b114a4d72841d089234640961a290249fcf420c84d825b1ea93e4e7f391d087434ccc1d045878b9a170c2c34f6da24e3db47c982591ef9449e8a0827104ca449a8a0d14104b645aab50c5dd0b0d5a7e03a824ead3b073cb4dc8570c095a662f69523271a1812b4bc163088654bab4acd17269207aab49ce63269225daa3ec325079651f2b48c6e50ecd5a3e2149288ad1b115c3bb568b895648d42a153e98d1a12ea36dc6db27d15a2607794729197531c39488caad0f10640e8568580f6248a9d3c225044e003c3169354a6eb10d49ba499b80ce266a3e3c2630f8d39d60e28e74a6af104c9d341e78886079a9a0c3d126814ac61eb935688df109c23747038272))))) (q (q (q (ReplayFast.packedGroup 6 0x16040d190529f7f321464d80ef17913de62af88ca8f4f00cc02e808c833f04440cf80450f4d3db64188f69875e560a7a8c0172c7a5022797c07505124dda76fce5d106a5ae2711c05f1c453adeae6882a9cd30a14b5f4e2b8cf6509a6e6c4cf1c55367632b80410572498a625c26d0cf1242e1de890a839f04a40e741cb802e113c150832505fe47d40e583fd2aca00acb11959a97a310141fd835e923f09bc15b891e9683005c067964a94cb005c06a929294bb41147aa818d1ffd29565538c4f077a317a525cb411895000eab08003258d28f6009931e946b28d451e8fc10a1a3efa51ec5110a2646b251ad1c51f8a143c8d94a2fa13228bc7af8261214928be13d82631ea128a6ac38bd094230eec18b846686470c8c40f4a0f81fa54fa4ffc5a90c29277641896ee9397373444349bd81fa115492249b1881e0ef42314961882a4c4a4aec5f90ee9255e2d889558baa4dca0a7d2ab0b5d005e00b814e8b9709c42e54017802e17e43bd877508a6581a4a5c4530ef5241e0748906926317f49474907a1523f4a470c0db05a923660b19674914b1074a1c48a1870e102a12cd12504b209ac137825722d109664d8825922b9190e2268776829f053c52e463f8cae2292318d0891ef2456200bc14f14ba4e3400b44818abe04ac4654017829e297400b95490bae1b1c4984017802e51ac31f447f891200a6255854d2351009643791fa802f005c4ff401f8ea63ada00bc017120e28a451e854d141d005e31f8907029e297430a85a90b464bd44ae8701003e00a400b802522c650cc46c847f01fe042c276871105a24ada23fc701003e00a400b802525ea458c0a78a5d0c2a168c2d484c5294e17e431884810c8611fc22c89470d5207dcb03810126be0e6427988a10e0e238411588811eda25040208c3e9283447c89682611ed1238621591f891b3053c52e94a70bf21c0430a86310052007c00b8643004a042410f80ff272e043422c894711c217540fb825328664d7c9f0873d0b624bd427687110d8e23644ae912505920b3c797822a91b318c4321873d04160d944de895512c223644ab8941129526f610592b69363455412e917e8c7f053c52e85f90e02185431f8631003e005c01280e70212087c07f96df272e043447086f10baa1c4427685b0920f053c52e87010902005c23f8025137a039c15694a721ae43949b990b50baa26c44e590f70e0e0b4487a89072112194433d869f0082225c13795b4939743fc31886430eb643ea4d8c9b1145e0c5450892f512c126f60a78a5d0e0243fc2fc801f004a042407f88e1216a11644a3845d03ee4d7c86449ad8abe04a46ce8820932b07041fa498b9dbe59ea4b9d13722a6098c8954971a7f2398a4b5c22d0535253e07e96e0927b02ec084493181064e5a2c1ce370b06540a48ec41d0576074a487c44d246d242eb3d91e112f1241eb6d848108fe435cb6c90e491f7104cb5448dd864a4c223dcc16d1f15191ea1c81290f7112161a3967a89071dfc369414f8c8e00a400f8483029e4dd421a8e370bce12140c0893d086a38dc2f384851c6e17fca81927b209629540b288fa890b47c40ee95fc829f120cb7d814e833b1c04a96414f94520674b738483038a241c0a785e123fa17ac51e854f11b9053e24181c5029e47f42f5819d147a13ecb738a65149624f452a87530386157c82d414f947a16fc498950d033a5b9c2a78609029e1212483c19d2dce4a943798a3d0bde153c27d8609110a48d4325854692070a84478c4572ded2376532893d2c36182407480ef110e26b4463870110fa53044c54639a52a118a2b8c54f0c11120e24188dd123a15c4240847f11e243c487196dd141d120e46e891d033a104cb73848308fe23c431c950d11c224f42f8890a8c730674507918508265b9c2ff86390c62120400b85eb0bfa16ac52a8a3d127a4aac48784ab0aa210fc380883d0c0a581c44291df03da03a4a9686b912ba08ac45d96c3236244ea478c19d120623c42f585fd127a10fc48381ed01d2250e052810a920f104c241847f120d243e241847f12171214483c7cd23be1f0444281d3017639a4b6a8604920716fc2f1950d2daa28f42f788e1068e1212470c94723ce581a46ec19d11ba247420988fb120623c451e85e30bbe17bcb6a88e11495240e47d85ff0052007c2fe818114aa24f40b2843f20965a4c2d792ab139523c600f80252a1a47f44d68a3d038e03fc4b9893c91bb23740ce48e18c0a215ca1c48ddadce15c2242ca3d127a4a744d6419d93fe237424285ff0b5e067487948dd803e190c01295e113ba11cc717870101fe042c0d8918511e112164ff844d0c7e18e4318801f0c8600948db84852bc2514c4b889dd08e6524490792370d721c0439f871101fe1bc408581b12ad512164ff844d247646dc498819d0bfe18c401480170c8611fc24288e1121605542c7858929ea1cfc116968f2112181444387c10b664bd448388dd1286240c72d894e920f26f44b58e5b121d237610689071cc62372485d4b713fd23864ff844d247646dc0ce85bf0bba4a3ca8687790de623848ec960691c324c43028885110e477c3e0893d11c2242c222929d12ee28d2485c90b1cc626528dbc44d247618fc3188017004a071c51194470bfa569c4e08473246e177407386f1021a1c44af5829107c1406e1a3929ca02b) (ReplayFast.packedGroup 6 0x23dc1db89d8a01b18cc00a80270c8a080c0ab9090947306045308919003a008c7da900d01fe24e44d48a39253a1f343e0893d1cb1403631d864528e229463a8894685e710ac806418191ee2464530818114a21164475863b002a009c32282f3128e26243a8842b02aa271c093933b07263ffa528c8eb077a271c215898905e73ed495289a90de610f414f831314a21efc3fb82f294a3396ca668a248303007401381811f6a23dc52883ad076e55c44ec4a5191ee104c103820314a224e44d4843f2cf626e43e691df138e1f044148e5908be02ec18992011311460e2af9302a2970f24a8f50ab8de63c3a806c20904060d84b68835ea01317ec0fb42b3838220a4415881f0f820accb344fb58bf254327d7d5651f6a2804ada8fae943317c494f4a09941227624a4c31308bd23ae0e3894891b7104c712845f10561f04a2192891431235646d88d508ae4a244754f3b8bc65a42740c5f108c6447441480bb23be07b4074810691d723ac46f83131c4939ee21e8e24936708141038455201113be278829109dd252622c920c920b557c52c48e58bce5bca471c8e31366274c1de88e492030814101913725be460a201c44d0805235e1068311226d100e00a8207003a082401184030852566c205821f2d1e039a401c60710ae59a2201c6330c8a200c201847313122414211842712921cfc4808e7b05223cec46b4e7b8d8e1c42480c9010d8e39ec388863b0c660a4435c935309da16324a4c40308e6200c1ec86330d8e18ec05286b90e2124164c48803040e082420582031d020ae47444901802a009c0d581548807200c2388473084e108c20189052155235e013801502aa080c480894911ae049c80650ab8c66081432282030e7e3dbc4ac4905840a080c4c490ab12b23e3c15c8f7104c244aa201c633002a009c322820308064b8c39f89051312448e86182b9212d241610190ab201e241485f82b9212542ae3ad8a60a01b3ff415c8ff89eff0ae44c44e7b94c239ec4e34f6f9ede3dfc8af825b1f19402607e83049007020c401920c9f8f448c131914a92e7081410189729007108c7e388029f073e0c12d91549f8f271c1018205256e081c4c4820d211e42043838311060e26a279dc205040642ac85f8257212539ee3948a469007200c4ac842708e62464213842308b60054013829107b24b8c4e38989040a080c47b81271ffa3fec7fc9009056e3ea473d81011f8d200e21384230c66081400a80270c8a080c4ac8293052e100c971873f1232116c47b89c7040a080c79d81271ffa3fec805805f0e0e200c8064403840a080c2015585840e082421282d72cbe102a7bfc26d04ae3dfa814c33f20514e36051963ca43f56ecac2502f887610f44cb502b8642487a814c34124fd3d162fa816527193d0e7a18f45205e13548144f458996133c8154f439e863d042638f44ab7b1064ad748e391c60ecc1d788e891c7238c1db89b4ab6b0ae47d8559b838a10d49065571840a0824b234a0bad8a282a4b3c453241924164b388db024e2412ab5c701060d5596500908f056e42ea500c2bd057642024e6c8fd139a0ef4500556193f6557e3bf8a60aab30c84ade46d5875e5792362c6d52ab21dec2df85c90eda0fec362555987ee10043b685c30d89553e764927caa930ebcab855478e021df2aa2c68d26fd547e11d9272aa23523468b4a15942a07aaa39c325299d006600c800f28e553d63a98808a99b17ec8f754cb887a0c4caff54bda6be1efa36dc2a90db552be0b2952ea93b115407e81f2a7f31dfc36693f8a933478494e54738bf6458c07c81f4a88f198c9194835906a1de2a19c0f5002d502621385db287a11a4b5192c71c814fe620a94af08c94f863798642a72f17e42268778a72705848ef91cea4a317ec928801703ed4e3621f9377a93a07aa9bac42f0ed54d7e8ef929ca63f5a2494e46118bb61842981c13129313e2e0b28f8aa5f3135476f42cf85920b3c20552f58066133caaf52e58d161c7c32452a784c24cd234fc67b0ca2132434f457989d219ac95385790a394b4601a84d500be3b92963c0af0096005a94ac1f925270fdc0ef452f86ca38ec29748358d221db435e815e8e5f0f94857438187021af439786f08f4f06343d3448f8cbe1e9c41a848ea4c701f425e525b9c864b54a1851fd8a5638c4844483b9a2e20ec72c51fb8abe17b42cc51ef8bae184a8f1c17302f22d021adc5f12c661812166c04d059a0d6ca8f476f9f921d42337c04f1dba12a4337876ea38b133c0474017802e478a8dbc0172c6146ce00b9654a363005cb324f7b802e3dea773c0171dcd46b600b93029e2f005c78b51a9802e58828c2c0172bed3c8e00b8f22a2d3005c8f7417d802e05f28b1c01725a11a0e00b86829d93005c764515d802e533277cc0171df13bfe00b8efe9c33005c70c4899802e22628acc0172ab10e0600b8380a2a7005ca6546fb802e1bea0a4c0170291452600b9546a277005caa75125802e551209ec0170279447e00b94bc9d1b005c74642dd802e0b7287dc01725c91cd600b873490f7005c43d415f802e057a324c0170c9100ae00b802aa153135492d408780ba064404350a5851a589284cc67d00be194c138803321324e04852808d07664524a1050a58ca64be284cc67d0ca609c49c9505380a24b327e2c0472dc5208e411848c9f83)) (q (ReplayFast.packedGroup 6 0x4ccc87740038cf609bc32985232222557411a400180b244348088003000200dc0188fb71eca07ec339805501d23abc14080751c66258c96590ef22221a5488a853f0d760f1445684c5108a4eda001c67300aa03a402c910d1d5e000c7b283a9050201d471992cb21de1a5403391150a7e0f1426293b720aa210c7db937b12c61aec88843c585025b0408443a980063d9402c910d03f742b472187eb108a07ec03bc07709be12f2001c059221a404413d831d03260634868904f000642b472187eb0f465b3c87e4003871e09fc9ff807f04964d5487782df0cea1a5426880030a7e445218ec27b063a13149a2431d84f650c43cd92b924b642b499981fba1de4e2487e405980b2139c884405980b207ec332810b05124f7a0fdd0c1215a002484a810b02120a3c27596c080db133c0fd4059a02201b403c807100fa01ec8278f6521de42b418c9095218200c4087818d00b2003c130910909ce4ff42b5831d21a20a349f295950d120ccc88a81330fd24cd218ec8bf21f901b680883a9212a499c877910909ce4ff42bf9117218201b412a828f051a3d94868831d068643f48e287a1103a0f1488d406d8752425402a910909ce430475793f7215a499c877806d26d20ab42ab91150fc6097c13084dc8aaf1a249f244dd9eca1306b5f90d0875343f418c90ad2212430427393611eca0434136852327de444487786590572373218ec19322124d0c8084319a182002600490ef063a3d9426090e10752443418c8fd912ca44541748101123e3eda18cc31d1eca002487784c121c20ea488684df04ae0b9c721891f0fce3edc402852306320ae488844c1a1fa13047ec831d1eca095c26e84e52b89137600490ef063a3d9403b84c509a6496488644c1863a3d9400490ef00ee43f43e384bf22190c7618e90e102de1304886831d21c2197c12b90fd25aa4b4488a850d27f5130618e90e10cbe00cc26b916a863b00cc02f800921de095c18e910d0ca619f426093351c8644547ec9329098a45aa260c0330fca224492f897f281e08d42628fb70a46444218ed109001243bc26e86650d1a00cc12b8557098240448278e11031a1e74454925f2b8644520b7c4d521f9002630d80091eca133c87e40098c360024063d0e1098e43f2004c61b098a5794343806d04ae01244538665094e14142b59109265e4d0c88b9011007a159c3eb87db11221ea4402816f27023f6408080711f6e0adc06380090fba062c055829121a20edc18e461b8fda186c7b247eda1fa00ccaf282570fda4454711879d24be570aaf2d10d0ca65794afb8f65006645aaafbd5e50c37186c87e55e5a21a133487e497f8ca6225435148c1912204047218fd88c371a1c12b88c11fb2186c886897f2b89186e12b88c11fb2186cae2c1011f6d186e12b87ed222a139415b90e1114e1414ae287db1146201442f831d0ab61c1c888861b0efe446aae2c0392b8708d49fdc70722214e1e13680331fb202bc102807b027a3b7487084d50cf2551487752d59c464b549534edf8cee136433c93fb21de01749c3904e8d3f14dc34f8897112a48bc95c96b0833f40440cf88968b973b7c2e58fb7258e4042772c4e709da43847b2850d0cae00d40308ee4ab7f04c42bb55b5886a59b2ad7c6630cc21d9a3a3c5f90baa1d1c35c529383ea07cc2df9292ab0b160476e55718026003c0c253dd808e4f721c2c38f070a046a4bfc26f12fd557e59d94c71669551e0e4911f07f9549e7318857140d528616c929b0a55524e2099296846f01a411b437b88820dea8a0cc6329253b4e2ee8ed29217103c4854491807e124235ac05f228102a635a80a8a54f017c95352e584124b92a3ec4572a8d3cbe2768f2ea86710bca3e48af850a22ba9c4c4cd2d6d4de633193008d0710043414fc58cce3f128f6c44123d93c86a148f2086db20bc1b643ed87da528299fc1c926f108de1338236a5d3115ca93437b862a0dea1a7c147069d46c621691b0905b103c41640a987ae02a274bc0391d2d173e13885cea0ff0f5c99f4f77888e48da4e6c429089a20d641a928e92bf4ceca1986a88c7318e430348fd8866557a170c0df27110b4e4c482d3084a0b5c3738425040e080c16a80db05c10bce1038209089a102a170ca61040e080c21282d501760b5c3638f7712310b4e9008989040e080c16982d705b2475c2068433086227ec4e380bb123226a421e8315223a0eb4170895f271a2732170c1c10176081410187531cb21efc3e488d127620cdc1a0881f05c241fa169d201131227ec16983f7040e080c16a80bb0d8e1b9c103820311c224647bb8a6085a726a410482070d8e020cae1820311c22464209843d062a4ba4179895f08560b4c4e395af2a4223f2179c43d1232104c0e086c7040a080c3a98bbd240e231446783ad0f2a0bcc68b89c7066a0cfc40f82e122554ba636380832419238621888e09c3700e470d92b2a2eb16a49744997922226d400a80272b7e23a246fc99711bd25ce102897322ea458412e9198a2eb095c13791749eeb0814101894104ae09b47ba556bab0a100aab2c43f2b8a3ad21a4c3af06420d22aafc6e705ad480610282072401547e1d78e249f27104c7c9536b8412080c9b55471886a23aa4cbc92502c6265a971c35907bd236e48c88f711b626224e9c9d30882266296fc1a907c5480622b956aa123) (q (ReplayFast.packedGroup 6 0x1e6c91792b9215244443308707222a4db48778301221101fe00090e10cbe017426a80351d5a3ac40c882712d9a123c97c879d0f361e7c2af8fb7245e497c95c885f2152123488885070e0e446c88a80770a764db42ac860110de582203bc00121c200d432f92b3055a1354246850521524444383911500963f6405790c1270e039a036c68f00fe01b492090ee80db3abc03f9053212a4a0486880770002438487e84d5040a01842e5808f1fb1019e00090e100ce4fcc84a81bf2d0a248c4d0807521de3d94265803300d906fe0df802f805e3d920dfd0fd0002438403393f3212a197c0209281209e1a3c757805d09aa023c7ec8ef105ee43041c5826d1d2e022c7168fb70f3a0ab4057804b03ae06fa0d1c0e90215023e074869280cf00bc085808f005e3d94868807721fa234c88a800121c200d426a867900cd023e04790ef09c24422047c02f1eca01848688eaf00ee023c03d88d320a6445484a867f25ea43f2047d0d1005e3d9403b84c500db3f647b280610002438401a90fd0a7212cc045402f9e5e4422000c001005e01b202cc28f046900be02c802f1eca13a4884407784ee4302017c001005e01b68869343221100ce13690c0805f00bc03b80590d3a021400084f700661604a069094805f00bc856807721de01642628001092a43f40199095034609cc03d807f21a23f648279389107e389a019c0771cbe43ba017c033005e02140008319212a0d54032d4ad1c6100ce01987a3113609a402c84c500021e3c88b864f284100ce11a802f04d2016426280010ce60d5486086b51f6e00cc2498e910316023a019c00103e25032017d0c100b21314868827d0d3a021400080331f6e00bc85682990cfa426435a90950f46505413a402f805e0164262807721de018473f9095034601ec03f8fd9209e064418e403380b21314000806500ee00ca032c69d010a43448568299213242541019415222e193c11b8065209e4b1c7ec4033a1de434401981a300fe413c0c8820b221100ce87790d104ce445433d827d0d3a021484a829b0066234c7ec806d21f9068e860827b00ee43bc030867b040a016426280011d5e19cc13990d104ce44540d18fb7005e3ca404591110f46456444d9383222e1e3c1ae871b0e3214743b982ce834743bc04280590d3a068c827819109ee082e13d867b00b21314000958521fa444445591c4834700040298111005644242c081a30416503213ac89b2706445a133c27b04ce4422139c27f27e1099e03080010b0243f473e88c90c9a3edc76e9110841f09ec860407780b2136c8844059a21200048f2911700ee016432780530b021e1c9fe94b32182141484a911105720d0410787db24be228c44b8e510d9d08d618c909480ef000403b909527fa07c62c0910880ef434402c800123ca445c327805300ee07c418c90ad050a43047b28033221216043c394b30a0a444411a82b90fb6497c45188970d9e1884351420b9cea4aa20f8c07700b60a141058f6480ef01dc7b28319215a07c4105c4d100cd07c602c8c6880ef0004457805b863242b202cc00104aa0164868805b212a09d412e8f65115e42b202dc67327e1016612a800100a609f413982671eca425485693dd0ce64ff40a5822a800300048604055a7123f62001d3332159000603b90ef00b2443487e84cd00b24434001909500aa016c0008fd900e2442427481fb265e445c327807721de19ec0f886a283f7095413c84c083e3000c84a867300b6442495f856b09d200047ec807100aa404444b88950f6607c411580ab272a0ccc0c58101209e3edc0878037026507c64488059221a016c884932f222e193c001909509d249842828673257e15ac03b90ef0cf601540008fd920223abc12a828b0502434485683432c5a23049a3904f1f6e0dac0d38627030644440f8857880ef01dc02dc059221a40447b2803100b607ec26c90fc83f73d94856805f221a09eca05405b800642540008fd900b24434808805b222a234c13f90d1032609ec87e84d92689016e02c910d04f6016c3d1889b283643f202dc059221a000c84a901121fa09ec01884d90cf2384404790ef209e064c9ff90d0800700047ec8059221a404401e80090ca609bc85680031eca07ec888866b00b6225c92f940f10fe159c7db82ad222e149476e838121fa3b7c88a405b9eca4434137820b00b643ba105c009215a1a6c03d924083f73d9400490ad221a09bc01e820b046a1f7c92f87a3112e016c877869b03f6509c3d38677209e44544699573211907ee262836880b713447154003801242b4886826f0006497c44b805b075243ba02dc07b26c9000ea0795c4800301648868001212a194c137800300b63d9426f90ef21fa4e2499b8e7880b7000c2628001212a00248568059221a09bc808803d00b6500473f81fb0f3a1e8c7db911124be226c33585251dba21fc2b382ad222e0e0488a8677284d000e0009095001242b402c910d04de404401e8003222208d492f889700b2443403383a98ca619ec35041fb80b24434000909504de404401e82350fbe1e8c00490ad1c22397c82790ef0f964422001c001212a00248568059221a404401e800305d6445434a82df04de194c33585231f6e02b4a0782b71c361f7c28287a3094a003c024824f24963d9414d8e11071e413a001c009215a247c7db800300cf) (ReplayFast.packedGroup 6 0x23f403f9201135d01fe48c82ad0c7618cc322820904060b4cadd90811d1220ac77384672052271a03bc5fb00eb176430940718aa24a62036c42d108d01aea4c926e80cf103cab2405f8776595a02ec0c524d2396a02dc633002a007432280230e7a3dec8064059a8ee531a02ac1c5084e0bca023d561120a27d2021c205040625047ba8f82808338ec028858c80775294a7d877480671c3c35e8710805f08848d6402587360e542054009840600ac15390fb278e093a003c10f00c61e02001c063015a1bda000c007221a0004870800309a643f2001c02f215a00240128f650002438401a803311361e8ca008fd900f6000c003923f09e500ce00480070c324432017c0251eca017c00090e1006a00244ce8007221a002433e8001275e4382012c003000e4434012867b00650096004800300024384003910d0ca21a8c44a92b921fa39dc7db910909c643bc9c48024801300bc0048f64805f001c107910c8013001c88680430012444401790ad00ea00ec88a8255000e443475789630cda011ca1a90c11f6e08ac96587ab059209e434d90d121de3dcc1c590551daa0bf47ec402f800e00bc886403ba1820954003910d1d5e09ec131826f04f23d94856909521a2011c3d5825080130954003910d00024384860827b04c609bc13c8f65215a425486880091f6e3afc31f8fd911a64452004c0031d5e0d441289115001200ce87784e32211002687e8007221a19dc000869f21c1000e003910d00123d9410780032182226c3d18895112200cc877800121c200247b28035000e4434a008fd926520da488a869b0f5a42b2019c00121c200247b28007221a25d48848897245e4d642b58032800700048708007221a194498386a521de001c886867d000500ce030889b0f46500c0c585b08013002401d8c688013430401d8007221a00cc877867b001242b400090e105020a1484a90d1008225d491c819e80830a0484a904f00d6001c886867b000243846ce80410ca23ab475889750f12225c44a922f24be4ae472a8785281e12dc27d855f1f6e17cc0808055104500ee003910d0076010e84a826f218100ee00490ad00ea001c8868047218207ec884403380060026003910d001200be13190c08013001c886867d000243840048fb71cee43f2012c1011fb10026003910d0002438408090fd21821f1c7ec4007800e42b411a802f006600247b2800121c2199c023914721de44242768025202200ec0d8847501561ae488b80710d121edc7ec8841222900ee0048f6522124cac82784ed005e001c85690d1074e0dc46be402580123d94884932b209e13b40178033000e42b49f990d1074e0dc40128c50805f00bc019c0091eca001c02c90ac805f131401790950cce00ccb5790ee80670004063402584be4302004c007215a0004870802521a200cc26590ef2212430400490950cce38f2019c007215a08d4019904f004a434400390ad00be0004870803527e60a34808818d21820984046879d0f3648bc44887b7254e445c88a91c10e0e3edcb659110806700948689109000e42b43d790ef006600bc84a8667051a430413092a7222a1a2438386b922223b9487e4033800e42b411a87eb0f461f949178007215a0094868800121c24fcc14690110f6e445c8e08fb70d6a4302012c007215a017c00090e1006a3ab47588265005e425401d80330fca1fac91787a3108a0234884818b03260644808904f02221ebc3f090ef222e449c970865b0be612349a684fb0ada009201dc00102de4382019c007215a099402f800121c200d4768803321de00ec82787af221100ee00390ad04ca0004870803527aa187c340848d222a1c1c888850d21f900ce00390ad04ca017c00090e1006a4b1400390ad04ca220c89392e1006644443839115254e4302019c5f30002438401a8ead1d62195c8e3848d0abe13ec43b87910b3500be02d80078002438400382891eca05bc00090e1000e0a247b28035050e43448608283212a00cc3ce879f245e497c402941922221c1c88d911508ba001c8608283212a095400090e127b23edc017901105123d9487e807705d60c6a019c02f20220004870800705123d9401a828721a24304141909504aa0814a0096cd1fb2413c96390fd09ca3eda017c00121c2001c1448f65050e4344141909521fa13542e74007800e3d9400090e1005e404475790fd09aa00cc86885cf212a00ec03d9423259900ee003810a8067001c7b29281209e017400090e109aa00cc0179011007e1a3c044879d245e1edc88b932700763edc8e0909521524444884870709c2430488a8c4b21dd00ee00090e10a1e397401d848b212a44442b583571c9e1b9c3a04033800e3d940179011032606348689281209d001e019810900663edc757939b212a01d446990c1222a43f415b800121c2001c0364033808601d487e8067006601b625f90ee806701d488484ed1cd202ac757939b212a00bc808868f21a206dc01984ed264e445a033c07500ce069c8844067808602ac27691088067000487084c703fa09ac860402f805e43f400090e1006a1354036904f00ba00cc84a93f3282a434488b81910cb602243ce922f091a143428791110d4e3eda019c03300ce43f4036904f00fe434402e800121c2135401a808f1fb2234c88a8679270a43ba047c00121c2135401a808b0f3a)))) (q (q (ReplayFast.packedGroup 6 0xe2e0e1847d08f616f43ea81ea87031f343e0944286d310544bc435186a218521aec0a503710d462d4835111f10d5e276810a86a30d4452983538bea0c6443a87d503860b941f8897686a30d442fb85f514650d46436831914a50c76a2f8876863311f423c81650b310c068b88fc682a33b2c0a8842d283a0b1c1af42fd9102295217bd55f16510bce192913485d7398c9f6955885cb11ec23e880885bb1aac27c42d78bba49fc9d8811d119e4f8c83042d3a98e232c46785b72d490ae621880db24150ade15b83b3076e34f215bcadb075e2bda159d66f285d0a6e11a8d7b01710a3e09a8234851735946ff87291c150a260be81f685031b1ca6b427fa14a1de213ac44d0852178c13a427d88ae485a13dc27b04fa29d40988afc84fb049c0958b9484f72dcc56981291a8509e60d4839307c109de1a288b70425005600a954684eb005441a4273802a2732138c01512bd09be00a92c68033005400c4267802a553a12fc01523c5094600a9250846f0054a0441cb802a072a11ac01514c9087e00a8b40802f005400b4211802a46da107c0152365082e00a91b08413005476c4207802a4612102c0151e45080e00a916882fb00540be41fd802a458a0fdc0151d91067e00a915c8323005470c4181802a454a0b7c0150df5052600a814882bf00548a44155802a44ea09ec015224903c600a813c8193005488f408f802a0b72046c015111501fe00a873480d3005443d405b802a057a021c0150c9100ae00a802a807301a43424027873a1daa011c1d903b60fdc00ec5bf03ed005601388fd080627ec00a8027003a10bc47e8403007209541018989138e0c5c1dd820d225a010c1f2401d803a005401388fd00724a240118989144a0c5c20888eb1c8a24e452c804311ee0f04b2b845f123220a40e291df12ce2822021c03904aa18ec31982050406029435c92b6804710f421f920111d6249200ec02711fa100c01c8015003a0954102820304b206c41f1820707ca10bc38888c31f91007601c82550c7618ccac0401580b6009c47e8039011e005402183c111ed005601388fd1312005401388fd0806016c01c825507ca10bc103801d040a080c70a80231e2e10e495583ad011e0c5c89988da80b718ec900801d0c8a008c085816f01fd01561368f80808f09847b840278072009c201842505ae1b1c07882f2804f009c02a804713f606fc51c405580720b4c18b831124022662013c03904aa18ec31982050406009c023897300aa3e3a013c02700fe00e412a805b07ca0d4c1f185f912ce1714309405b80fe00e41028203035e06ac0648f8e804f01fc01c8901040a00e4101825904aa18ec31980470d721d1c4ff8015004e016c0ad407f80fe00e41018205256d01fe03f8155030200e412a863b0c66080c02386b9011a13b42d4836513f6220402141818072095431d86330412080c04680470d7216a44fd83e5030210b41b3415580fe032630a8046811b00e412a863b0c66191402387470e7901fe01c820504063e3c4b982550c7618cc02ac6b909da464a01cc07f0072023406481910bfe0154103820311c226cc0aa81fc8323032401c8959032217fc0cf81f18b6642da0cfc205040605fe35b8e0e82ab27ec18989a8819329640df807e811b01fca38803992b201fc02a8205003a009c101819f011a00e4acd921b2a06115c22994d71c6e05fc9719043052a0a4c46f870702023f4a01cc07f037e081c03f820311c21904319801d004600e4378920103f500e60cf895900fe023485d90b50072082c0aa4039811a42ec101908100fe07347d881f10072084428880c8841718cc00a80dd0d6e1294858850d144907f64b6898f13061dfc16941f184063eba046c19f12b201fc0df808d02ab080c1028297014e18ec00e85b324ae282a046c19f12b201fc0f880a7052201540df808d29ae011c0aa408da40200740118707011a07ee06e80ff02110236103820311c21904319801d114e1bc4acd921b2a06114c080924903f6238c8488e47011907ee102909b1faa411417388de83e30074011810b240203fa0dfc5db26e5067e4ac801d00464804b7a41558406444c861909705720b4a046c20513da278c4f089990912241c7eb407f80fe100c21282d70d8e020c179407f923201fc4fd90c305a60c4c046407f93f601fc0cf81bf120a005400e80270406008c47e8155085e4aac944815701ce4dac10f83ad241a235452381291ffa07ec7fc4155802a009c0aa81f1138e049c47b41f191fa080c7fe8ff903e207ee7d482b7131107c61018ff91ffa23f400a802301ce1b947bf900a837f27eca828a38833f25640cf89fb2a4228e447e8633040a0054101802301ce028c14b91ef0c2a1b9435b85c90b4a129cb29419f93f601fc4ac938d1232067c1eb83ad0406104c4e38321037e011c530911d240e487c5008988837f104c10188fd131248044d4831321023a2c159845e833f0f444ec41918c7619140b7c4590bfa479c3a88778811f100c4fd407f92b201fc04740c78baa16c2047c08f0806480481789d2811f100c31d8205003a080c04792011332111449485fd13e649048f389e9018e0f2414a86b713c212ac84f82e52165031e4748911040a005401389b5132e055409382e51ff5023e21e808da40226a203fc07f087255aa03fc9fb087a10e447e8a39120a) (ReplayFast.packedGroup 6 0x354065893b003b07f400e428187420c6418e85f5038611dc23c82810a0e10c406d948703b2293408e81410946109a283c1c308ee26444c095030a0e0474749842685030c641d08583063a17d4300884910c222141408a2d0b961812140c47708fa11ec90d9503017604742ba8a1b0502146a300c5f5038611f423d88210c0211dc23c8e931d323a84714940d09b63a0cb1b82bd1d4d180623b847901aa128e7498e991d42136c25145cb8a9e28fa2c1c31d0bea070c11b847708fa11ec52f8a432a06141c08e857510c23a4c410431d8bea070c11b847708fa11ec3a9831d29e2318c05d882110924c941f78351130a173c51043ef88ee11ec4b785cf13c90d463a983ee863b1d4c2fa81c30b06172c1a8816d0c020c744e44601a0ba27522c1c23714860c744e243a1863208dc2f28c43244a03748f881df2436540407183f907ee04d429283a1126e297c2c18a43138a070c18e43a1823a0e84531892b0efe1802292c1df07ee18440f9929502ea14940fe461181f2184230cd53f091e184607a802a8c0311f449988cb124d0e862f6811d08ee11e40e185cb149a109c7498e991d42137426d8fc1035e0e844ef45cb83861d4c2e583ef8efe0fba26ec47d08f213722e5c9ef063a26da2c1c2370be628da18ec75308ee11f423d87290639109e23b847d08f6109a2bcc1fd26790c6618c88f88a8311e423d854110a2181214dc48f08a217840f981f902f6172411a829b0aad123e07c953887df11f423d81c320b50c6618c891a871711f423d860707de22141f583e910410c66247816509be17b418c858313fa0e2c524893b02ce058453189db0af234b21c5c47708fa11ec3a9877f082a416c1f7838b1d1e3a740c785811cad15e621a9503032201f42bc458588ee11f423d8f031e02416a1f7c47d08f618e41f783f120b5160e0b285828af311dc23c90d50b02439a247c4df0af2246c24785839fc224ea247c5cb0632137c48d857908ee123ca8186011c6e27bc2c1858521b1180623c847d0bda166443a87bd2a0604740cc954d1c6e10d423b845d2a0e4bac858448f88f211f42f685990f22222424785ad14c5123e2f6847708f224ac501875306a23a547478e9d09b6123a2e7c6cd0a35172e26f847908fa17b42cc87911112181a2ded5f3126516b63bf860684e7177c139457988f211f42f6859910ea1f540e181eb07e20d422b6c3ad283d155e07893628a8b1c04adc45258b920a6a283c4350bce19bc47280530f1e12a433595b4871708dc23b84791d3a3a542928e8e803b112c00e93c886330c6448d838b14c6141c49d452589b616b2283c47708fa11e44a387490a0e14942f6877f2c1221b43c88863111215d4302811d1fc227ac2a7950113c9149695286f3128e1d2411b847d08f211ec51b85f30b2e21c43c9864b0a95141e4a38479267a130c87844df846e296a201c16126790e2e1a985ed08ee11f471b95f30e4615cc43188870c0a24bc2a7950712590d4e11b95f3126d0c6623e847b038617d40b2831910ea1e443ea81eb07e221da11bc38b0aae15ac11b835309be245c283840289bf137c292838a8a0f52ac2d8440386a6184448b435386a615142ab847708fa100c28345458716155c094813111e64c944e145078a0e0d4c1c592910de6137c4298a3308f211ec2a285f701d21aa449a450786a60e2c0348a5725221bcc0e084df08fa11e423d94f510a6150451943538a0e17d42ab81c1071611dc23e847900d24e5c3a48597091621b43a9886306a623fc2ba93250262273a283c4df0716141c1c58e4101d2155c23c84df08f65a8c0b087d908ee11f49cb87490b3a21b44318575025204c44779325137d141e94893970de61d24283892e8acf0a7c40044df846e28349b985db0bae137c2ec838b0ace15b42f9854d145a4e5c3a98749091515b62eb8a170bb617641c58557122a28fc226946b08e225f421194ed137d159e50f854d1465137e0e089130a9a137a2abc955149114969cb874925221bcc51d850788fa11e423d85f30a8254ec2cb448b88fa11e42454395888a0e52272c4ff0085137e0e0891487170e2c4fe435188fa11e41a8438b8716537c51344dd82da3ad4945859887170e2c30a4475897651b423a44c1801e4f3225fc47708fa531c25bc729258512563ad8572871754140df891b092a16942fc8505046e11dc23c838b23ce251c2478ee9094243521c5ca6312761d4c0e0847d08f210fc52985f505ca0e2c436816d0b2e276c3a48c6489671d242cb4495846e255a247d46d128d122e172941288eb1bf44ae4427a7a615d21e2c413077a0e769c58e62872b03bc1ca42378bf24c2c11b81bf0c2a16a448d8a4911f211dc23e8129148a510a1cdc7c116310b5e24982d70e463c4c2c386c722ae4a8a1a8c2e510da166211bc9fd07365a8c0b0823708fa11e41a893970c2a1d242d48a53084e0e742ce4351846e0d443a9839b0bf627f498596a302c2070423e847914624e5c3a48a410b3a17cc1e2435193fa0d4411bc23713f910e643e86cd119a213428d442788ee11f42ba812911f10d469cb874900d217e41a8847708fa11e449f96a3261618540b08a4d0b52295c47f859d025221b4201c8630ae90f16172886c846f0d4449d823712350ea62fd85db0c250e76435886087370d4449d439588f211ec2fb925503d9)) (q (ReplayFast.packedGroup 6 0xb6238dd58b110d1c16443888f1062196227ac49909e913462688705099244a2382d0e909ae3d62268d0d521b613447ab4703875e40aa37dc3d71d35024615080908def03a4360c5f12c3102de36080b70a050ade37b82b71aed1bde15b8ae9077a34c2169cdeb1a9e2c241698de08ddb36641db8b208dbb234c35346c59a7a37243948dbc8d7b3cac16a4331866218dc9aa46bb8a9e586a35ac6b71dd91a9e19283aa8d4b1bb436e804285a704ac169415b8022056c472409987ae085404c951c81c3103c7b440d181a20382351c6e724151a8620d94968d3f36b46d294c71a651a6e54989b117e51a5e3948c1a86f308c41bc469398521ca45f946878bde153c02c46858e522c5202ac05522551a0658d8e631ac519f60fd883c8cf7006c007815a8c83190458d40e181c200aa33cc161105915a693d910a82331c7408c85688cef2a448224675911e103c7b6466f889e537232cc4152b1625e21cbc3970e3e5492329c1432dd5194620c81d28c9f4cb423946298c52358a050c6b30142554224bc4970a55193621895f08c531ca46fe44dd8be21372311c6230c5119262d382d68c8b1f048ee4641877a358a31fc21523ad18ee08d802a800f07ec4a34005800a001a001c005000518ce002883a801b0014006462b800a1e02314c0050c55189e00287828c4700143c646218f7e477c30fcd21253a37ca30ed29d1b61039637480e525b1186ea08878723d5186637480e51fa118063748fd08b9f0a8422a81c70bfa51f438087050816485c38f83970ea1172e2f78df28b7b10f469045a1906e3bb41e488928a2f02ec24385168b0b17bc5d245838e82441a2bfc5ef161915ce67092151bc5152e24985418b6659ca292ceeb0edd137e1db8ee089bb17bc61044c38b5e42da245d3491cc511f622c81c7085224c471782fb26b6251a23dd13308e511e63e687cf100e2054ae8447784620ed418a915487431b3402e438ba7764a7a1aec5af22150b96ad98886850310fc18996592539090e1d6888c80830894a248040810f1efc462891d1779007611a95ee80171a5c261400589be28ec2f7801d09be11f423d82e50382416c0028479128e16147938f1109b651b2002c93b000a137c17282810ea6298a002ca5308ee15ac00e84df05ca0a041f585f10c0e221c3e081d1023a0fc4a978161110a21ac314800b000a11f43118479295e1374b0487490e9622e445e87b30f4a04cc47c89db074227f41c583ad07760e9c4ad80870482090c0518e1d06ba495a23bc01d09be0b9414083eb0be2181c44387c103a20fc4431888510d61d64314847d0c4611e452994af09ba58243a588b90f6622d423b9587149111de31484770016001423e861d02661cac2b9435d8b4e0d721d0c5df05ca11dc21c8f030afe3c9a1cac1fb26350b961ca844d246e298c51d848b0de61c044d583a105c9122e26f8753147617bc1ca801d0382190c3a4848b14a50b9626f8a3b0bde1d4c52982e512750e8626f85ef08f211ec1d0451b8d621c421cac39513f9100e2ef807f0ecd0e5626f8395147617bc28d85410de61ddc3a4840314a5146e26f839514761dfc531801d08fa153c2a88a27141a4a2479d86e507f610bc39193a313924c0c5248ed300fe172437e877a872b137c1fb89fd0efe298c944845908ae289c49d89ab072a153c51d4395872a28ea201c4df08fa11e4915960885cb00740e082e510da251c3a4847d08f2100a261d2410986141e03e881287434a7407783a088df0c4ca8f443988521daa201c4030b41109e37c86c487df10c406d81e0814302849a0809900550e86929854a86a71dfc20a9219090509c622c827080470774a8c83f907ee0354065802286a3540406e85e501c604d4292431d8862520a00ec01d14a50c662f796ec850311f423d81c30be2416a11bc87d062647ca00ec91b07420c6400e8e3f29aa491c0ee951907f20fdc06a80cb004602ec11b847708fa11ec1408a5f144224dc4c28753038617d436688211092146a140c0bb08fa11ec2f682810386298c3a98351104221241f7417982e605e411a4281884e24fa011c7030c2207f40f9401d86320e84140801d06a616f4a81921b023a02ec23b847d0aea219c42695f3125a21e4497401d803a050409a831d004624fa18ec01d026a050408e847708fa11ec18e857510c2219c434886b109a203c23780bb01b610e449685cf124110e606d80cb017608dc30881fd2542109c1f78439144111be0a181350282047411b8507126e271430c84bf0e52275c0d0834908de27da283c135028211e48fd8161127612fe3089292863b24cc011c6110d51007611b847d08f20c745218a4d1266286c2f6801d2d6a076401189ef086205843bf89810b3248a443e401d81aa032c00e8426863b08dc18e8a5f144224dc25f80d5019610e400e89f6897f08dc23b847d29e207644e284310e522614251c5732582392a21cc23708ee11ec05d80d50196036c0fe8985293a1b344d3851b0fea0b0a18ec31d087224fc51684a301aa032c2bc44a388f211ec0ed81d9004616fc1fb816103f203a451f854f0fb110e62f6847d08f2109ca7881d9086210e4436859902c2008c49589270efe12fa21cc47708fa218c46385730e5226ec4db89690efe21f2213c0bb01aa032c06d857908ee11ec4958921125a1dfc21c431dad6a) (q (ReplayFast.packedGroup 6 0x2432505d2ab06b9142640e860686f30ee41bc43eb8aea0fac284473982565a622b4c5692a050bce39c82f291b3303446c8d7294132cdc7318bee8eab07d43aa8102940703f4a68949c93fb153c5b349fb9b6e21f4657401788a207e40fb80f5002e27de022810c93eb153c6d849f3ab2a0b624f7c1830c4a412a4f6c887118e38244bfc87d19c125b6443897f12d927ae5d38b5906322eca4f4c5711be527965c395171695278e5b68bad13c22ce22b9c5731c11278622294ae810f20a404394b093bf0a9c1fd85e103c2268407d80f09223104c2f8843f0c0e18e4488952e93bb221c3e089d693b734ac7318b8093b32cc47318bea93af2e847318d4e93ab307cb4b8d80924b17bc49285709397334c5ac8cad0bde15c420989ca93a71b1c4e7c5191b6927361d981989397223c21d83b71d8927260538106938f221c48949c593ba32b233ac6750ae1270e053810c933b03ec4ce49bf957a396c53e46ff8dfe53624ddc44f25b9245637f8914936f235444a86088f1f10c415080db0f1d238615088e0936b2f2c602831917f5091e22781c508620a8406d920b0f1e49dc0c0816f048d26ce43e8c34935f03dc07d802a935708f418449a9891214524d3cd6910fa327a15cc1810571268622783092a960914078499d848a0c22351c0db0d4526665a5887d170d226e4478831110e1f0444291df10f2226c8e749979cc62e3a46dc5f10ae2182446d8db493232ccc6129215179d263e2088b249313304ca8b8bcc930b0f94869898394aa0efc9884981978608345ea497f910a221c8ef87c1253e398c72d8c9492fb398c72d8ca092db1f044b64975850e1c3a4b9c8870f8225be72d8bd492db398c72d8bc892d3398c72d8c9e916b058c22188b492cf08c4106912a92cb299c54a8a8529da2a324afc7531801256e05d94ff0a3125669a4929e85d72e846ee8d81183e4a74220816305d61f3c6a78815084611b41d683d306fe08c4636433b883e1b343a98e5b018a1efc3e2942d103e1fcc19d4957862257524a0c54f2d3524fe04e82969277153c47649398f82229249bc5530a9e2bea49ac5530a9e374215ec2bd199124ce6758e6316c924be2a78d18925b221c463892b9a5221f46484929a5ee0762493c5ef10ae15c2492c885246a1ef2491c92510fa248a492cd8b2d2e2c42491cca52d2e2ad2490cbed1666398c545491f8dc63b8a48cc91910fa2f52422c60b110e1f0472d884512e2321234ac6952441246e85a90f905d2428248cca9517ea25c459d4917a16e428c1749104922b1aac38749138bde15c2325c885246a192c3de4911831e272a068d0fb01a1085e0078216920f22fc6da401d80260072482c77f2895240601f936e8f7b153c3de478788321e1a47fc42b2989194e1eb865285fb116c17e4151880a05423c4c40f0f111a8e21986a291fb113c8a544918cb6124247cc3d30e8123de22c91ec86db10441b648f3887e2852477c18b1495072e21581ca890b17d424248eb887a10fc5ed48e9876e3602471c43d087e2f9246fc5511bb9236e2a7843f0be222fc303952f110e223c3e0883111362e9a46ac54f1845232e20a863891930c5479648c38efe37aa460c4130c7122fe3bf8dfa90770edc41d48bd8a9e2c3a186c30d1b4615446cd430d8aa60c3245cc87d156122de60996971af122d60939694915f10bc09e876a915b153c6da48ab877a103c4a448a3967223b45f946239cb22ef406180bf0d921b2c311489b882647440c789788487090c5e1469b81b63b2a121c415110e223c46388312ba61d7c34d824308c521d621e8874912b17bc611487b8be2182444291df112a221c463887b253e225e6bc887d19452256576929f1ad91ed63da800c910310acadd88810c8922365968e6317d1222e5fb929d1add220e2f785f118111e162228784910308541f1487f9bd62ecca658ce690f72bb457c95171561218621e884310c121e672d8e63192d21d618993f890df10ac322486999a637ec90a8ba690c3118c1db8cac90a30eb43224827862a209a421c43d108521165558e5b14d9210e18994b0908356f420986092532221c18a87c12cc602ec16c8d57042a31d241fcb5f01c22d7241dc4132b0520d62f79517196d208e302881d910e1f04b22480f971e398c69e47ed818a5a723f4c42f0e6e1da211bc415046d1f9e0649202829b10b40a681d88fcb080ca4247e396b61e2469f47e1a6ae074a322c8c70c891f7602484a88faf42dc85182611eb91916a4786448f971be4021424d849a529434787088f8f1ba4ad047bd8bde51fa16ad0fb05a91ede35980428f670b4418047af8eda1da42ef95428683110417543318682409210bc013042e0cc23d6cf492086098482047ab8cc2563a3d4c405023643ea3d3d08d05311e965e8920289c3138427190b88f4348cc1b24301852e5acc925425d860244c48ad825d231d0996acc82da84c744048518263216d061e0c38f5c839343247ad82652141044e0e481128f1f0b6c33682d481a300ac06880b88f1b52f4ac34789883610645c847878642049cae4478581de1b023c1c60710ae38323c0cd711ada12246b547738b823aca3b7c55121fd1d9e15293a28d4b1a94771474b8bde13ec2a785428e8f02ec7e8473d910e1f04ac38c288e6b302c5f4958716591a4e3498c348e57177ca3c471da7fa) (ReplayFast.packedGroup 6 0x145e65c8cb10ebe1c8c28b4835981a32cc6e285f10b9f21f450d88ce8b07160c2f68607110a221c8ef87c1118e5934a578e6b07ce03a42e787c1127a074a2c9c35f1446164a3b5c2fb0d45164e1af81990ed6203ca2885ed0c0e221c46391d90306164c2a7907502ce05944da476b86be06643b5880fa5560d762ff835c8ed730bc2f889ed0c0d15a672d887d175d0d7e0cc835f28a215a435395f30bda181c44388c7110a48d44fd86a901d21ef4379933d25fe3b34976854f12363422353ccb32be636c418c8dc48d0f22dc44b887d2d2e2f322b4c35f0d0e10d42f3876b0bfe15a2343c6a703320d7ca2885ed0c0e221c46389fb0a9e262443d84fb0bda153c4c481c3295e0fc482d855f0c0e22148ef8e6b01d220d43438dbf0e0217844d093b911e11a9e3cc835f83320d7c35389710a1317b428446a78f0a1a9c2f68607110a48d435480e90bfa4a3c37987bd10d11e162fe845928524cf435481c7085224c423982fb11411a9e35480e90bfa567c94783e90de624921afc19906be17fc3538a2522161c042d9916713091a9e5c68c0d0be2226c4f445cf969a2e422c1cb8d196648546e2435f83320d7c48785ed0c0e221c463858312da164c2a789e52d2e1686592887d1675164e49189908b0717b43038887118e221443591df0b061c0441e874910d2153c48c81651cd6167c074853f06120e7c83e45838bda181c44388c710d2153c48c89e1108a2db21f4cccf1bea48545d2435f89ba113491b89e9110e1f04463897f12fa2eba17fc885110e477c3e0835e8527088c2c9419985fe0fa4a3581990856036c14983eba67a1aa4ab8808f03b10de6220837885270fac36e858283330bfc1f4946b0d4e1e142f6860711121eec44387550856173c449880f02ce22342a7888b042a4cf414983ad03360664042811d128e4a942d095291dd21a44972927906cd0a4e9d282929117203c1f1888b0772066c04281c8911b2e244408db6911731844408b3e901f2dfc4408d788f0b1d545c68db10bde15c444388811b891d56b818427128e4a94348813c8d4f1a9c36ec45723ea0a8421588f1294603dc00a80c91fbe3c5a2c1c5832d2e3042353c18307d6160c0b390508d4754a4766461d99f236145ff850b8a9e1e121f4c2ff28d60fa4353861d0a1610c406d920b0d8e0a842f68607110e231c44291df0d4623c445b80e90ec239ac20d8be88b0733cc4f08bf68a1728b406d85ed0c0e22243dd888523be10c4a4385830902142c2f081e1023a1b740b389cc8dbb222c67946a787d20fac30ec0db08624cf4b02957112510fae4fa88d887d3203c4b84389875a11ca1afc755253a282217fc38906be0bfc15094a300290d7e1c483eb06be18742f68607110e22243dd8863038a0c94215845301b608cc765850b07d2239408e95230e4656d41678361075a289a1f4c2330b06036c765850b0abe231c2f685ff0d4e0b64363876107ce0fa4a5794f509f63022353c453064a071406d8ecb059e503476585af146918766828233116630321afc3eb07120d7c6e1450b981627846814395918e1f04784435f86be109c375839528f10d7e2f68607110e218c44283250856142c353822306c20d7c2c98723023a1874a918b8a8447085411146a78bda181c44388850792088c2c98b8f0c3b218c3e081cf2b7636fa2c9c42b1d760a8c2298325038e4b5c09f83670e661cec77381fb0dfa3b3209fc153027e05f43088812844710ac75d82a308a60c940e392d7044608840fd817d1d9a1b74409450b8bda181c44487bb110e2214192842b0b06164c70983ad0a15164e5b089e11659160e68589e11825142e0e088c70f820c9421584530ea62ef472c95bb0d8e142c05d822310420ff416d92d7054607ec00085930336021408180ff186e01e435343eba3b20e261f5824707d60e244b885ed0c0e221c3e0888523be240c07480fd1cd622322b6c7c1138e36c21c4c3eb0542109438094f72d1a27e41c443eb87d618743cc858308a615b23ccd4511b8518761f5861d0f32203a512c5ed0c0e221c3e0888d145a27847318b608f330eb422992108c3b28943cc43eb87d651442c1861c945b2fa44f08ce88b0717fc34395f32c0a1b142d78582944f568c608468798222784684461d9a0a34e430e8c0d2be658146d886871b8918762f889e9110a477c30e46878d0e36e2459d61101de36c21f5c8b3144a22ccad3880e839f07042af9439039e04a41f5480f8bda181c44387c1101d2896ad38971971a34e44fa897091671e6445985ed0c0e221c3e089e39672398c5f948b38bda181c44487bb13c2568c678812713c51e663cc84dd13d11e6644387c10d011d565d28e631aa51cb65c68e631a711a063408bac8c4f1a4429245178bc2078428b858e8963505c72481d90b7e04ec308875484830c941e4821506be522c730423381b610c4a0b81d9091e04ec87d8eba831f036c1e4821524062f441518203012a0904a5d406f8bda181c44388c709061d4c4478831109e221421e926f08c6064c0c7872d1166189c3cc862b07ea12c411982e300dd082e2df820a944310141fd8362943f20bc50dc84f13d120ee654883b16ad285e6468d23242a2da250acb5710ea2eba506ce092dde36524cac8c70f820c942158c7d042a0f241b0835f0e46047424191d1175d24360ff8201132a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7c839446388a607140a89487084e10d4a6b86df02b7099c37e933f040e057c93b8fe902b60aaa0a8cd09120e0544608429b8536118ca5b818309be30346b9816313ea412214dc46303060a6c2b685710ae70adc1ef90448ae3059c0b28bf68adb30346b9872d0be225621f4c5f111690a6e487829a8683059c1a0429b87d21134a48829b0e0215a641e8509aa523ba4378870c853717b414d854f174e308c6ab812713724f4467a44638a12118a2b0c54f203514268ec8dc309bf220c60888ad02ca18141ad8887088a1f0468486dd2c89137621387012a1a19f42df86df2b5e1c22258cb8d1a7224ec6d844af885254342df812488c7118c4418d3d115a23b45c7446387d2118c2a78ba71846355c731812713721efc3e191df0f7639acad180e9075a53dc68c83fb11e1118e2f6829b0c0a1c04442888723be1f044f18e6b01d20fae47888bb20290fa626e8df312821a021cbd45d08e60fec1c88306853717b43028885110e477c3e0829b13c64a74197ccf11cc62db214dc5ed174e24844768977088a33b20c8cc2f0c421a02078c48f053603d40c8855701e20fe406a823502fa527a17fc865038226b2179c6cd2a290ae6456835a84874d24b2242338e52573a115c43101b608cc25841cf8bda18140e78bab0e722dea0e7c88710c61f044428e63039e35720f0cb8f2dae36f20a8c16500df11142a7835a80a30edc1bf401780de005caf9806f002e054402885ed0c0e221444791df106259ec0f084350bce2f542088843275a085e5f28125180507860379487002d0146a438050824b109c33e86df0ed9014626e8ce1185e37cc208843f0a9e137cb54961b1b2a0c4c18b80e91a42067463e401782a2005c02885fd024a17b43038887111e231c418887d108617f44a78d28824b253c70488751a41014602885ed0c0e221444391df118e59ec4d9405189ba173c7044017802e01bc0a8805119c204942f68607110e231c2fe894f125504962f68607111e20c40928ce7082a2182092c5ed0c0e223c418843d1362209c44388c719ce30f44d38483079210b419287232972555c138405199c217b4303888523be59ec5ea401780a201bc00b80bf8862036c1f540178bfa10c406d801703b1014605f815100de17b4303888523be59ec21881c5024a2f9415080910e02115ca5188f1242e0e5c94285bf054210c406d88e101ee07840288113005504962f68607110a477cb3d8243186902fe037843102a2036c05f933d0d5207644fb808e817f137450f8431038a02fc69082a108ae23843c782470dba024438094a3060e23c410b822b29f20e5c11f80f700560cbc15c40bf887a209c4d88a0d18fa063c6b1406f80de04940a88bad017e17b4303888f10622d6442192ff16d902fe5d685ed0c0e22148ef967b167101be0a8812500de02fc50388870f82223c41882f32886398c72d82ff25fe32149558c8a85e7474408e94431cb6104c21e846310c225a466d83ad05e50bfe3e08e5b12222f5205fcce11cb61f0444389131be501be09289eb02a2049417f83e900de17b430388870f82396c25780be818717f406144af8bfa272c061c0fd0e0251f42848812817f17b4496860680df2d6c2f68607111e20c49d68887118e1f0421e8843136221fc4c38cd316b21d4cae98e590f0613ec0e091d110121b2c36480c3017e01ba1f4c5fd07d217bc2b88887111e1f044638831095e285c07e88130ad220ec380947d0a130c24a96924c895f15cc50a42ff824a054417f85ed0c0e221444391df0f82231cb3d896f0b410bfe1f4850909ba153ca8b8ce0824b049408fd4790bbe0d72037c11f00dd04960a882ff024a12bc28b85ed0c0e22148ef967b186912be092815105fe145c2f68607110a477cb3d8b390bda181c443888523be59ec3e092131cc610ac5f9412582a20bfc25781251a5210f45d985ed0c0e223c41889b1110e218c3e088850826073c2318e031ad20a4c376412582a20bfc257812516da17b4303888708b656ec2b08223110115862f68607110e1f047318cf0824b17b43038887118e574c36384830e4610544478831087a209c4d88463075a04945bd96f1168904962f68607111e20c420a843d08c60eb44d88887118e574c36486c709061954b77875310c61f0442788850382073c9da884123a2598cb3c84fb024a047c05f890d20b601be2b0806e895f17b4303888523be59ec61a85ed0c0e22148ef967b17ca090e2f68607110a477cb3d888f106210f4413824285ff0bfc28b84af0a9e37ca28bc701137912be2e58609110e223c3e088c7106216f470484152ba6118c3638bad0d020eb4b3c42ff88b60bfc48988db18410bfe44387c105fe1b74504891117590bfe284888f10625bbc44384af0c3a209c4ca82fe8a1330c44888bae895f2f844888b68895b3b6c4094385a5ae07ea1afd57124d649e4790819981ce17a477483e1138616ccafa415183320d7c2c98151070a1424af983850bda181c44388c70bfe27ec723854f0b5e43ca1f8c4af095a188a1c2ccb30d4e2e342b68e5a82a30544407835e82a3164c1af81990b0620d42f68607110e231c34385ed0c0e221c463884b110a477c21681c51f9227ec27d854f1312070ca5789e11cd60f9c1f88d0901d2416c38082a70aba157c184952d048a080c28b887d1b7e3b2c0a883850469) (ReplayFast.packedGroup 6 0x66c00b85ff06be060c1978de30c4605421afc5ff0336005c197842709ba378c60f816509be1f343e089d7085e4aac0a78621064a412c98d8a3d072607ec9549484865f09cc17ac01705710bae6a8877f1a650ae64618daa85370ae44a3419b833612c400b85ff1742378c60f81650536060c1758d4f255616bcb158c1e85d70b4c6c0429b802e378c0cd84b1183e2e8414d91d91a9d0a6e0b283890331073e302944d1109066e226819b038e17f4ad392a5128e07e417d8691039e108c29241cf839e066a107c3bf0331073e22685fd03f203d495289470d2202dc99e94292b4e17fc4e0835f08e5066e0e780171bc62e848ec81831b0237746f5842329ee0f4c1d691d90c461084a888c1f18da5ab408e84431d6a37841ad87cd0fa21f3c2a887c10ffa1eec40a8dcb03a6066c05d8085020e03a414d8d112a1a20f448a80f701f6171c2df925d041e163a14dcc1f088611341bc82eb04620fcc3a493e105e9073e00b8de3039e0a6a169c3b30331073e5d08c1f0886073a14dc0170536378a0ccc1991cc50a6e60f8d811742353c4eb89b90f7e34448ef956d078d09ce103829b002e0b4c1398de308c60bfe22c85fd017e4cf435492ff28523b6cab891a905571dac15542d38536005c1398de305a60bfc4748daa85ff17b417f42d3802e0a6c6c04273840e288c00b829b13a9081e10382d32be617f414d801704e60adc6f185ed1b020bfe6d5843b11822e82169c2ff0536005c1f48de2840f0a6c1978207267a3b6c35485fd08b20a6c16985e11e4202dc312c6a30a0509de32e82768c47059c0b28bf8865f0cbc17fc0171bc6307c17f94511b550cbe14d8017065e0fa650388870f822764b4b89da865f37946bf8b9f183a0fa46a5429b85360cbc311814da67a123c354817b046a0534308462385360cbcaf9832f053603c4169c01705a5188621388af07d718b41f544dfacf658e44bb432f802e137ca28829b85360cbc103861d884e4a944a386fd0b431d340fd815f0fd109ce00b85ff04e616bc0ac90370b0712bc5ba812b173912be09381291a910cbe00b832f23b22e8400b8463095d0cbe00b832f17410fae37e8266865f005c19784af140e221444391df0f82398c1f544af9b4e244460e432f8536005c2578c1f1bc6281c4f088870f8224ca14dc0171742005c6f582070b06005c14d8de3140e223c4188887072a0cbc6648843018634421cac325044610ac1ca4583802e0a6c26fcde308c7281c44291df1b5659ec60f43eb9a6659ec4ec429b802e378c5038887040e2e841b5829a840f005c1038de2878f1c041f5432f802e36aa17fc90b1a9d0a6e2118deb078e3602103c9dd140d073eb498d4e802f01bc2318017039e535c36f8e372be6109c2ff8207029e168409e4207839e17b421a95f3290e109c14d85530a9e373c6118d5719a610fcb3d8165077a477c9bb88290256164c6f78d19122a081a14dc1cf0bda57cca4384850c0a2f545f9888f077a20c42c98be509ba060c31284de839f57cc617843f1be6153c2f8835b0c0a058c44281919b2a477c26e861e802f118c0378017084e0644952894725fe1bf40e785ed0ada0bfc217813d0ed21b7c0af81fb05350bfe17f86050a9e2e9c6698d571a320c4c1de8e7a85ff221c44787c1106225a41978b590b062dea0e7d2a50dfa109c5d68df30ada17bc2a78ce11d0a1fb436384031bf906462ff91d30322073c30e92ab029e3a84310854f174e334c6f782ff1cb518862428b3917aa1fb4614461da3a618742a78c23174e355c21f96928c3b121445141cf884e17fca3c97030bbe1c8c2d781cf027a1bac2d0c6fd04ce27ba0e7c1cf02b2153c8038ba7024e355a0c8d1d3185e2eb40c88ce11cb61efc8ef929f0c3e13746ca4191975a17fca3c97030b7e177c261950d0b5e37f422e819121960d64b6b4583877a164a231c01700de160c2d084628b9f03a44004463a54a1bcc3bf845b1c12241c2f684628b07005c037877f0b42160a2ded1e10b2516862a788be8b27104421e89488b0738242428c348ae31efc4358e708963569c3c242ff8f7e0bfc3e144ad947a4bda1a0c86d0b350666093948c80df12b4037856d00de066425695f3128e1d2495286fd0df24bfc2b88751053610bc25885ed0682153c30288870f8221e44cb8b70868334045c48d35068235ba2b8c74d03f6057c3f484b10bda36d42a78822896336c42f784b08adb4a9437e86f9128e1b9cb81875508061c5c3a1853f8cc61c42256c06f0332005c95286f3120e17bc2a784638c96181215cc75105374a9437c92ff128e11640e387170e3e5c0c20582ab016a12b20cccfe1128e4a9437e85fd08b217fcad38a232b3e1aa499e89c108e603d405b9571011e3c8492e819882a3412c0a7857280df17fc14d945108c610b43cc8151084e179ca6b8e372556053c45786df2d8e1bf413381830ae241b460882b900de24543c042b988860ae20a8c0170536118c3cc945102a21c0441e85ed085a0714608890702ca153c302835b110a110c8ef8d771cd626ec1928eff01d20a9c45d94fd0fc9054600b8151053501be679806f1add05460a8879888c7005c14d94511b86118ca2885710306137ea28857282a351440a84463a8a2370c2f684630e0220f426e8749120e30442a781650c0a22148ef886b1cd6167c074853f0612)) (q (ReplayFast.packedGroup 6 0x1f963df91df0fca365a396c72d1ac91e964bb8d9320b237c23bace6f0546051a37fc05f0a7e1b9c21394792e0616fc6b2813d0dfa150c3ba415f8dce109ca3c815f2e051b2e41b82a50e623d4229fc05f0a7e1b2cb81872328f2177c6cb95491bfd14fe02f80690d9651e42df91e7186651e42ef83331a4a192c8e887bf23be4a746fb415fa63614fc0fd405f99c601a40af87a500be1fb403484551cb61efc8ef86ff0fcb3ad470246ff9cb61efc8ef843f0dfe48b4b2b8c5480bf338c3f283332b4a1fa41ee805f06664bfc41e87b51781017e21f805f18fd1fa63f287e90fdb4bfc61947e9887e396c3df91df0dff54342f581ed01d21bfc47883fb0fcf109c41e950d0b7e016a3f2c3332b4a1ecc1ee879916865bfc9389441274e4fd23dac317041a3ba4113912c8f672ec42f3843508d2486c736828e8f4b13740af47998bce10d4234921b051e024c07d810a8f1f13ec2b94785841a31520afc15f00d11a1e07a80a30d03051c0d94455976254246b2415f9a4a338c0af845517621a040628313082233ec2138c33038e17f43548459128e4a9407480b5016e3ba437986fd260a010c31087f90e3e1f0420581d5085e192a340c6c90d0d1156189841119f65424a6b921b0d8e02ecad282c30fe2267a0afc45308aa338c692921d0f0901fe213840300fe1b7c340815e8f0b30cc5d886c91bed16f62de929c8f0320cc9f694588c43109c2ef8ee9041116860e386a908b2251c95280b50c4d12fe213862126361d3c2d04455838a486ca6a9509086a535c71b82cb24ee1b7c3a14431854210c48a0417585421152068c0db0c2212fc0ba80d081330f5c04c44318862193406d81d929e61df609a89ae8ed705e40d94099813204dc47f4455a93a283c22a80fd02e205d450180c929e51ce6049802a8e5b577c63f409985420262365d48717611a56229927327ce1a543be46c9aac64a720a3c137028e00aa04cc0990fcd1ad61e8894c8d0f33446f886871b0d1a9e10a83d70f491a1eb008e5a8d0b04dc015468183f63f6a325cd65026237fa100c7b5026507fe0ff8201103d188e311810c8c670474a324623a55a02bc07f461d8f22167a2cdcc37052d118623088290fee204447b45738be6543a1cbc4470e020e5c41e45438d161c22168c1c128b20afe2af96e4827704ec07d830880d30b44a3582d1163e3ed458482bf00d10f4e14f833a80d311cc2b981bf08e60f4c034937126e610342ea88f902b2166c2a18adb03821a148078131156e2b1c572829f08820cea2cdca6b14da29bc5388a7f261a0a7c22083210ea63aac95e8e4a8ae74ea49b8454380d22c8215fd1d9057e111c91d923713824dcc54185d512c90afe8ec8473079a111c91b923b08e2103415f86150a864a449cb93730df20e442ea85b103f61ac438894e5256e2a5c54c94ed1541150e5358a6d14f229a414f9291062242aa15fcacd157e2aa456e8a7f053e0c4415f42d1963e3ed41688b0886f70dec4148385887a0c541c242d185a22bda257c72926050d7e2fc845318ca1dec0cf874d0e9e1be438887ab00850d061da8ae885a32c7c25782d1292a529c1af8b2114fa2a4c0e0894726e64cf458787490baa058427d8b15163617cc2af94f50681118e37c81fa86bf5254a538b2106be02ec2cd4385876a117a1afcacb154e0c54a4a8a7d082a10fc1fe835f0856247c23183b515d2319422983250709118e5658aa7062a10fc22f857310510d7e20a82fd07ca2b6c22f835f1f7645ec415929b0a221f04463912d2b960d148e842d188c62a4c4a393730c2a4cf42ea92ed05a1137e0fd8c6488c717e40e18463082a1d4ca4a8acb14fa2c3c94e84fb0bee03bc3e687d10f82231c404879323a2137c57f854d0a8612ac58d44dfab424c2c36394611629118ea5385f909be529ca4a8a7f159a118c0f185f9294e2b3458884fb253a17dc07787cd0fa21f043c9861d160215342a184ab16391876a53949514fe029c9858107162e561c56e92030d6a0a8c61b42d18b62270c05386b72b420b4414b459b959629f4b3187bf0ae7477c94e8b0e89bf2a5422c8947254a4dcc30a94290baa16c4ad089c3014e1adc0cf87b288c702ec2319662895f2c7c7da84ae89631cc40af41dfac6e4a0c388413b885a3a7c09d823503bd12be58f84af037e12c44a392a526e64cf435487490de617540b080e909be2bb45598ac316062c1c582843d062617cc2af93050b36149643987fe89bf2af456584df15ed12c658481bf1596149455884b1150d149655e84df8d9a017453e44af963e12bc03b8b20895f2c7c2579505161512c65398e5b0f7e477c94e8aee895f06fca828abf159a2a5453f8e5b08c71efc8ef929d16210afe10680c5057e396a1f9c7d306d90fa621e83af06423adc2c943c78626019a1d9ca7315e204c4568439985fa2bda1afd17722f6143c7dd432f821e18ca17ac3991df1053e0a880170bfe0bd4af981250306378c311832f029e412a197c01702a20bd409295f30336378c311815b830615ca092d4d70dbe521c2f38427086a07142298621024a056a17ac32f033751440a8c0171742005c0a892a50dfa066c17a835f085e0a6a1bcc31310590d7e6f18d8102ce0b4c6a742f5833605444a392a50df21bf400b85ff0c3a1d340af84030b5e05642579006833709cc0cd82f482a3) (q (ReplayFast.packedGroup 6 0x53c06f86e905c2247c295938f0e22088cabe83e319061ae42738d990dda3a8a09fc395128e1d2495286fd0efe04fc0fa921d0d524cf45ad80e901ea07f46cc87510e2e0dec9588c82827f0e543bf813f029e2c8209fc3950efe339c09f806d176504fe3bf8b211c120a7c18988bf0bde251c3a492a50de610f42ff8539027e380ca21855f0f7e1f04178882b075a164a09fc947254a1be40fd86e10f52033c24d873b027e1c442c686b10b6514e659083130bde10f46cc86ed02ce164c414882f0fee21ac42793050b3e14e430243958bfa116421e87ff072a1aa499e942901ea05c406494c903f90e56115845b114209cc5848b21161e29f42bf854f0c12221c1ca8880914308ac17082230b96228453e8bb3175a1ed45c248a188b6104c31c86070dda220444347ff887a1ffc0fa921d0d524cf45ad889301ea07f444d88a111462ecc5d38b5906322e82451c6a901ea4cf40fe809b08ca20ac3e0934b2cc5228618983152bd230f244dd33d0d5203d40fe809b02e211642fe9429111b087c08647ff8ffe09cc5848b21157a0c64587457f8bda15fa3ffc7ff0b9601b421e8b5b16b221fe18992968fff10f42e587ff2926181c189888719ce2af4b3f8cda8b9717b42e547ff8bba104c21e94930c72181c43f8313062a0eb4443832519ce30f446395d327861b1c3ff888b82f62a72444c097021921fe209843d292618e430383130dda223c4e28abc90f70c4ca49487984e621d655e94cb161107ce06f842b0dd207ca436c5ef0f051a96352804283eb47c4a7880d5019607d2434d5212a65218648e95d2908b1bcc95248418efe35a241dd3912cc520b6af98150901f1dfc5d948019282396a322c645110d1fc65ad92968fcb104455f47b58bda10ec20a877f076e18e21c3c0df0dd25282155c1c7070e0aac2054795887e262a157c1c308861d4c75a87cd0f82201c1578e58822f071c22c92a5128e1aa408b933c858b1d4c20b80c5058a21f446288cf103e1e54a70453186421104ae685308f5313944a347a581ba0422272c74f0e9a0554272476baa3205143b5476d81ba54823a2c683060d1cae380870e856b1d4c0439207056a4472162c6cd018a0b1443e47098e025a3422b847326e20feca51934f060d1bfea8c81dd01aa05e41fd813911311bae9bc93010cd21c2234ec80f225a1a74938943f27e91b2e89b944124e250fc8cc95dd1f490fb60b083ec8cef4224a7291fc8ce305b4a7181e68c4305ccad4428988a20a22272c52b24ea126c272411785f6045a2e2c07924da101a008c011001e268a04fc0111881025e04f80970055057e33487450de1044608892da80bf017c2b6815e85b7054c138415f82be51ac02f42058dd61b9cb81873102de1c320afc2050316057c16d8ae707c6060c33b42db80be0b6c31086eb042a10cc3b68769116226942df85c50e624b5c3bd87790c7f1a4402146218dce017a2e0d571261d0b6e02f946b1b8e359416d872b00bd0b6e0af820503160f7c1de805f290e0b6a0afc15f00bd0b6e0c5815910823ffcaf38b78836f06dc0d980a50b5507ce16c82db0442100415181fd03ee07cc2e380f9028e1ea223dc6e70c7e028c1eb86cb2de10816102805f28d6371a14dc2d905b619c420092f0840b017c2199289053507d60fe85c10b7e07dc0fa83ff01f21844102811a8537116c02f94790b7e543437f8de682b710bc944405f82b610bc9448ce302b6017c23d932500d24764acf92ab18662ec43f2880080bf017c6e340b5859602d4084413b897e0a6a02fc05f0316056c09d8621053710bc95286fd05351686217842725fe168234cc7e70d320c2209dc13b1b8d192e0d980a32aa904ee325815b00d2188409d8ef7255630cc5d887a52692200209dc62100d21ed42f3815b1a4a38dc39b873102de4ba409d47b59fd63bdc2c9882923be1e946194621897e056e671890f02b50e760e385fd128e4a9435486fd016e18820adcdc702b60e7432587b38dca109c944840307ee1bf42a187768c97062c02f445581ee552a195c7cd066a573209cc32b0272527a1cec90f1aca371c0ad8455073a062c2138947254a3ba437e80430e2e3cec02f44559b8e192c1ce84550f66365c6198dff2c0638123d9d5a502b62dac3d9883d07ba1ed45a1464b88aa0e746e384172b4a2ec432595790f3320ac2c9453faa860fdc046439d9aca0e7426e8d2480bf017c6f3439d85be11540ad818b084e114c1f5921d073a1b9479d9289011a033c1668dc705be14fc3f68e6f2de9023696c852b011a1de229fc593176220a441591df0f821fc4ac3929d184d1156a28815b039a11543cc8d250a7e056a3ccc79902b514fea83818b05be0e766f3853f1b8d056e4878ce31aca371c0ad883b105a2c7c6cb92ff077a2ec41ce83131a49056e416815a908305645d48ffe907720b4af9815b9522056a416cf77105901fe21383eb00fd20d618b8313188920b626e882c8fff087c3ff482d884e0fac03f8dc71a4a338c18984c282074c549388102904702942d381bc902711f4354481182f6087a1c1c16d07063ad2407d17f288244b2400c8a51cb6377a1cec43b08220e7224ec49d0a510bc622987f710d60bc4117964926fa49ca3ffc52b0a5a1274280802a8ff31f04b3447f19aaa561c6f647ed88b61cb23f4c5f50bee37c2044c4c50111) (ReplayFast.packedGroup 6 0x365420988ad19c211ec63e861f23c20e12456c6c91be5228e2858df29143005c58d488b8f42378a430c273160d215e6db8b89242a32ba428c4210be23884a97860710ae0cba18fc8c1075a0c7a3d0c7a1076a370c428877f02b63822428c4451c4203bc6f947a78f4e1c3a3f8c4450be21fc4a98831301de334a40dc4450be23884303952f01de221c5c48db713ce1f049ab832e9023056c3fdcc110efe30d23d0c06d185d1d5606f83230fed1cee94b9493131d1c961398a8e8ca709cc579464597aa2ce4a658c1e8c3b210c5ea43f59c4203bc6da43c382da0d6a1dac06f19e10c8e052810c863f10ac32285ac84030c94216814329e205e43254123887e10542f881c30ea6281c98988cb2a5e2214443831702da05a446383c30906574c40d872505620c8a001c43f0be2221444391df0f82473c0f691d12cc604bc091800280df01bc99282010eb20b1c037806d17ca342420a843f0be2070c3a993130c0e232c443884f0f82231c24195d30e460c7c5b685a1123a324218fc3ad085a050c73394b9063e33f41fa83b50562311c3298c908b4310ac21f85f10c0e23044288886865f018c19781d0840301bc992806d17ca16846944037806e08022d0c15b1a123484688843f097e33f40b6892f06b5152e208863880df01bc6784095817611f2037c06d012a2b2c8ec806f02a25a3c5f285f116da34a468c8cfd0842058c50c84432d2a1f3408e81290f82231c68e8e59017611f4686849f8aa20d6a23ec4931fa256dc82b406f88b648940378d10812b01b423e81e11a12056c565849f085a037489085e517ca17c421f8d290b5a232ca988887078203a44638c47020e574c04a86c72732080a24fcbe512222db223ec75502b60b1e684877f1a5107861398aca81570b24163852a80db02ac0368a2319e101b6055806d1a1102ae0f0933d0d5203d40fe809b243a224c2fe80ab00da071c2ff889b1a7a51ac23e9451251e251c717847328a61bf437c80b71dd21c5c0d481a1044e08242f4858d09324cc46278f67193d125e255861c86ff18dcabf41e183c21aa407485fd01565144acf928f28d61bcc1bf815110c22b5c5378aad15aa1b3406287bd25f614621bfc9c10bfa4cf4a2885c1128e4a3c37e925d0bfe0bc42d78b7b1aba5b5c56d42f18bfa11642ee854b1e410aae4d38d4e84e3024c07c810a83c302ac0368d3c82fb107c64f4111895646e2055c06d08b202ac907811082ef002c60a8ecc82234cf435480f503fa026c0b885a102ee224c99e86a901ea07f4af4816101d232dc6bb8c5f053e1104118831105de1fec40a879102220eb41bf8749128d044622c8db51b86172c99e86a901ea07f404d85fd2852051c0b081bd128e1d24738859f1b7a12ac2d38da0815701b45118af7022211642fe94290456054406f82e10dd24e740868215044202ac2758710822311640be8af708b204440bec42323b6476435480f508b217f4a14933d2ae20aac13891ad26110446088817d02a211642fe9429267a078440887a883c305f40a885dd08b217f499e85ff2ae23c8413884ff0a961cec39980430dfa4a920bed5f3092d044635480f508b217f4a14933d0276125c0a881e102f605f44a3821f0e9e1d341c9815505e214ac24f93fd02221e820f0c5ff0b5e4cf4ab8827103c1125e35480f508b217f4a1484968a83150444345cd9116087c3d445418bba1f044638d171cb24ec42a08bbc8a9717342a5415382a640fa2a5c5dd0a96163a44bcdbd1b9238345c748818a7a47ea3fad08d0e1518ce44b8d6c8acf2c0c43e8ab48a5f177476984931fa21734319858e840f231c3e084211cb2345c3b080bb023a1b1c297406d840e01b467842eb81ba54044fb8270840f01b410386a901d210f422d87f5110222843bf92a50de60bac5bd95f301a2356465085ef0a9e13ec2b342eb85d657cc5ba48a18fea22846ab8b7b2be603446b48319193d22866a7888186a22dea3fad33d0d5203d40fe809b01d2116c0e68413254a1bcc3fa8d571a9e1ef442987c12696074a3fac4510ffe193621b811685870b0c3fa851881a30c74724864d026a170c068486dabf62cf2228c0df2a420e1a103c06d08a2081c3bf8861105a2b6a430cd51002e2b72103c20715b5159e189856688a301b422887ff928e178c79d87b30dca1c5c3a195af0e211146036884108a201b421e8d69082a2dec2e591d510fe327a228c06d108201b456d8d690ffe10f42ff85cb1ac6281ca49888706261f044638c9f23a2120c06f86e9023a1c8c22847ff9aae21b46ae47f781be1ba4b3082e0827f1f04463886080db04fc03687551a224cf40b884590bfa50a435480f50056026c0fa8b6d072a16846948c910efe48523aacacb002e3442036c89b00da04fc5b6813f082617fc09d8acb0b9634a42d6877f110e1e0c3e088c71a3a074c8e884832ba617742a0c0bb023a1c8c363852d1fa21502343c313253116862fe8459285214e6064810c892f053410185fd08b250a499e9571235a1aa42168e472c2e0aac8fc44519fa2150493a417788a20c94a9f83cb02ee24242478686827f04fc1cac7550b410bc607c8611043e125a09fc5fd08b20e543bf89470e9204fc1158bb308260bc490e86a9267a50a46cc80e901ea05c40a3837b01921a9c64142f1827e0e543bf92a50dfa17f422c845b1642)))) (q (q (ReplayFast.packedGroup 6 0x10fca9888c1239e03a41d6816108ae1c0444088f108aa0c2420283fb14422f44297823d23f21c6410d863a83cb079429e8598910300241e583252a5e38840b080e9279e23c41fd960a90730024a778dc88fcb1f9465b46a5918e081c39186a4904f4bfc5ea47e5a9de002236dd2ff0db51d1697f872580121b6ea778c108d4b4ec4b408b248a972eec5da8bb90876152a30ec16d11e514be984852f06c5159e75a8c568a5f587c00793548a134dfc2794491834e4cf20b7c16f0e8909a6087849110722402131d15f1f1a09a48cb40d393322e02004c00906661b741204097801210ac1998241054251d40a7400986660904004883d0e02025c0a780d3073e476428440d38666090404b814f0d4a1d6425f80d3163651bc3eb861c81a7053c5494009812e053c06992ab066609042bf87010d4a181c1318885110e223c19291d923be1f044638831117614bc2b383690906473ca9883ad0e46058407488f1129a53f4b248a9d1e56209c004456791722bb2297d2ab1c8e2c2c55f8e5b14fd098e2bf8607110a221c8ef88c71176159c4618eb50db5034e04b814f066609042bf87010d4a181c44388c701a6098c29784bf15ee159ca9880e92a5a1b6c39289612ba62af43668317153d1c9621f8abf15520c5c3f246db960e2c7418c8ab88a5f1a9404b80d3029e15fc3038887118e22148ef85ff1416230c75a8b1a84c7025c0a7826281a7053c2bf85ff0b5e2a243928a8d1516157c27d8f251e4e416a04bc09701a6056ca5b839f95ee1dfc59040d3812e0ccc1cf856b02b6034ca5b8e4715ee2c8447a8a7d087e2142069c09701a512167749330873f025c352833302b62a4c1318af7162a2c6c59081231579098e352857f0c0e2a4c44291df23b222dc58d41f184c642da069c6a51525025e069815b066609040f88097087e116c3bf950d107a241c70485c90e920594b3d8f8b0f9a380c3e08e4706b6203c2a896632b26376204bc0971c8e025c94685e50666090489c87012a1a172405c80dd04064b64294870f01f652cc2758106812f07c43528333048217fc1cf84850e0220f46e1816501721c3437086d703f6060c8258a9d012e16ca1cfc1f102b61a9419982410bfe14bc0b285af08ae1c0441e904b030628f41c9839f25520c94904960a8a5f370c242c33329d209020f8c0d302b61a94199824129d21fea069c333048212142f881f1122210fc29788cb2d2e54c4a57952f075a0f040748161175a44e4069820328e6315c38089aa8a5f12140f889110666090436d852f227120ee0ad8e028a5f244436d842d2d2e54c407480d3040617c421f952f02c254c4074852f064a533c1d683590c7251a42088ce68db7056c5d9452f8db636620f8c4850be2070ca5b852f0ea6181c44291df10d607c47238dbd1b6a370c0b28e6b110215ca0f8c4850be214bc30388870f8252dc2ff883b171e07c465b483b8eb2225a297d4b7107507c6463841f0ec21b1cb4087230f82247429781f08f0710349448b5a890b1a94a5b8c110f0644e408e8e47090a30a48e98607110e231cae986c7185e22c4243935c8f07121435287830bfe2ce48e985410c0d1e0e35291d316721e0c61444858d4a121461a842d251112163528485255630d2242c6a502b6121461287c10bde4aea461cae1155e21f457548bb95122a5443e8a82916f3ad457448b584e62bda3ebc43f08862b7a05cc2a701ee140406780b8812f025c085810d01f6087a131d0a304c61f5c12b8e35211522ce7788f6a9163181c2af8a4e8b0f4e1427b45278bba5a842c385270ac60552457d24f26fd22b626791bc904f10141fd95568acf159c5884811937e2c2239bc5b327891cc61e4894c8d5f49ac178423f847e1abc14c46db885e1b94a3487370e6205bc36d83090e161a3c09e46ed810205da352c33325fe09020ecc20303b11a6e0b68a9a848352dc1204485967630ac4528bd688bb1d3c3a686a484831e841da806d0482117421e84850efe18765498b21085e4a2425f8b0915d205b445e835a890b01b41da824108ba2a4c1ae848511ea15ac21e896110a20c4c53e869b157912161ae92ab1641117657b82418f420ed4036814f0c3a209c1208e470efe10f40ad87fb101e25dc45f87cd23be0d1c3e088291bb2598c30080bb19ce270cb0e8592848310f40a7815b102225dc3e687c104821dfc40794431c05090621e881112ee1f34431877f029e056c2169139023a3d141e086ed1c06320c120845d087a25dc3e7879102ca1dfc6738e0323f622fc24285372df92046408814e904f187441388ad088a05940a78e4712ee1f3446387c10bda20ec222815b171e1084b4a8e59120e047405d834708fa3682456c827088a053c41d8dbd02ca0d6c4bb87cf0f221f340e185ed0abe47eca7a85331b6920ee0ad8dc8904f053c408861d93c222b4457843d029e17b44588e47140e221c44787c11062209c30e86e910760c7c59c483b978a20ec59d48b1915a22bc21e814f0bda281c443888f0f82218c41888270c3a47544588c2b063e2cd2458c42b28862cec59187b504822caa30ec61d115f278460848ad82b6053a3f2c5ed252e25843f2460181be1802451c10b0212024c10f43478be24a742a883469143026c39c488b84de06ea3d0d4b70f420ed4036888b1b86228461788a30efe3824a8484bf175a) (ReplayFast.packedGroup 6 0x387a315c0e119f2210c6544603875e2e121bec03716f50b166f0933d02e2487416288131c0637bc18c8cda858b01b420c81c1267a058435480e90bfa071c01b8cb11a0635c46d780c5053e0c8422082c51b7e109c08b92a5128e140c379874929d61ef42e9885310aa1d943e095cd102a075479b834306f916560368cb31b6251643df9235108a1ef22c2c4fd267a058435480e917422e9c2a3c54f09f6180c442923510d6151c99c8e708a9727f45b244fd8bda16121b7cb6d06262d62087c5530aa23062076d2ab0b5503ae28191fe815302e445180fb043e53240154063910e223c3e088311086593a01bc10f006e0ccc03187a10bda01b403780a9186a107c1f88c11087a21fa054c333006e02a2056c50b19a500de056800912f60ccc03187a10bda181c4478831110e1f0403784452a5e05a44428e2101da03ac077836f021e02b42b580090316152c22283330012062c5a9935709fa07440e9898d006d152e421881a86df0ccc00483d5084602b4031806f088a052ca9781610c960ffc235424384863ad2087d2ab015b0ccc03187a10bda01b403780ad0a96181a056c10f0666018c0378445015a0dbc3d085ed0012062c303952f110e223c0b688c7106216545d58bb316b2048c5c74595828654041008633108632b2087c3330012018c037844506de1e842ff952f02c205b40878143250e2e12056c33300c601b4056836f0012542459c40ad8666018c3d0836f001254241f8806f088a17b4710860701de223c41880ad10862e221b7c33300c61e84036806f06de281c2a5c88f10622f5442183f1182114262e88efc86df0dbc199806300de11143d080090bfe3884503952f01de221c44781610f8220c4b388843023a043c6da436f86de0ccc031806f088a073471080ef0a121fc46da45098666018c3d08a07110e1f0403784452a5e058471080ef06de00242ff810f023a345c66a43f1a64a00221b7c333001202b403187a1140e221c3e09671023a17fc03784452a5e0584087888f1062210c1fa41ff9d6a4784421410f87aa06da056c4bf0666018c3d0806f088a54bc0b68e2101de3292054c06300da2f52031c063001202a497f897b16720024054897b00c64bfc056810f03fe0f2c2178c35185e485460f86a5110e281a0ffc10f015a07fc2098009015225ec03192ff180630d4617843b0bda281c39d88870f82231c48e8760840f0fc43a541ff8012018c36d410f904e018e00480a912f6081c031810f03fe10bc1b78b45062e25821b7c009286625ec5d941ff840e018c21f8009015225ec5d6836f1709043e0318009015225ec5ac4087910e223c3e088311cb652c418b8c6e80c7043c1038413087e0ccc00480a9038615ac0c58509015a021c21f856b06660024141806310524e4c54e40878ea6021c0ff88508a13002405185f10c0e54c444380e902671f04a899662821f081c05482df066600240c592ab0006339a031c43f0be2062c14188291056477c3e091cf03da4744b318e5b01d2018c08780bb018202f409981070f62026c049862b005602e45154283a9620c5c6414207801202a44bd94ef171e02a414185090be21f942a58607242a0024054943329de4d5c19283cb286e052c44387c1118e1d7c3b08723123a081c79a8da31b4e169c25e93231b35152e00494ef2866372229ec4ab0e950a0e00480a912f653bc5c78333001253bc2f880a90316181c65b841d0be215ac442888723be1f041414509801202a44bd94ef171e02a400494ef07ae10bc65b85f1255637243039215083a53bc2b5818b0666221444391df0f82231c0e981d10ebe1d8405d80c1017a1c8c36385092742110c4348d6c865f261c197428383a6074406080bd050614260f681eb00c6043c09987b10c5627440b689f089fb477c3a981c303da07fc197442f87ae0c9411d9341286e57a401580f71d490a0e2218d76847b0a0c18340ada55602a611e80ad25fe00242ff842f08b60804054961523a6181c2a5888f1062119c18b8bd4885f08f43a2423faca206ca11ec009015a08042ff80a9047e10fc11e8d95140e223c4188cad29620c5c62b423d887e17c411e836f82da54ba11ec0090286540411e86091be6153c6f1423d911e20c4670823d296108fe00480ad0402050ca80950929de17c46e18607110a221c8ef88c706dd02a6a7880d5028654041eb80a3037a16ac35b80a9047e12a428495fa86df3ad4319420187960802056c0ad085e0ac6380968d0fce1a2c387423d862e31f2097c7010d325a32056c23d104e0ac411e8b5906660024a7782df031632dc001c43f08421d4c2f881c30c0e54c4a9788870f82231cb6981d103a60cbc3af8761000604bc05686550ade0014a7a889f09fa13ec36742b199ce08f697f823d16720ac411e92ff0e4a1c0490a841d183e474c30396a7110e1f0446396690ec202ec36382bb0b2a4b64295870b08ca51f4332843b03f6300a158c23d25fe30d211ec009047a2ecca778b8f0be2181c44388c7083e1d843a9888523be070c21f93132a62232c8e78317056203a40b08b45103e1cc41b78b84847b002411e94ef083a17c430388870f82231c3b0891d262659a405d8e5b0be2181c44388c70ec21b1c44291df0a5f1c046d5859525b21c2c295947d0cca07ecb1f423d907217c430388870f8259c408e888523be)) (q (ReplayFast.packedGroup 6 0x1a942f880e9087e07b48ef8885033a2e82038c00301d200dc35285f1087e07b48ef88290f0611941b78829110a0b7c5bd80e10b5a1cea031c6e50e19001619e82b48007018c002807100060a0465b8db5010e221444391df0f824a7472d8cfe850734cc28583b48503000c0028725025b04cc40e8087922636aa001c07100c6001400187b3010e02b66da812d1b421ad46844087800a32dc00187010612207c03880630be2001405680868267215c6d1412f979a301c72d87c1110e244c604412d8c923722056cdb50aa23682043c609110e1f0439e4071800a2e3a031c2c5182200160018071025e018c0438005025a532c056412d876a04b40998913191104ce44787051062324c070807f190d04b672d87c1110e244c68c40059a22001466186b5253a32ec3e680a502650016688843f0be200dc1898843050223ec7c988291056351c509812d23be1fe48e781ed017a001442d88df0aa9021e031812f00e2000c04385f10506142c5d34283806e152c5a386092a2e223c5b7883100fe20fa043cb5116ca210c41491df253a2e6a031c12f00e20b140318087058a19145e387e517b9021e038812f058a19145ed4063964a2cc45938063010d04be0388003006e1c943f1870108ae552c09780a50b4e041c95680e7009e5502097c7250ad60b140c5812f050617c416e832f06a618244898553126a485465e4353910e1c143e08e5b19cd0cbe0c5856b0e4a04bc162828305ba17c430387051bd50b762f880371a9e0b7430489130aa6350216ec43f0be200dc442888723be1f048e781ed1cb60cbc6504283983e26444b98912825f0b144098b3881032ce4097966280e3000c01b87b30fc61954038843f0b0a029424985a7103e550427c84f105ba149c04086b10d6e1c8c9bc873f29f2158c921811d07560d4c16b91d119ce481414143538d322ecc30183528d3300dc5a483b516ee1a645be458580e21ecc3678585107317c430388850e0a477c694929d1bf51616162858490371ad46ab4585876a17c401b95310b0a3efa367c6cf16da1ad45d346cf96c62d3c5c98b990d330c4c03540718f660b1403885a716720b5c61a4071858a01c4367869923a61fc43044699910e223c3e088312cc602eca79960d2c1e206c2334071964a2c9c5998b2f087a0c4c2f780708cab00dc00187b30fc60b1438083090caa17c440f86991025209e6ab85511a89207e05284930b4e4e14278481391e21014380830926662eb4409843f0be218e4a9783ad0c060eec0b08d151689204e01b8b7710262dca32acb390caa1f0444391d30c0d206eac58be69027154495a41118aa204423f8cc230aa2305a3f2c9271cb51ec64218be48ecb169cac64745858a2f5235ac44501de15443604675a53a244c67f461d858a304227ec413064213f217bc3af0c3906764898ba6825f1f0444389b7183d021e4898b3280070b1401b86750006021c60885f10c0e221c3e080d381a632c4ac38c9681a7396cb388da5026234ca043cb8f000719d409785f1087e181ca978885110e223c0b091df0f82231c4188003081e038431c83bb01a6561c32c808719b6161472d8d0e810f1c04392830919ba021c11d8d9081a7034c5b68843253a2d4a069c72501a61ad45a240038be2181c4478831110e231ca98843f058a062c01b819d29260bdc7df803705be1c940018ca085ef104c3038887118e1f042c28e5b123a0ed43b087251aa1067601b8b75169221f44218b7d0e4a0ed2097c675058a1d14097819d0c0e17ac2f782c52a1a19145ee419d910e06743e08a28825f19d41628037025e281c59b412f964a221c03188c7164e23c409782f68e8b00dc5e48beb1652532c90a83b517ea1c96478812f87f604ba33ac2c5006e1c944418607110a221c8ef87c1118e1cd43a2867517162e24a63929d17222d84372875f8e021c323a2cb71192e1cf649e96688e6300dc69e47258e4a1cc42f886990e8a2214443888f0e7a477c463883116aa2d4c94e80e1298e1cea3a2c5f10c0d1cf6443888f118e20c407088430e76531c5d5473b970a2db426e8bb28757114c1d547318e621c920cec887111e1f04418958701c228444218bfd177e06745ef4731858a1a9439e88950c0d1c9636d85f10d321b6c01b8b490f064c4c18b886c8db70b14367c03717e51a961628b388d33181c44387c10ca919d649e86508cab24f4b31464b80ae5104268463b8d2202dc10445958aca1bd2162c2c5243a1aa407a933d03fa026c22c85fd285205242ca928f08e6251c37e81a90c6749742c6862b809e04322cac89b243a0b141ce8037004619322c2c43d10f513f61d782b4858b0b1422c85fd28524cf40b882350d5253243084461806e327a162c4fd0b0a118422d86a901ea4bfc1624461a5fe01b42c2841909fa48742ca8d8d19ae346c2308db88b2b161427e86a901ea4bfc2ca82c591360b122cad2ff00da487444d85950c563334a658dda8c5717b43158cc50cea329a315d4cb1bc116566458cf70c66343a2c2cbab09fb4bfc03684fd2b0e56c43e08887140e1614409889b1bea244c6f14585a5fe01b4ac387c1105648744438a070c561aa407485951136369a27ec4fd0c76204c44d858516ae2e945d796ed173d18ee97f806d243a18ec5b48b5717062e3420b846186260ebc230463b91361612319c43b075e) (q (ReplayFast.packedGroup 6 0x62c0a84081888211e201ec4131d0100de01e8276800b05d403640038346021c00180051c7e0a0401b819d014a169c09185f11286043407492ad015e052407381b5093205842c681e90f2e1c8c3e680810d4204fa140c005050206760438cc1010e1dbc66941238e8a021e0438123000a06742d385f1000638fc05282811286043407480af01764ab4b3481490f7e54f40da4281928608fe05285a7092613c4aa284f8833b021c2f88123033a0a04a90419d8246000c01b819d047e485415a870901590ad6afc8dca847f067400180371a8a31a46ec820d056906760438123000617c401b823f05760b1444386090aa206743848c7511ae3462162c41d0f82231cb348a010ec106760918087242a1d6400180051c7e067215dc003006e0aec001890f1906083484b42bb989e35a4a3790c306220ed2091c00328a6048a15ac4292bb1048e00180051c7e0ad422687092bc24f6c0918037262a49c408642b58006001471f837c850302ec401423fa62a51147188225044e49c4260864a810f000c162803728a61c245f98bc31302021c5f24005800a336c00180050346514401b8c9f19ce56c45ac4217842e3ef415d8fb8842f45348e191908377028ca9095fb111606f2097c0a50c46250a056cd0d18d2255c6a2408786221b2a002c00328a200dc0d18005010e04bc5bd85f103862ecca8b8bab175a157c05640878006068c162803728a2021a056c87d118a1d4c7f280ac8347243c001412f8be2031440140058006514400182c5006e001404385f1033a105c09781a30c0e56c444288871bfa477c3e088c72b163ad43b08d8f123a0f3c85741a38ea617c40e18bab175a531c02c855f118a20848ef95e1175a2e140f38535174d06762f880371a9e35a45bd841f0c0e221c3e088c703a61d8405d86c710d22802097c5f11766380ca9a9586810f2fcc6148c2f167230d40988f78800b000c2148037000a17c40438473079e0f64aeb8607212e221410691df0ace31f2091cb85168a259c5b640878be2358c303888523be11cc75a83cf1a61001600182c5006e307c5f985e3089a11cc21c83cf07b2393ca378c03178626049ed8be5046244aa001c087196e0b1400280870006048ca6a819d1b55048e097808702460b140cec8830c0e221c463887d1b9104be0018123010e0b144418607110e212c431921b0176540c08e8dc31b7a157c2bb872313a656d2096c0a5028a4d8c2d38823036a05e41ee86b72cd613e471893851e29048e04380051b5504162af857710ce21344e74087820a021c00181230be25a9c2308037263a03844bc8cad19c2339c1d683bb00e230f466d80a30ed5048e00181052a06486c1478093034654c2082c0870e8902b625b887c810f001400182c5010e051409180ad020a4d8c05d812d0be204bc704412d98622f4c43e88cd109a14646104105815a048c0438003006e0414208843f0bda04bc6b482f7025a3662099c1dd07ee366438086fe825f21f4467884f0b5904161628123015a000c043814526c602ec0828c34824700146f180870822001400182c5006e17b409188eb183e353c17b8d81025b04e40a2841126c608d4049876b075a18e2091c2c5000600140438c1f087e115c2f68145082207749b183f907f6035438088f1113204042b2811b02c223cc1d6823e815b000ca6a8087815a021c2f884112626048c18b80a318f9021e002812d015a062c04385f108224c4c3038317110e231c091887d0146320a043c0871bc104b605680030be21044a81921b051e024c0914087887e17c420880872a624c4ca97863901d20c5c189816102da0eb46378d13129a360a056c2c5185e00dc1628003000a17b43038887111e231c41880ad186a0b1401b85e7086a2fcc0708843042d048e21f85ff2a6254bc31c80e902c20eb44a185ab0375041643e86cd119a213428c8c22815b21f4241869717d5021e0918071add2281a002c003108e0feca80813501c6037462185e5058a00144d78323021a024ca5a80fe800b4ef439c81048007021c002812d058a00140388087025e02b4441800301d201fc65b8e210c0e110c443963b1ad902b60438005058a220c038800301d200dc30e80d30f7e1f043e491df110e23440f68609088611140ce80ad0266153c34f419d8cea3402056c4dd1aed021e0ce800500e2021c3d980ad006e001403882c51106067404387b30fc614141408607110a221c8ef87c1118e1f843b080bb0d8e14ba140c005010e1ecc6e44087800a021c002807105023724ad88dbc810f00dc0438cb685030014398419d800a1872043c7b3010d01c65c78005800601c4002413f9996153c66a40819932153c64d407181d254c2002c071000a1d141628081018a307a002c071058a04fc5ea86db058a00dc00291d30f6220ac41787c1109e4744b318609023a02ec0ce4005800a021e372842725123cec1fb9543011a0b348919112800b001441587b0800b104c0e087c1010e4744ac38bdf185610f41898005120904fe0388003058a03dc07d8bd50e02018c0e082c50db604fc41587c12b0e30a4140843b09fa30d209fc70100c61b6c16291d301c204fc95d82818bba1f04b3180bb1806139409c947d0056172424e413fa5761f04043958708ce04fc615419d8eca1fc209cc1730271021e3e0958b2b0e30aa038c0710006) (ReplayFast.packedGroup 6 0x384004946b13824cf495289472ae2170437e925d22323ba41164059800a0ec497f800502460384084800501660162084c3eb25fe001409180e10212048c00281cb15da2ac453987e515dd072e0e8840f10f210f4091857f14d6072c34341d182462b0c5368aab0fca2b12090c23714f9042600281230ada1aa407481e10536048c2bf87890c1204244428887246a1f0446381d1024208dc473865315de2be49d88727040e2bb211bc43d066e2c8202cd5f3000a054409183f500b22ae45648af3163a2184320823680b300140a883f52be601640a885ff0b5e1d041ef82b7067a07848be91a706261b1202cc00502a20fd435480f9024615fcaf9933d02f608d4584933d02c21aa407a80e9000a101c02c888904e5101e5888547162d0fd699e831d01b627dc97b405980b2545c55b43eb800a0ec60918a92867b048c55e42d7838214c2059c5e1267a03c435485fd08b23b6c07c8f210aae02cc312407381f24a84039810a853722f458442459586153c56241cb94ee153c53c4109824629f2070c15100da2a1201ec0a5047e041a002c005000652241228003000a00f415088f101d20934710403d8006001415088f101d20a6c1229531007901be35b9596807b000c0028109048a072c2f880e1007a1b143038887118e4ec46e4403d889e0a840528139007a01ba122c003000a522400180050dba000c0028175053630d4611810918220a8407083d92b6230a42d382d7183e244c19b88f108760914601429b80060d4c0704245807a30a2037c107060a0914064403d81f602942d38139135e1264aa04005800651ac002829b00de1114070800306a60fd407080030df60014037844502120294209803d075a0cf463a8dfb062a21bc98b433d800a0cf4037429b800a0a6c1da8d3d1aae0cf6077953085370a6c084800501c2000c1a9833d1b6a372428595b11b5618046de433d82120384002800306a620e218fc6b70b0e0a6214dcd191a12042400280e100060d4c69487052b62244c68e86011a210016001946b01c20424001829b066604fc03780050bda304447186fb17860c54a49429b8536000c1ec80e1014a0cf418f8c10867b10f408480e1014a000c1a9831f184630d419b95b1122630a43008c1e866f106444395ab111d0c7e354933d021a03d406b81fc8537000c1ec8be51a12487414d4283814a250c141810c80af02942d38499104613d402b828d07b90a0e07480bb03da4d2432841c98f8e0e1a087c1fd080d038608480e1039237642108003021e05d48e98c17054251ac36e88f11b423514074843f2c2657040f641c98006043c102813c821f043c08480e1000651ac6868da10392376414185a11a890a0e0708003021207246ec946b1b42373c20984450be24a7407787cd2b16584a0e4c4332512373c2858dca821f000ca3580e1000634346d08c17087a001490e831e81c3000ca35810901c2000c087817523a60a8436e88f1027a03a40e4824d03da1b043e691df0aa220a46da8dfb0cb2209a126c443087e35da0e4c003054223c4074817523a6151419b833d110a477c91a81ed087e36d46e1853d1b550386001946b021e000c0ba8c1123a6308c2a88609111e20c4442923505421b744788bf301d20384601854507620cdc255874b183d04f621986e70f5e1f9a087c00328d6042400185ff021e0ccc09f806f000a17b45038885110e477c076813d0d6a3ad46fd85a110de0f2c6bb413d982204f461a40ed897e03b2087c10f1a12072460886b51b69072600186a9267a48741be889b112603d40fe83dd18be0c3404d81c8821f0934087881b0769043e126810f10720422087c1e3021d0936001824d05060f660028bf287634874617428385060a6c21e8109063e300c61783af0bda230218fc1090826000c1be85cb0c720eec1d78c568537042467e843b075e172c4604283821248744718c35185e17b4503871b11950936001856d021d04f621e831e81db1b9c213970308f603b409e824d0dfa245a087c003021210cc37394792e064a242df85df053602ec08785f10c0e221c3e096630ca20a0c69a410f839a043c30588870f82598c39a433d867a1822084c00302120dbe74680db02190d4e21986e7084e51e43b4870d0e2216fc33186fd0d6e04f4021956f0e2e10043bc432f84620cba084c0030212029408680df1742000c08480a5021a033406b894301d251ac2bc8ba716721aec5c74109972e000c1a98109014652b45d0410986a6000c0848ba086a7000ca35855306a60df459c8b8f06de2e9a1bec6a9267a03e40b880c92a410d4e2a9800328d62e3c5d3835316720dbeb0d850b01d2240c5b64353968a51ac5c780050a2e1aa490e83330c062db4a698b8503e70f7446441cb8796072a084c6e905c209dc3aa80df066e49d40f98109021a1404a40432f86420ec419743378dd20b8413b80df273d0b8e3a9843f0be2070c207961b2d5218241718887111e201c46388310da60cdc4bc433d8aa6237a197c4430ce10b7621f845e859b203c5c740bf81a202fa162c5f7263d0aee370851a856b062c416428182b61ffa13bc3872bf1066e0c5819a84e7005c49b420198c60802120c5f10fd1068e31a83ea829f062c0a7419d876a33ba04bc18b012d05461998240827f0ccc3d0406f866601ba091c18b04e5005e2828016810f))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee2b08906804f01b4199864c802f514400b85e728f2541c07d95f3004e01fc95594d5029e2a4c57b8adb157a2b2c1e38ae8804f005ca8380fb0bda009c0928151029e04cc3eb810503ce04b456b856115a9079e12283c3158104b60929507029e38dc391812d28f6079a0f0c6fd0e1d04b62f68ae10ac22b8a082c14f03c22b7c0ff812c804f005ca8394d70bce1b1c71b86690e4610d407d81c50bda542490d950301760b2c08e81330e86009c22981050422079c6ab8d4f0ac20ed2108c5ed1b0233f42b08d88820b36ac0828dbc83cf0d24abb8eb48267005ca81811d01f6535c90d80bb2be6179ca3c95070d8e38dc3918c1f02662f545f282c3184504ce0828c0a823f4a9435486f30b9d044639484a2802f03eca28801701ba0bac16387fb088a044408f8151073e07244bb91df105204cc3bf8d691156339a099c7fb088a0e7c4bb87cd10c6059469e8cb7053e105c09992a30b92079c22984e50ef1079e69e87fb0386060c6bb82b707be0c8473941339a7a1b14ae78dbc823f044400b80dd0645044600b82eb28a21fec07d85ff026605441cf85b302ca047c0d18907097604440e8cda10efe3762099c0fb058e17fc62191430b56241c3a091070d8a1dfc1a38dd8825b110c1e14017a8a20ae40968017073d04b6a2882b901f60b1c2f681330efe07446ec812d1c06079c3fd8561117d081e3a487b883cf01b499e8947243a05843a48d991ce2489c41941d1917e154c3bf80fb058e13ec25581d1068e1fea0e8d33d00461aa40b08e0301d21f62099d451026604b415c80fb120e07443fd8dc901f60b1c07781c309f617b43a98dbd0abe15cc4a28809118a1f5442981e70f7a35dc379820108a61dec36285bf1c96392465b412da48e25ec09641d18572153c163806d254a008c06881f5243a1aa43798cb70d8a1d046bb80e90f7a0a7c20b8f1d1e321104190882510b104cea2881d10ff60ae407d82c7061a241c0778dc91b4212ac3a588531096218c0998dbd248e546465b80bb0d9a14620e8d33d128e4a9401186a902c21d24379890701d207420ffc54f029e2bb20e8c30d03a1078657780171b4507462f681d110e21e4c3de85490956366a0e8c5ed0b3e39c42558d9e8267157c24484950a2903ee08480fa823f060c15b83df20d1042621a82b081f704243bf92ff2d9217b441e874901f61fec1cf843f029e025c7c580dd1ad2380c1c584e51b3103eea8685c90b7e171c41e87010212047c07d8133117d03ee21880a5122a250c086870d01f655a411a828f0ea205cc89f4133aa1a16fc8f8883d0e9204243bf92ff2d9217fca3687fb1bb235a425586d521ce04cc2d541cb89f615cc42489a882134bfcb6485ed107a1c04a8687490b7e172408487fb073e053c04b80dd1a7a14a4386838b0cd61b5c1338d76821354342e485bf0e025b2408f8109120d047e06e8c4301c60c8c29494b30e190426a8685bf23e220f438086eb0862171c22b96c90572153c08481452a3204b437f858f01aa3ba425241098dd610c40c596c90bfe1b1408480a5122a250c0868f9f0e1e1c348c691cb01f61484a8d88a90d6e55a411a828f22de493489f8750821316ac8834071a3be070cb208eb50ea635b43c78d7080d701ac03881090bda047c3038887118e025c5f994af13c20f9c1da87610e020486363870c823f047c0358071012e35a2084c07125fe01b2038c0590212179406e8071083601ac2f68607110e231c3b086c70a5a13fc96c935d110a477c17594510a0a048460889e10a5e3422090c5ed0c0e223c41884810f6a242c4d88c031852238c24d870104210426038841b00d617b4a938607110e231c3b086c702121c343808b3913c22db2084c059000a17fc090807100d617b4303888f1062549c5c787b513622e1421e80c316d901c608f810928a23724035811f021201641758070824303841ae410980d6549c08f8bb280e3242c61a406b821201640359225024201c402c80050bfe29f458a8541140d0486002805900d65a3c5904109800a02ce0048ada80d700140048adb000a2bdc084811f000a00242f68059081e048406e806b1596115c38080b300e22c54549843f05ee2ba44ef830b060e03a411d82fd2c2501ae02c8109023e048400280b300e22c545498b0f00d61ad41898aff0c322af2090c00514fa2c845498705140d047e02c80050f660d72084c05905d64bfc0028acb15ee001402c82810242281a070c47300e64cf44e092a5128e1abc37e9278816700145904059800a048c584805928d6514400280b302460cf4590921506322e9a059c90f00b3001445a800502462c24059870101c201642f88123000a2c840848abd0536545a084c005024602cc22b8059087e491414d86f681c3047c05980050012016409180e102121044556411f80b2001400480b3081e042621f85f1000a137415b872501d2584a059c00502462c2402c80050012048c0598109076902ce02c80050166048c59081e105360b8a059c00500b2048c0598ac910c2142c58640b381c2001400480590246047c05983b5155a07fc56740b3800a016408f85f10246103c05982f715c1047e03f835c816701642f8840f05ee0384091800501660494560850b15c504262858ad681c3001408f40b3959621d453e4059800a048c54992ff00b23f8402c80050246) (ReplayFast.packedGroup 6 0xad2003c0270efe003400b85ed059a0e7c3fd808725fe4a9403686f9120e23b402b8551000e3662013c00d002e009c060808715ed009e00b800d004e17b41cf87fb010e4bfc952806d0df2241c47680570aa235dc003c1d10576001a02bc16705a500f62af84ae804f29cc596808705020b32006c0170bda0034213802700ae10fc069803d00fe177c95594790f66018c392883d0e0202f407487490d8e07b43e687c12cc603b436a8d571a9e3a1464f40ed995a03146c040638bbe51e4955807f01da01fc0318d190bbe51e4955807f1b12334c1e38d5681db34446c08cc9078e353a031c43f0bda15842a783c319f900f600b800d004e015c069843f0bda00f439284dd107a1c04a8680e90e9216fc0f694790f9a1f04b3180ed018a018c07d87b91b0103ee21380bb018a378494486e502b614fc79d403d802e034c21f84270bda00f494486e502b63cec1fb87232a86023405d96630f7e1f0c8ef886503da047c0778def01f6355a08fcd1d076a03ee2af95be807b005c069803d097e03ec6f08d111bba1e346a740fb8bda03ec6f78d191aae157cac3813126061f0c3e0872310ca221cb81857519a61814286805c81f7153c2b086051a3a0b941da40ed99b61ee4656403d802e034c21f821102da3ad41ad87cd0f8200f46ee85531cb6373c1a98cd2807b3ad48ef88290826070c2a78de11a22580c1c280ef1a9e31b423d803d1991034e069807f0bbe4aac5c2947916f62d6436a80670e920c4c41e8b6c81a710fc5d5855f174e03b45b684dd01a620f2076c5ed0ac24a745d087cf23be1bbc9448791110a2d641fb860506260a7c07d8f0e81a71d243dc8b8480af009c006801700ae01c40ad8f3b0f6634f439191831b7901c66d580d31b7a01c468484dd107a35dc126820681a701fc2ef8d7728f2090a038c5ed0ac236d202bc017171d009e0068017004e015c038815b1e760a043d98bf30e46460c6144071802e0034013805700e2307c2f680d32a1a308c2df854f28f225cc30240d391c62f940698c2900fe177c9558c0328f22fcc2378bd481a72f942f685ff0abe034c5ea970306a61c8c076930307b1034e72d87c1110e23543024071802e0034013805725fe251c952921d0ada01b4354933d0e921bcc1ce80e902c201c46888d8106f23322038c0711bde36243c08cd280e3153c038405796724bfc90e82810ada2db45d38ba116b20e7421e83130a9e015a013c00d0182003401385df020a3042013c017001a2e3c6088395128e4a942b686a9267a009c06987490de603a40b087bf00e221ac2a78e711b4903061408c10817b150c20140718bda073a02bc5ed128e4a9403686a9267a1d2437980e902c2015c5d18b5316ce39c4292930480af4cf40b086a901d24a9437989470e92015c4198b4b17022d7c14f84fb023d015e40b88190f2621cc2dc40279b4630246578daf1a6a251c99e94590e9205842b8400d802e009c166800d0efe226c3fd843f00ae0b1c41e87010e1e1c3448387490cc21a2c36b81550cfa1c5c6cc816d1d6a1b543e687cf1ad21f043c891d11ce2047441d8ecf093e074202bc00d002e009c44d87fb087e0b34209877f00ae36642298907253a03bc3e687d123be1f043fe882903a602ec0388ce70ece1ba4170871125b2199c0fd877880e3068c2298313053e164c98282ef075a1bcc117877b0746055496c4057801a005c013889b0ff610fc16684130efe07040b68eb50f9a477c3e0882903a60e1405d8c8329e603a401e8ce70f8e015a01eceb523be20a43e887fd0fa605b421f8313053e164c1b682ef0b760dcc502400d802e0b34013800d25fe20f4380950d0ff61d24b55870f0e1a16fc2e486610d161b5c0fd8d77088605b475a80710f9a1f3c05286b70f821e443f08e71017614a401e810709ce38ec4598c58801b009c163889b0ff600343b380df0dd24b64483929d025a1f3c30081c90f2210aca3a84010ef21d2422e8d7702da39c46de400d858e005c013889b0ff6111416685ed196e4d5c14f8121120e4a743e687cf23be1f043c888850fc259c405d80c1017a047409687650c0a00346e440fb8de614dc2598776801b1f0448381c10bda1d4c07d96d3100e36f40b4816b0abe561c00694f50f1614cc38a8596825b0d1c0e84121996e0b1c00b802711361fec22282cd038205b475a87cd0f9e1f043c887e12ce202ec08e80710eca0d6c6e480fb8bda36f42af91fb29ea14cc483407182da015e0e8849f120d009e15c80570efe009c97f883d0e021fec483874900e2339c36e8d690daa04946cc4071802e0b340908e84804f005c166805708261dfc15c82c7004e1fec09688be804f17f422c8947243a009c1be81f90e92366464180e906f5015e15c8017059a17b4038805708ae20f4380950d08aa241c2e385bf0a9e13ec07d8cb70dba0a84a6086eb294603a40a4858b0b4e18140e8968b110903ee74286cd1b91015e15c82c700ae03ec3fd412d8bda158202bc0710572005c2f6806d0bfa11644a392a5243a009c199942903ee07e43a4800b0de6241c0b0817101d203d430880c90f7a052402b8855092e0742038c2b9002e0b342f685ff0bd204143fd80fb058e20f438089070a9e1814442888700e21f0472d8cb7024b067c38640fb8bda03ea082c1c70bfa11644a392a5243a07e4a948ee90c75)) (q (ReplayFast.packedGroup 6 0x5c0202bd315288a076a003c007012e015a003c057089a48dc02b9451000e2eb40409453012a398c3e1880d0f7e477c04380d30bde02cc2ff8e0901da36544e083cd0182254c30f40eda53e1e1c61780e10c51020602b8081012f001c04b80b3a9d204fa04bc0071ac50206040847300ad02560038b1a811b02dc2e9408180ae1c2402b94510666001c04683e10346270404a8387175a025c20c80b30182034c94e87cd0f82074c73180bb01022a8a069c0071be503060038c2e8167001c670409580ae001c0cd8b1a811b015ca288333000e51ac9b88bad081a023413b889b012e02cc3e687c103a602ec19180948167025c00380b317864a7463840b38666255c060929d19a5025e0038d20811b001c02b946b0666348404680bd18fa255c6704095866602f4003809512ae03046698347197d02560038bc318e20d1c633408d80ae243ca3595e128a2113400385ff0bfa251c7178105267a1aa413880f5265a3ba438b95690bd249ac0fe82270b1a013c7d78ce080af001c02b877f011a382404a815b1ac502560a78d631bc62c6c09f92ff040a54248e98ce1175a20046f9408d80ae001c1998095084e025c3d992891e760a0437795070dca0fdc3919543011a02ec6fe8c2f19c22eb4b34954903221efa04bc14f0666378c58d8097185e10fc6f985cb01662eb42b08d21027a1c9467080e91e1a396a059cdf30212535c90d861f0d8e256a04bd2ff0ada251c90e8d2119c21d246ca933d062619e204ac0570efe001c7044057800e370a020c4210ea605940e0855f025250e4b4a87bf23be21ac2b981e51cd5005e0c481b2800f001c020946f0082001ca448041002e02cc04392ff107a1c043a4870f0e1a025c34581550e9a015c5bd8bf302ca025c6988a1908861f3404a835a80af17b402b816507162e146c488ed041e154462b86b71af902ce0208007072e005c00380410e564bfc41e87490d161d4438b80ad030629f45498abd016617b457484190642110c0b694a916425a54157834320cd02b6a29870880e310940e480df0dd20b8442e92d90e2209fc2364041800e51ac00380d3002e0104043968f01da27040388102812b1f04463809480e3001c0698041015a059400b808701da17b40388b6d11da398c093820f03321efc3e18c47075a477c3dd81e9032e346407480850aa2041c68680d905761adc4b54071800e005c043968f02ca11144dc897706b62ecc5ac87cd0346218c5d38233068e2eac5cb849301f60a7c13b8b45041a0c4403840ad802e001c0698041010e5a3c07689c11672398c3e18865101a1f143f985ed11da308c2a88127083230d460b8be5046630a424980ad01f70f3405386b709e64e1414c40ad97aa0a7c61a8bc3130202b41df834b0eb60b02076c007002e034c02080872d1e03b407d810396f60ed45f9844512ee1f3446387c102ca0d6c04acc9f104e35a420e9671114a59a408e80951ab903ee02b816501f62db41698cfc81f7070c22289b912ee2e145d98b5912be1f3202bcb3900ae300a076c007002e034c0208087031617fc0368473128e4a9499e80e11dd21a4493c85c12ae216bc883822d200e0d1484540d3a64a0542020c041121e001a056cbd506222f0a020c0070082578456d800700825784587801714fa2af44e08a930386068c2ff8acb088a105c94e87cd0f82231cac396870ca2396c08e80bb1612020455383cd16422c54056847d1c621cda056c11d118e105c2ff8b21162a1d4c23e95cd0b660ce419a913c81030a7c12a820d062209dc33b807181de3c3c7ee853726fe44ba020c04101022a4c03887cd15b6070c5748acb0642110c5908abd0ea65732040c007002e251c99e806d0e9211cc0b083ad16421d4c53e8abd15960b5c5744041800e514c0698c4f000e514c020889b01a62f0c13b8017010217b46238445050603ec05640d3800e514c020889b04ee005c0409371081a11349ed8473018203b405289430646062405d87ad03a605b43df8d8926be33f2020c017000e514c239844d27b6010405e80d3025e03b40568c4701f70d1c63a40ad815a30e2076c1f1035206c43d6816d1afa33f41a38d8881a7001ca298041017a2f0c060cbd517e6255c5f240bd844a027c081408196f62e145d38b4516722db4077832e8083001ca29844d27b611cc00b85ff0bfa251c9528e2f020a1aa499e95eb265a1a4493c95690bd203d408781a1008216340278f6b042e30f203fc4450ea607040f5832b2d2901c675a8ae3253a2b02006c13109122914a2c4007802e00340038009017a01c421f80d300fe021cb3d96930f661bbc3e68c9f1272357203fc1e30012020403f82b707be060c7988ae88103002456d85ff0b5e056458a8131200d01c600485ff00e21ecc2d78159200e0ecc0408b712dae34da040c12702562e2a033ceb502da070c2078067075e0c8404040bd801a002405e88411a7902f600b800d073e021c0038165059a00244dc8199058e0adc41e87010346018e3a6802782aa1c32003c00d002e001c013800925fe018c54987b3010d009e0138017001a001c0a8806300fe177c3d982b728f2021c4088abd15961f043cc4063802e003400380630bfe16bc0ac80bd05022a4cb6b8c28817b05642ff85af00c617b40438a9316122c5456d856d02622c3c55e8e6505a1018e59c8a7d0502) (q (ReplayFast.packedGroup 6 0x10fc2298fc9053a023c0608313066a04fc3e6824301de231ca3387491f1601acb7c8f33054e1c8c725408f864a1c0411d8d1511fa0bd4184808f29090a6635b8298868b001c0438e0d00d50d0e332866b0e210cf602c8105018211dc08143378856102c78b802f01ae0cda029c05309510ceeb0f93268673053c1188280866f0fe4a03433581824a7409f4333829e4a74004432b89d60124253432189aa0bba18cc5f90c2e183a001c00317c50c360018ba885fb000c3f642f7800620d202fc00300bd01a600180688517000c14542ef800630fa172c00315210b8e001957485af000cad242d380063faa168c0030da10b360018ef6858f000c91642c3800633ea160c00313350ae60018aba856b000c64742b18006349a157c0031bd10a9e0018de68543000c2ad429b80061562141c0031a5d0a060018d7484ff000c5894277800636ea139c0031c0109c60018cde849b000c6f8424580063702121c0031c0908de0018e068467000c5f8422d8006303a113c00315e908660018da8842f000c64e421180063532107c00315b1081e0018d5a840b000c6b041ff800634ea0fcc0031acd07de0018a7a83e7000c58f41f1800633920f6c00319a107ae0018cc683d3000c65a41e7800633620f2c0031549076e0018c7a83a7000c62641d1800631120e7c003187506a60018bc08337000c62a4197800631720c8c003190105d60018b7882db000c63b416b800631aa0b4c0031bf1056e0018c7282a3000c68f414f8006341a0a4c0031aa904fe0018df6827b0f9452a88ef1ffd04ce27b84f30b465032097c6e30431031e2fc8615018e184a096c4132716510a091c2150856480c3ba903e822f10ac1eb95ad069e41fc35683290301034e2f9855f09561662043c003176101fe006805880eb10fc077929d06260a7ca33403da2aa16448bc40298382072a006c00300520ab4006805f176210dc00182ad007a045c619403d8006381402f8e0b1aca17d401e8de700ea3494380883d0e1e1c343a4868b02aa1b543a68d9680eb000c21f8e0b0ea6070418983e91b2e114c6fb929d01de16f43e687d1075a01fcae687fd07d900f6001843f03821b3472d833b00ba1efc14e8d2511e2477c4a8400d8bf201d401482ad086e045c0068c2f175a358c70481c3087e3ed4a6f8d2107a6378a006c2ad086e045c04380d30bf23ed4a6f945511c627fc01e8deb1c0600346ec403d838204fc1e9803d1bc1034e6b48fb529be33c41d08d4e810f2dec5d985f929be51544ff8ba11756021c5cb400d8abe003204ac07d182900a60148121000638142fc8e0929be51544ff8de30e8237f431481df01a63752014c003005204840918bb119c6000c04a8c3302ea48741be8d252b4a365c44981f318fd02560018e0b087e04b46928701298209f4074822f1d821f343e095871cb2345c6ff80bb023a543441e96ab0dd6171c2df87490b16163c04a85a724c2365c0cf82d8825b000c705875300ce365c096800308a6382c3bc877b1bee067c37c929d0e2207ec3e6839b0f5504b60018e0b0ea6019c6cb85c70b7e37dc94e87cd0f82561c72c8d171bfe02ec08e8003034637dc0978de7025a375c05285a7020e162c2c4937f071a1264b35927d0e0e1adc4f9412380520484099813d267a05c4354861101360064091413d827a30d47da94df13fe34a46f58dfb025a376209ecfb50bf21d4c0e09455027a30a434994df0abe307c61196bd2b7d04f62fc9455027a04fe01e8d1c827b17e4a2a861523de16a401e8de11ba604b46f7413396b211442fc9455174227fc5d3847517562e5c0ef847e825f114c37480df09ca4b643bc412d8bea4a7427d84ab0a9a03bc92a4029993e000c6b285f91ac61144a2a89ff1a9e35746a281df0912355c23a8028824714e432641218006541402f411f800632d4af18d3a8223000c39641098006375a082c0031b2d021e2af80868207000c63f40fb8006338a050c70108ae08ec1e893ab07460c1c3a782a701421a0a076c003186503860018d6481a7122486f406d800601b2060c0031a4901b63c28caa80d7000c6ff40598006371a004c0031b65001e0018e0a800b0fdc0fb4003800e000c00280088007001c0358d630006001c02c81230f66001c02c812300060a04003805900da034c199818b02b20ef420791d301c2030461440e1800e10fc31c40d380da001c0698058818304ac80940598006001c002805901821ecc58a40c1800e00140368a7d2b0e1f044438a07163501b600380592a0e000e003806d02460304175806d01c2000c1de91d30b5a001c447883106d201ac6174003800e000c0358dc281c301b406080e1186a001c175812281c301b40018dc9000e242c70440c180da038400380c1175a2444ade8c2f087a10ec69080c31b29038600380d380062e3ca938dc280db01b458d80c1800e01aa036c0070009000ea2883f1000e17fc0608947254a4bfc37e806d00060164ad389c1267a17040708ee92ae249742d7822d22a247341a290368007001cad380028183001c06080d3000e1c04a3580032a1a17ac41e874900b201ac38686e10dae19f46178b1b07163652060c0c1000e034e0358d628183001c0358c2f000e01ac5d6800700d6001430f848b163502ce34783a6812f0f8423940958642110c1c1408789120442040c40f0776) (ReplayFast.packedGroup 6 0x185432780c680bb00dc4a3845b08b20424a2b94cd2012087c3548d0d1b9e372c97680f5037e01dc9b9861509f62e5c0638dd923ee17546ea8491038200340b8810f0ea6374c29c95e90ae6330463487ef018a0bca01bc0371b42075402e8dd8806f00dc66081cb1b96305c0849451172e396c3df91df1f6a343494e8dce80bb00dc66081cb1b961b340848fb5037e343402e8b96806f07dc5cb810928d6368420981cb1b96305c0e185f903aa37647da87531a1a373c27d85f701de4a743e691df0f82231c404882923a2598c2ae811d01760d7c1fe8d7d070a31a409782070de61bf437c82c50086144438987630e4615bc6e980370baa51542e9858f03064efc05b92611f99081e0fb8b97021251ac6d08c171f6a34346e7929d0f9a1f04b3180bb23be20a4209835f1afa0e1463481d51bb21d4c2fc877b0802480c6a280671ba907dea4a810883ab541408441cba9be04220b3c167076e5ab20b1c16502c6314a0bac17507820efc0ff4175832e0ef40e9413182ea07dc107813104fd05d6186820702e906669fe968282fb17cc4a240d38ea613ec4058e4a80970c5c07d40418206041406080ed01c20cbc12140299ede040a00cc0291aba00640cc4029837e0a2a00cc0291aae2b6c6ae945116f604a40e08d6900321d743a9828b00821a4ca6695a71a9e327c27d80c503aa1efc2b98628808335742fb80410c5100666b4828b03960064349802915b6034ca2d92232d9219ecae3804b1aae33c407f92f70c5203bc7e740d396f635740698ada8033072c6b48d5d05160064a6695a71fc22b6c6a78c9f02fa0aac5bd88cf02520314a6d41cb85160a1c13d40d382b2576a014cd57051635a46ae875328a22dec069862928d617e430a8c9f0b5247bc6a28d4f0d9a00a2069c28b0bf218542d491ef1a8a15346a7401985160064a668d4e803300647f08b7b03820a2cb5181611ad218a46ab8d5d0abe35a43a9828b09f617cc43b879101a627fc6a24019851635a46ae875305de2dec2ed8e4906a245d400c8c9f0c52353c6a2861b097a355c36684ab0912153477a81ca85df07341694287839a35740ccc6c5001a066213dc1bf16f50666362828b1f6a09ec34994cd267a01a40b081990ea61ca43148b7b1aae353c2f9855f03825b94a214199976635a41de819884f70a1c394827b16410a1e5bd8adb19e20d6c6ab427b976634a41ad8dfa83b3005419b40b1885a4cf422c821f25fe55c476d91a903b202c436186a284af105420f81e8843f4cf403c86a880db01b414140fd87ae55ec41b807b2cb903e605389c30d6e042c387871101fa03e4290830082df115c0b7421389164a7207bcf9b06ba0da47cb409d8702320a016c44908e20fe4a2b83970706025ca4d838b005a175c8f782f50b8e060c294811b043d00b61c583970892025c23883fb005a029c08588af2acd00b6034838b089211c41cb8097293609541c183fb143a11cca44923b246e515c22d830501ee027408680e7005a4c8402682ef050e4964183870712aa095c7a18741069609ec16f812704261f6c3ef88050f460c6c8218e111ea509ee8448f4f099e421a12bc27b04ad0bbe086830501ee039c026893f211a0bba04ec44908e611c41fd8397012e0c141c183f928ae02744d7838d0306527a1c6c5b10c290c16182828502150e2e2248471072e025ca4d838307f2522491d838b28ae029c085810d030603dc027802b01ce046c2e391ee871711242388397012e526c1c183f928ae0e2c1c680b923de00ac2e392e6871b0e2c1cb84a50c5e18b43a8939687170e5c2248097013a18aa1c1c449247628744aa815885df25d41834257831a3d0c80282ef2001015607081f3077e040a023c0551f1e095c023438198f21ca4627417d883605f21bec37f264d0dee287889d1fea0a821bcc68d2a55049e093812b17550dce35687b6840f04a4103405580aa45820cec23103390db61e494be861310f41844369899a3e821b3c94b00750d7626c88ac86b70e0494e435389c64f021a3c34718bd0d3e1b3832507c504f60ac813c831b41347b0818d20150d2e1a590930cb642121a5c65f0cba437a029d40d06ce19ac0294153885608840a9434987820ee46bb434787820edc62b4309887e2eda17ec0f50af10bd62e193ca85a7003436242d18b863eb2012c02529cd0a762ec9374843b03d4354419380be001a0a0c0190bf6176c14781410c224a5204bca1d012d063eb1b871c82930ef40958f44824703ec10680e0822f433c7b08193201503360a4823301de0672061c123042a045ca5f80cd1cde1a12050c0750186028417e40c38dba01d41d68325286e10bc08180fb062e068c380813f248242f48598537216901d60f9818b05a20b4c1d68059077a038402f80070ea601d42158215031e40fc1708087023a0a9c8e881c1027e13ec3df82430ae6477cb3d806b052603b203ac18b05a201641de80e105a60c941d6845300ea1c040618d1529ba28f41fd8409011d01d61d6818b05a60b4402c83bd01c203ec03a80ed128e4a9423185fd064a4f0c359821d04a60a5203ac05901820c4c0c582d308a60eb416883bd01c20a7404381c100be001c20a8753066a068c09f87cd00ea1b243e0874d054e42dc72c834502aa1d1c2d9429d80b2017c00384150ea60c940c581c526ce10b40a680ed0386)))) (q (q (ReplayFast.packedGroup 6 0x5a20afc05f02be0a2c85f415b83a605ac0ad816d0322073c0ed85f30e520c020a7c14f029a0bfa0a7c17500d23f841f2814f215d05d60ba80db037e065e97f82f701a105d60348fe125fe065c05f817501a20bdc3974197a3d6176c2fd929501ea50f41fb89f704a1053e7f0814080af065c0f4814f062207fc08f90812882015ca249271287e1784131872904ed03467f08058817f581418e8e4901b603442df822b2b8e02fc4fb8288844f46bc7e18513057907de0fb90d6844746d48df83471f4507de7ad834721c907c61eb800c83c73d5c1a590d4836f0d6c7b041ab8e1e02540844195814e556a0c3c4f101ee19940fb41618216077c0b0807d012a0de492b4137869e0f9201bc137006e3d5c1a88f5e806f0ccc86d835b006d05ee837907106963d2a0b9d46d276650ec187416182c246ec7cf8347235d05860b091ab06963e520b0c35b0729054e76d957101cd05460d58778826f00dc7ad41299abe04a45be40c38202061a050c3410142436c054c33721d102861a8834921a9009e17b814f03d20c440cb40158006487402c80270152017c06180a1243a017c2298087018203b40d1800d064a0f2c215813f253a1f343e091d1023a521400a802524e5030e04382a7018203b407d83a10d9205a205cc223018100561e5845301721d3c1248621002902e6229922127ce00960cf874d064a114c0fd8ee70df20c1200ac42b07960c941be824f002a009431b82a321f6051c0a991f88143000c061807f0005009e02c80a1004d02a602c8003026e02e40068325079650dc0a380a8826f000c02c813701be1d9c374899305c24b6433981fb001a0f2c0618694826f01640018453034600341e5813727ce49cc12f9220826f018c37c83cb03461d340fd815505760d0c388852b2a6e1acc33380cf026e052c17b8103114216ac7c440638346018c93e41258d663aa2054c0a9027205cc0db4003800601d4013d2ff010e068c41e87010e9a009c02c80ed087e0544081812504b9054633782a906e61c3a025c04b0205000e03a819303e6058404381e302f6000c0708e630f7e477c0769693049a4a740a8417b844e08b40ff82f31cc5058602c848f03e6078c99e816102f603840438e63032a1f0406080851056164c29c80fa83c7078c02c829301f6021c0f981f10182021c1d082a7010e164c415831309861f0472c80bb0f5107c6247805f03e20ac4189843d1c4a04b415785cd04e50a4e02c808700be078c9ab80c10556088e18980fa83c70164060819303c61d4c02f8087038207cc076813f0486088c14985f305c20d1403582bf054d078e043841303c607cc12182410556059418a832b020604741b6409981320032063c207018d097e05195fb2a42588c057825f0d0104c63a0813102b240d21cfc6ed0a0e05da1a0d0e521ae0d0487a429b8cfe14dc14d41d582b207521cec33f20650e6e7f88fef06923fca132d491084a10041324037a1ea00dc86b43959f320cdc7cf429d89620a721c6c4df0df2252a1aed2d307190a6e1ae92c905350e3699983a6801f003c253438ba782498c085428588a60eac1d2828507c90e160c18a3d25fa23721c1ce3b0972258c91841858e46027421191d9030a5aecb1a41158afa0d8c08a8f1e87031b34153437f8b7a04fa1bec453064a3f8a1bdd1df06690da60818059069b0304082838501da567412142c7858e0162155c0ed04861e540f9425d854e595c07d424b8e2e18fa046d33d254a251c3548119011906ae313877a824702440d88614814b083469e40918122040a04dc23526c5024604883cb079e0164070800d1d1a49c41bd80fa812306c4081805f012251ac1ea927101361d041458123229d026e04883d528d6040c0d881ab0556163404d825d114e4d4c37a86890b8e4a3a04dc1ab03621634049809b014a092ca6193d7089218b422a84a50b2a228212ed27104b90aae081809128d60f54938805f06fe4f5c052837d256d02461ee836900be024c04d80a5020606940d5842b070202441558a9d2c6a0cec95b40918362040c0498369070210ac02c8015069a024408280c1062a08c48ad43818dba092a1bdc20d062e42021b4c10300b206c407d8317216d0d9e08181232101022e262808a85431314150429b898a0a6a1afc4c509190d7626284b4806f135c01b435b89aa00da1a8c4d3006d0d2e26780368693133401b4347899600da1a0c4c9006d0cde26380368667136401b432f88561af2061c3d101850cae21f96948643134c1bd418fa822063a01ac03506410a6605382988637542c1b341418316260a09ac1350281003622d800c81030c54040401d801e007214ec29d00bd01de03b805e861b095434e42f785ee0ad418a81ce82af027c00d8156860b174475c43018abe034a179d349066509be77783de830f09bc0c342ef9c8a017a16ad4a700bd0b16b6280368557032416a401b8042006c07f4287836601a415b8a5c84ff288478b427ba19a431c7ea82c1219104f612c813c840f12ac01b41f7865612a406e810c83ab1d04477809d204d072e99683e280ab0f840ac8741051601540989026825f16d43a08159051604c481a410f821e0d241a08af6821f0d1c55340f789ee03dc01b410989e6134401b40c78b3e16dc2ce40c58db21be4386405d8b66432a01bc1090bf200dc22c805d1b42) (q (ReplayFast.packedGroup 6 0x72c19e4005800a012c011807300aa4cf407c847328a64a944a386fd0b6649acab892791dd20bc4afa4023807a021c025800525fe0154449933d043e1aa401180f507be07cc2ab82990b66030a01ec04b05ae4bfc00281cd00fe0f7c449829900b9001697f803d0102001403680c102060c5402c4005807a001405e4081807a001404080bda8d601fa040c103007a0e1c034806d00960f6c1718005010e4bfc060889322aa0ce411882c3078a0a0a036c04b08960f84908403d800a034403f92ff01a2009c02582e307b645ec05e830d010201b401e935105823fb205ec0bd03a501b697f802700960014043811f00da0b0c1e2819d03a50346025844b00aa4a944a386fd267a11cc13c8097018b1aa407a933d03fa06940d08632817b012c0c98005010e10840e0875325fe073c0cd81d103ca0a7c17c40bb8d6e568416792ee816b19ac3ee40b38d724cc405940b1888a070c1f98ec0815b13b430a408f88863af202dc42700b501f60d9949f114101ae0c182e50b66412a02bd46d0c85012e4e0800901e20052012c02505dd00a62d494df00d1009637282f5097200762738710802f080400a4009801200a4025806b002e0fdc1fd842d00ae1c0422a94a3060e0c2c3858147015a562200bc00900fa012c0128055011e01aca788143003a032c0569309080a0c9c8d688a12946005c08540ad809601f4035802900aa57ec0dd80a30b5606cc7618188811f00a43af8057810e01540c9800900fa513c02580ed004a015c058800900fa513c0c9802500aa012c076805901a201d405180291a2e396408e80bb29e606240dc85ab0d6e1fd414c404b8052002401281930eb201548ec8257002a080403a804b0792023c02c80270555023e380870b133a10b40e2832508a64b3c3808455079208048ec8203011e082ca3e408f83f6511c3338136809700248ec8015040216bc03a842d064a114c01281930eb201548be804b004e1c0422a94fd070a080cb3b404b8012476400a820100ea16bc8d0842d064a00a40258199014e0c7a025d1a526ba466c28682a68053002401286c7010601f4056832523b200a400a83fb0d7e08040259367011e02d2025c055032602b400491d9002a00941008075009502b6004806b264a00940c9805501da031406985ab017a02b2069c0c5004a064c02a80d3015a03b2069c06b00fa06ea062c06b00fa0b1c05e85ab037502f603580a300fa1adc14c938502123b74a90407d80fa52dc004407d875a0024012819300aa01f4076806b07ae02b60818059011b0b3412b80fb062e090c957810480d70154035407d804a064c1d6800900aa005410083c90097016412b804b055501ae2d780da80af095c1b440299f9210b400a4009848604fc02a80ed004a03ec046802903261d6414580090eda01ac0e185f30abe034c153400980120234014807d03261d643a0828b28a2044407591808013064c3ac828b00520234a28802500aa08b413b824503d200240e182410abe034c10c80e30eda54043d2877d00ad02360c9802928a201543ac828b0e8216bc0f9808d045a09dc12281ff02ca04ac83c84ad2069023603580ed04860524070402983261d64014808d28a602b2046c193002a0232014c1930eb200a4056c28b0b5e04c2014c02908e601fa014c091004a064c3ac805505161d04062844d2bc202b405e93db0051031600a83dc80fb0244a28810d018a0f740bc807c818b064c3ac828b004a1d04048810d01ba0584065810b00aa1adc07281091dba5034761859a80fb02440c98759051600943a0810d01ba058403e81af01aa032c085945100aa0f742298225018a3dbc1c88c37135e44fc4698ec681cb02541bc937e80fb043406a810b036a0a3c03e81868123028c04840c58352070c0ad4025818a16bc02a802501b7060c172904a818b51ac1b7807f00aa009436e836f032651ac03f808701da108419a87cd0f82396468b80bb023a1a9c1b44025804a51ac02c402588b6005406d81190346116c00a80db048e04bc06281c91e160b843e382bb01ca0d540128694818b03142d781a3054e04d4a06834305b212a413387071e0d04d606281a31dae28d43d5870704cd04be06285af08a6068c22d801501b601543fb818f09760a9c51a86e3033e0604133877926360cb438385c707de03dc3908e4d050a0d641d241199d1a0432075c31702050346060837f01f502c61bd87be811b021c070805900d61c0c082405580aa02c40f9405580aa062c0468087002a03440c9408d83164cf44a3805f00aa01d404685af05161d04af691a681a3108403a80d104ee0a04b82824481a3090c082816700d502c602f85fd038e487499e86a9043e0e7c0b880f51142251c08c95291dd258bc44680eb000a07d411a828b138616ac2508222811b08ac0a681f50161015622c8077143a251c7f085fd08b2071c4e08055267a023408c889b0a3e025c4e1812e80ab17f404682751fc2270444d812f00aa11cc1cf85af09dd02367f085fd038e017c2f4808c817f0a847fa835e800b0bac002408183ca083c10682b8800b053c04085fb0bb604d48f5846901aa032c0fe8004810302fc0cb814f25fe034402f802303ea3a1c745815b02be42ec0b4838103d607b40f38217056a09c42af80810be620c44a24169855e07e413982b1046e157c040883102fa) (ReplayFast.packedGroup 6 0x3c08b828d0011003e282800f021a002406f802f051a01ac0de406180621414030402f80520a84017918a80c31e74917800f2206139c86e9553211d00c60308031023a003c04580b7011100e6875806100620474007803900d2019c04580b7a176063408b82612502429a033c00f00d2440c2738061023a1e743cd925f1122043408590bb21ba063408b90f725020a6c853910f04c2394c05b934705be0dac2e2806703de3c8402c8153055a569c3ab92df07be08548474039801e01ac19184f10cca013c060400f801e3d841a590f6801f43ac00781b721ed003e06d80dd266643749f49173001e09848ca400f80c651b4888933322e650ec83d80390fd61e8c00785811c2240e206dc0db01bb4ccc7be8f9d24c63ce4a1d946d27663d348888fa706ee0bb429d8d8902e6346206dc33321ed003e25e800f09750236039808d097a003e316800e804301b402594108027004c01082d529ae039a00fcb3917562ecc5d08b8f174e007c5d640d587160282069c331073903467ab909d04b64212066c2a11fea554a056c6692465000e0568002805300a40014025804a000a065c9ff0005031e1c68002805b00b400140c58972000a061c2f50005030618c8002817b04cc00140bb8752000a05cc95d000502c60df800281574c2c001409ba84a000a04cd3970005025e8f780028123516c001408f98ca000a046ce170005021e71c800281034dcc001407fa9be000a03ed495000501ee8f5800280eb4a4400140738b4a000a038c5a3000501b62ea800280d716a400140678bf6000a031c6150005017e309800280bb183400140598bb6000a02bc5d90005012e2eb800280830d4c04a810a807b17e4001402f800601a416886b7154e0e0cb3340278006112c2fd94292d4638e480b903d1e8e09b40c2401782820e6200acfb50005002608680df1de5001e1b28e4d0565001612c959127e9000e001946b000d000e0018059008200240178701004e030400b800528a2514c0438069007a03b44dc8014807b021c0028211050608cc06682172ac6023a004c01700060014020800900b20e241728183007a1adc9f485b300960a440bd403d805e010400180170e02009c0048059000a060c17280710e22015c01e96430b6500f6060805d020e148401e405d814e417c9e0839b20ca0b9c83140578e22001400b8027005e1c04846809f185a05fc0354009804e0024a298c4300fd0106013802f0e02005c001800500b2113404b84730122042c074804080a3113404b402f800601642268051143a00ba028c70f0c861a2c3868661002e54a4021800900be514c239946b0d720244ab4823f021500be0178472809716cc834402f800a005c0c182e50e1e0f8414886b700ae16cc0bd4027a96e001a00bc00728a2021caf081f323b20e5c060802f088a0054b4980e0802b0814109824c800f0164001c45b0006001c1b780150006001c00b80a308b60dbcafd804b01fa01fa00bc193000e3c140818415000a0d32003c017000e000c22d805f0e0215a40048015027207740a2809b07f6528a00bc007004e000c0048c43002d009e22d80030012310c00a8255058e064c002808d01d9005e22d80150e02115c0048003107a1c3c006810303e21a2c3a8814b0e2e4e84510823c800f030400181930012001c00280ed0ea603ec082813f048603bc058400788b6005400b951903ba0514065817907f201f41e89315004e0d9a001c05f000e105422d8075000a03b4001805105ba0dec41440518006030418a810300a21ab40f04051800a03b40f9824302ca000c06083150206014409f80ef00ba1c4435b85b30976081c7f785c520dd017600280ed03e659ec3e688c7000602e406084150ea6002436381810afa03843b180670e463f6c0824051800a03b40f982432cf61f3c3c8881502ca116c0608315020602e43a4805d0ee204fc06386b7014e5684363819f0302020c082871f00a202ec117826e80bb1d240f980050e1a1c3c0cf86b7020a060c2d9805105d241da001c1f3000a03b420a845b001201d4380950b107a1c3c2e385bf0bd60aac121868b02ca01740438003065601ac3a8811d0d6e1c5c2c793e50b15017641e87010e1e1a2c38686610e92090ca8585bf13f20014076800900da0174b7c806301c21b54082406d84fa530447083ef00f6414a02ec05f01f655a418b816f0ea208ec08140558e221c3c085810d012a06ac07b8edd0b4e148a025c431013101263888a2f286a4ada01ec297247a03da017c00501d9008eb2d800b809218aa002c0050016288c03a802321960e7c0058023000a288c02583e3005e0a4405382c4805f012c51183e3267a55c41cf821f00aa0b6c10e8e4708b217f408680f727d6251c146925d2c520bc40ec80e68017008c22c85fd00aa001402586a9128e4c6407a800b114203dc8f493eb0189008e10e804b000a288c2fe8459007a072c163802300aa4bfc0e382db043e42bc013842b03b20884017827f2cfa0a9405585030af500f6011800500aa391c0258215043600f410f933d02ee16cc35b80a713863bec0a9403d85fa1aa2011c45900964bfc44985fd00aa0014011817f007a16cc99693a0807b012c97f8893004605fc02a80050e6600f41eb85b2807b116402592ff112617f414a93eb14a1008e002845900964bfc44985fd1446))) (q (ReplayFast.packedGroup 6 0x7600380a70d6e002401e80ab007a004c00a805f00fe00740134025814e1adc004803d0156005427087a7003f042476e89c8803700f406383c90249001e0078009002a00f40008013004a18b435882bb0cd20d0c33686e3004e5a7c0158ee9000e0eb4000800f0012009401e80130d620aec1a186e3004e021403486df0156006c00f93570c8d00ae047809b07c659ba00dc03d0026006a013c70f021200b49568c14804b002401e801300c6003c05580150002031c1f180250df21bf43838043065200ac04d83f7004e1c64017810b0d8e020c04f81ab0a3a12a2017c001001e0f8c087932f09c600bc0808fb3219a432419090c4805f000400783e3021e09ea015c0250df21bf40218329001200f40638001001e0f8c36380830ee2092c015842b004100b60d58106805700f40a8942b1e350096000800f007a031c1f1801300c60024055801501721dec38783ff07ee1aac276829d2466582c1b0815712c6041a010c07f02421bc200ec0b524ca3b74008401b802a2eac6de8e0319b637841d08d1c801f00f405580090132243c05680750e0e5144226800100c6025ca358041143a00a4979815906863ba4084940500360274477800f207640b4819810106423eaa00dc09900ea51ac4878009007a025c9798ee9280a11cc1c887070091003e04e88ef20763f2c81982c12061002601e80010e221ac435b80c700a20022006c00d0612003a004c0090e220d5c031401995461a6c540400d82c6003c6148bd9025a2c8a004c001007a1c4435880c70d6e043c1f1801301560054006809b128e0ffc1fb8157013e006ca3180630d6e000400484e709da4c244c98a5d00d100363868711007a1ac4063801500021dc400695712676027a006c7110d5600bc38687710d6218f4972824b007a004c35b80ab002a0004031800904524aa499d815680173c1c9328ed68003032c031800b00e60004a90810d024606b4239807b00324ff4997908906ca00ac0068d3c80330064050800b021a06b4a908123000201cc012807b08e6199c3d5866300621984a9b908905a614ac11391c880334fa4016400b80c601cc0108001003a06c40d6809301460484080833b00163f14079802b0032313c8c6826b23450076031807300423e4400e93e900430084031802d811a00b2010c0a100420202017c7110e1a1ac43e5401d803a07da005c365001638d419380c8805b0d4c01b402b81a6420a013d5570229008e01185b0804b1ae499886890171008e0368080803b00940f1400f98b605945dd400b86c60d942158e34800301ac039800f003a002c015802308e600b40d680a3090a0004013918921c5009e0178689004d00be35c93270cce00c4a9b8034805b01ac016802b80e601ac01c806b01a9002e017801d00e601ac01f800b005601ac01b400b8016129a01fc02f00aa18b4017806b00e608e4050803980fe077a017c01d08e6003c039806b004600bc0d681a7014602cc33195370cce00c401a80b1001900d6362902d228a46748c3826b067e3122018c0572b5d00be035802da7d201cc011800f03c500ae0d3835d01410076039806b00fe077c0d8801c804f1d2405c401d801e0e2c0f1400f80d60cdc1ad838b001e06c47ac400f890e0074007852b01b2033c3b9939d26ba01ac1c5835b066e3d640d681a701460404450811b2c4e0fe41ff8225001a11ac0798c5f014a32da007c06b07160d4419b90e9004e01ac19b838b001e069c82381b1035a062c0158663200643b413490c6805701ac0d880a3034e1ae499880b30d1e3604015837506e245b2015d19f22c9009e035801d07160cdc28690ea804b0d6c19b8f58803b01ac1ad8337090e007408581ab27d23d6200ec06b003a0e2c1a880a8803b01ac05186610e0e4cc405c401380b2017a007c35b1eb10026007801d0052004c013800900e201ac012802b006a00b42398017218900b6085810d07ca0f8404384470e1a1c44061949108e248ec469806f018a057401680d111dd00b63a0902d2032098404e402b82160434015808708e61d04386871101860f84469826500de0314223863108e248ec04e88ef02ba40ca015c3e5002e4322012c6b70e1601040844013801201c4035810d021600a4009802d010e11cc3a095a10e22030c1f095972d0a139c13280c5088e11c491d815d00563e7c0128f948057027431880470eb600947a081270251009628680cd0b063cf2009c07100d600bc018810d00d6004c0268195002e3d52009c0310052004c52e95a10281004e018810d021602bc014807100f200ac00987411ec61b1401c8f54802700940094039877a0062018c06b2b420f92013c02700d601c4017c0b102b1009e00480271e7e408401a901d09b6139c80f90231cbe420403280bc804f002438884e7004e42c401a90b4804f3e1c7c2850d0cae00fc05f4009a176002403580710cf60564007810d046a075c08595c700fa1c3405d80ff05f60c0c08940098052003c0868009001e009c04880c32b421c4408584e704ca02bc06280e6804f003c035810b022e06341f283df071e1adc0bf870b012a042405e80df1c61002603881210e82003c035804f009a035c06c80090216045c072956707c90026038806b2b421c34388810b031a025451e8009004d003e276871080133d84875803900621e7c42f811d00c2) (q (ReplayFast.packedGroup 4 0x2401e80ab0002004c00286b10d561adc38380c707ca005c05c877b06360fdc005800d0dd257e40018fe700310036000803d0156001c0078013000a1ac406386b707ca056400d806309da060c143400b80ae016a002c001007a02ac003801302b2006c0078009002a002c008808f03060f7c15b80250076001400c82d50dca01a4477800d1fed00660c1874103aa027400c906a80231c3c37e803300121b1c041803d0026001c00780150ee2004402586e10dd21b940aa8209086e1c7c28440118016006c004803d015600540008069003a13a43358edd002212a200ec00b0002005401e80ab0012003c00380130e1e1bf40208109014e5644b4f83e50279002e38786fd007a0024055800b00b9006e003800f001200f40558015000202c4952894708b21c1c03b933b00c600a4a1482532bda0a6400b800503a9001e004803d0156000400392a5128e116409d839f0e0e02b400d80c70cd619b4084801d06ca0e4c99d401d88b202c4000804525524cea00dc01b0012001c4a392a50df23ba4010401b807a02ac0048001000e04ec4a380ad254a1c1c37e8063073e11640e3800f002a1ba42158181033e054419482cb0592014c1978109014e072a003c063001e002401e80ab002a000400386b7014e1c3c00d8025003a09bc91e908d003d) (ReplayFast.packedGroup 0 0xc03180010045000e00d8007001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35946 : (runProg 6 (evenMask 217) (s35946,get4 s35946 0) p35946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h44 h46 h60 h72 h80 h88 h103 h104 h107 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,(R (R Z7192 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4546,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1490 93),Z5253,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2443,Z5845,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z129 65),Z3741,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z129 65)⟩,⟨Z1018,Z4921,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5410,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z380 72),Z4126,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u72 Z380 72)⟩,⟨Z1193,Z5019,Z1193,Z1193⟩,⟨(R u109 Z1906 109),(R Z5534 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R Z6565 u128 128),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R Z560 u107 107),Z4343,(R Z7640 u88 88),(R Z560 u107 107)⟩,⟨Z1385,Z5129,Z1385,Z1385⟩,⟨Z2177,(R (R Z5677 u60 60) u124 124),Z2177,Z2177⟩,⟨Z3317,(R Z6817 u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R (R Z7230 u88 88) u104 104),(R u65 Z28 65)⟩,⟨Z926,Z4603,Z926,Z926⟩,⟨(R u29 Z1510 29),(R (R Z5286 u103 103) u107 107),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2495 49),Z6010,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z181,Z3811,(R (R (R Z7415 u16 16) u80 80) u104 104),Z181⟩,⟨(R u93 Z1070 93),Z4945,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,Z5441,Z1759,Z1759⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R Z6323 u16 16) u44 44) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z465,Z4195,Z7492,Z465⟩,⟨(R u29 Z1255 29),(R (R Z5054 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1967,(R (R (R Z5574 u60 60) u107 107) u124 124),Z1967,Z1967⟩,⟨(R Z2942 u125 125),(R (R Z6626 u104 104) u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z594,Z4388,(R (R Z7705 u44 44) u104 104),Z594⟩,⟨Z1407,(R (R Z5162 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2215,(R (R Z5714 u60 60) u124 124),Z2215,Z2215⟩,⟨Z3355,(R Z6863 u44 44),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R (R Z7294 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z970,(R Z4651 u107 107),Z970,Z970⟩,⟨(R u29 Z1564 29),Z5331,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z264,Z3866,(R (R (R Z7432 u16 16) u80 80) u88 88),Z264⟩,⟨Z1117,Z4967,Z1117,Z1117⟩,⟨(R Z1815 u107 107),(R (R Z5470 u60 60) u124 124),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2719 113),Z6386,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z496,Z4254,Z7517,Z496⟩,⟨Z1322,Z5081,Z1322,Z1322⟩,⟨Z1998,(R Z5609 u103 103),Z1998,Z1998⟩,⟨(R Z2995 u124 124),Z6754,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4440 u103 103),(R (R Z7781 u44 44) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1430,Z5203,Z1430,Z1430⟩,⟨(R u109 Z2314 109),(R Z5738 u107 107),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R (R Z7009 u44 44) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,Z7317,(R u1 Z92 1)⟩,⟨Z995,(R (R Z4722 u60 60) u124 124),Z995,Z995⟩,⟨Z1628,Z5371,Z1628,Z1628⟩,⟨(R u113 Z2549 113),Z6198,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z290,Z4068,(R (R Z7451 u16 16) u80 80),Z290⟩,⟨Z1149,Z4993,Z1149,Z1149⟩,⟨Z1852,(R (R (R Z5496 u60 60) u107 107) u124 124),Z1852,Z1852⟩,⟨(R u120 Z2772 120),(R (R Z6466 u44 44) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z512,Z4308,(R (R Z7577 u88 88) u128 128),Z512⟩,⟨Z1355,Z5104,Z1355,Z1355⟩,⟨(R u45 Z2095 45),(R Z5638 u107 107),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z3182 u46 46),(R (R Z6788 u16 16) u80 80),(R Z3182 u46 46),(R Z3182 u46 46)⟩⟩,⟨⟨Z722,Z4514,Z722,Z722⟩,⟨(R Z1463 u124 124),(R Z5229 u107 107),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2362 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3496,Z7085,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3555,(R (R Z7196 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4560 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5260 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R (R Z5860 u60 60) u107 107) u124 124),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨(R Z163 u8 8),Z3760,(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z163 u8 8)⟩,⟨Z1025,Z4928,Z1025,Z1025⟩,⟨Z1723,(R Z5423 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2602 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4134,(R (R (R Z7472 u16 16) u44 44) u80 80),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R Z1197 u88 88),(R (R Z5026 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1931,(R (R Z5539 u60 60) u124 124),Z1931,Z1931⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6582,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z564 u107 107),(R (R Z4358 u60 60) u124 124),(R (R (R Z7660 u44 44) u88 88) u104 104),(R Z564 u107 107)⟩,⟨Z1390,(R Z5140 u103 103),Z1390,Z1390⟩,⟨Z2184,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2184,Z2184⟩,⟨Z3321,(R (R Z6822 u44 44) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,Z7248,(R u65 Z32 65)⟩,⟨Z932,(R (R Z4612 u60 60) u124 124),Z932,Z932⟩,⟨(R u93 Z1530 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2502 49),(R (R Z6043 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z187,Z3821,(R (R Z7419 u16 16) u80 80),Z187⟩,⟨(R u93 Z1083 93),Z4950,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,(R Z5448 u107 107),Z1763,Z1763⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6334 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z472,Z4210,Z7498,Z472⟩,⟨(R u93 Z1287 93),Z5060,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1972 u104 104),(R (R Z5584 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2965,Z6654,Z2965,Z2965⟩⟩,⟨⟨Z601,(R (R Z4410 u60 60) u124 124),(R Z7733 u104 104),Z601⟩,⟨Z1411,Z5173,Z1411,Z1411⟩,⟨Z2286,Z5720,Z2286,Z2286⟩,⟨Z3375,(R (R Z6902 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,(R (R (R Z7299 u16 16) u80 80) u104 104),(R u65 Z65 65)⟩,⟨Z982,(R (R Z4663 u60 60) u124 124),Z982,Z982⟩,⟨(R u93 Z1581 93),Z5341,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6130,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3875,(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z273 u8 8)⟩,⟨Z1128,(R Z4973 u107 107),Z1128,Z1128⟩,⟨Z1821,(R (R Z5478 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2742,Z6414,Z2742,Z2742⟩⟩,⟨⟨Z500,Z4262,Z7534,Z500⟩,⟨Z1330,Z5089,Z1330,Z1330⟩,⟨Z2002,Z5618,Z2002,Z2002⟩,⟨Z2999,(R (R Z6764 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4459 u60 60) u124 124),(R Z7809 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1441,Z5209,Z1441,Z1441⟩,⟨(R u109 Z2319 109),(R (R Z5750 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3458,Z7039,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,(R Z7346 u44 44),(R u1 Z102 1)⟩,⟨Z999,Z4905,Z999,Z999⟩,⟨(R Z1632 u16 16),(R (R Z5379 u60 60) u124 124),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z4078,(R (R Z7455 u16 16) u80 80),Z300⟩,⟨Z1155,(R (R Z4999 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1859,Z5510,Z1859,Z1859⟩,⟨(R u120 Z2776 120),(R Z6486 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z525,Z4319,Z7582,Z525⟩,⟨Z1359,(R Z5109 u107 107),Z1359,Z1359⟩,⟨(R Z2133 u107 107),(R (R Z5650 u60 60) u124 124),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R (R Z3206 u125 125) u128 128),Z6795,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4522 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1471 29),Z5236,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2381,Z5809,Z2381,Z2381⟩,⟨Z3503,Z7092,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R (R Z7200 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z906,Z4584,Z906,Z906⟩,⟨(R u29 Z1502 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z5954,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z167 u8 8),Z3765,(R (R Z7407 u16 16) u80 80),(R Z167 u8 8)⟩,⟨Z1035,Z4932,Z1035,Z1035⟩,⟨Z1737,(R (R Z5428 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2612 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4146,(R (R Z7481 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1202,(R Z5034 u103 103),Z1202,Z1202⟩,⟨Z1940,(R (R Z5556 u60 60) u124 124),Z1940,Z1940⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z6599 u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z573,Z4363,(R (R Z7668 u44 44) u88 88),Z573⟩,⟨Z1395,Z5146,Z1395,Z1395⟩,⟨Z2188,Z5691,Z2188,Z2188⟩,⟨Z3333,Z6829,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,Z7262,(R u1 Z37 1)⟩,⟨Z941,(R Z4623 u103 103),Z941,Z941⟩,⟨(R u93 Z1534 93),(R Z5301 u107 107),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),Z6058,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z226 65)⟩,⟨Z1099,Z4955,Z1099,Z1099⟩,⟨Z1785,Z5457,Z1785,Z1785⟩,⟨(R u120 Z2666 120),(R (R Z6343 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z478,(R Z4224 u103 103),(R (R Z7505 u44 44) u88 88),Z478⟩,⟨Z1304,Z5064,Z1304,Z1304⟩,⟨(R Z1976 u104 104),(R (R Z5595 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2979,Z6674,Z2979,Z2979⟩⟩,⟨⟨Z611,Z4416,(R Z7748 u44 44),Z611⟩,⟨Z1415,(R (R Z5184 u60 60) u124 124),Z1415,Z1415⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z5726 u103 103) u107 107),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3412,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u65 Z69 65)⟩,⟨Z986,(R (R (R Z4682 u60 60) u107 107) u124 124),Z986,Z986⟩,⟨(R u93 Z1591 93),Z5353,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z6150,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z281,Z3879,(R (R Z7442 u16 16) u80 80),Z281⟩,⟨Z1140,Z4980,Z1140,Z1140⟩,⟨Z1828,(R Z5483 u103 103),Z1828,Z1828⟩,⟨(R Z2758 u56 56),Z6430,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z504,(R Z4282 u103 103),(R (R Z7551 u44 44) u128 128),Z504⟩,⟨Z1344,Z5093,Z1344,Z1344⟩,⟨Z2035,Z5623,Z2035,Z2035⟩,⟨(R (R Z3049 u107 107) u124 124),(R (R Z6780 u16 16) u80 80),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4469,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1447,Z5215,Z1447,Z1447⟩,⟨(R u109 Z2326 109),(R Z5766 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,(R (R Z7068 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R (R Z7370 u44 44) u104 104),(R u65 Z115 65)⟩,⟨Z1003,Z4909,Z1003,Z1003⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5391 u103 103) u107 107),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2557 113),(R Z6246 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4092 u103 103),(R (R (R Z7460 u16 16) u80 80) u128 128),(R Z323 u8 8)⟩,⟨Z1170,Z5005,Z1170,Z1170⟩,⟨(R Z1866 u104 104),(R (R Z5518 u60 60) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2785,Z6510,Z2785,Z2785⟩⟩,⟨⟨Z539,Z4328,(R Z7612 u44 44),Z539⟩,⟨Z1368,Z5116,Z1368,Z1368⟩,⟨Z2156,Z5656,Z2156,Z2156⟩,⟨(R u127 Z3255 127),(R Z6805 u128 128),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z768,(R Z4529 u107 107),Z768,Z768⟩,⟨(R u29 Z1476 29),Z5242,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),(R (R Z5823 u103 103) u107 107),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3528,(R (R Z7145 u44 44) u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z7217,(R u65 Z24 65)⟩,⟨Z922,Z4594,Z922,Z922⟩,⟨(R u29 Z1506 29),(R Z5277 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R Z5982 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z175,Z3795,(R (R (R Z7411 u16 16) u80 80) u88 88),Z175⟩,⟨(R Z1040 u88 88),Z4939,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1753,Z5434,Z1753,Z1753⟩,⟨(R u113 Z2616 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4178 u60 60) u124 124),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u65 Z447 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5042 u107 107),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z1948 u46 46),(R (R (R Z5563 u60 60) u103 103) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2927 113),(R Z6617 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4378,(R (R Z7677 u88 88) u128 128),(R (R Z588 u16 16) u44 44)⟩,⟨Z1402,Z5155,Z1402,Z1402⟩,⟨(R Z2211 u44 44),(R (R Z5705 u60 60) u124 124),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3340,Z6853,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z7278,(R u1 Z41 1)⟩,⟨Z962,(R (R (R Z4638 u60 60) u103 103) u124 124),Z962,Z962⟩,⟨Z1553,Z5317,Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6078,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3852,(R (R (R Z7428 u16 16) u80 80) u88 88),Z244⟩,⟨Z1108,(R Z4960 u107 107),Z1108,Z1108⟩,⟨Z1791,Z5462,Z1791,Z1791⟩,⟨(R Z2678 u124 124),Z6362,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z489,(R (R Z4242 u60 60) u124 124),Z7512,Z489⟩,⟨Z1315,(R (R Z5070 u60 60) u124 124),Z1315,Z1315⟩,⟨Z1984,(R Z5602 u107 107),Z1984,Z1984⟩,⟨Z2991,Z6743,Z2991,Z2991⟩⟩,⟨⟨Z615,Z4432,(R (R Z7769 u44 44) u104 104),Z615⟩,⟨Z1421,Z5196,Z1421,Z1421⟩,⟨(R u45 Z2306 45),(R Z5732 u107 107),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3433,(R Z6952 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z7310,Z88⟩,⟨Z991,(R (R Z4698 u60 60) u124 124),Z991,Z991⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5366,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2529 49),Z6178,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z286 72),Z4060,(R (R (R Z7446 u16 16) u44 44) u80 80),(R u72 Z286 72)⟩,⟨(R Z1144 u88 88),Z4986,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1837,Z5489,Z1837,Z1837⟩,⟨(R u120 Z2764 120),(R Z6450 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z508,(R (R Z4302 u60 60) u124 124),(R (R Z7570 u88 88) u104 104),Z508⟩,⟨Z1349,(R (R Z5099 u60 60) u124 124),Z1349,Z1349⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5630 u103 103),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3158,(R (R Z6784 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4502 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1456,Z5224,Z1456,Z1456⟩,⟨(R u109 Z2358 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3489,(R (R Z7080 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R Z7380 u44 44),(R u65 Z125 65)⟩,⟨Z1007,(R Z4913 u103 103),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5400 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6262 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4111 u60 60) u124 124),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u72 Z331 72)⟩,⟨Z1187,Z5010,Z1187,Z1187⟩,⟨(R Z1870 u104 104),(R Z5526 u107 107),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z6538 u104 104),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨Z546,Z4336,(R Z7634 u88 88),Z546⟩,⟨Z1381,Z5122,Z1381,Z1381⟩,⟨Z2164,Z5661,Z2164,Z2164⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6810 u104 104),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4536,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1485 93),Z5249,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z5830 u103 103),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3538,(R (R Z7188 u16 16) u80 80),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R (R Z7193 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4547,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2456 u44 44) u46 46),(R (R Z5850 u60 60) u124 124),(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩⟩,⟨⟨(R u65 Z130 65),Z3756,(R (R Z7400 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1019,Z4922,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5415 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z6295 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4128,(R (R (R Z7469 u16 16) u44 44) u80 80),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1194,(R Z5021 u103 103),Z1194,Z1194⟩,⟨(R Z1920 u103 103),Z5535,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u127 Z2828 127),(R Z6567 u128 128),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z561 u107 107),Z4350,(R (R Z7642 u88 88) u128 128),(R Z561 u107 107)⟩,⟨Z1386,(R Z5132 u107 107),Z1386,Z1386⟩,⟨Z2178,Z5678,Z2178,Z2178⟩,⟨Z3318,(R Z6818 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R Z7232 u88 88),(R u65 Z29 65)⟩,⟨Z927,Z4604,Z927,Z927⟩,⟨(R u93 Z1527 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),Z6030,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z184 72),Z3813,(R (R (R Z7416 u16 16) u44 44) u80 80),(R u72 Z184 72)⟩,⟨(R u93 Z1076 93),(R Z4946 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,Z5443,Z1760,Z1760⟩,⟨(R Z2651 u56 56),(R (R Z6326 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z466,Z4196,(R Z7494 u44 44),Z466⟩,⟨Z1278,Z5057,Z1278,Z1278⟩,⟨Z1968,(R Z5575 u107 107),Z1968,Z1968⟩,⟨Z2946,(R Z6630 u44 44),Z2946,Z2946⟩⟩,⟨⟨Z595,(R Z4390 u103 103),(R Z7709 u104 104),Z595⟩,⟨Z1408,(R Z5165 u103 103),Z1408,Z1408⟩,⟨Z2279,(R Z5717 u103 103),Z2279,Z2279⟩,⟨Z3357,(R Z6866 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z971,Z4655,Z971,Z971⟩,⟨(R u29 Z1565 29),(R Z5332 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z6114,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z265,Z3868,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z265⟩,⟨Z1119,Z4970,Z1119,Z1119⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5473 u103 103),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2720 113),Z6390,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z497,Z4256,Z7522,Z497⟩,⟨Z1323,Z5083,Z1323,Z1323⟩,⟨Z1999,Z5610,Z1999,Z1999⟩,⟨(R Z2996 u124 124),Z6755,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4447 u107 107),(R (R Z7797 u44 44) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1437 u60 60),(R (R Z5205 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2315 109),(R (R (R Z5740 u60 60) u107 107) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3454,(R Z7013 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,(R Z7325 u44 44),(R u1 Z99 1)⟩,⟨Z996,(R (R Z4723 u60 60) u124 124),Z996,Z996⟩,⟨(R Z1629 u16 16),Z5373,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2550 113),(R Z6202 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z291,Z4070,(R (R (R Z7452 u16 16) u80 80) u128 128),Z291⟩,⟨Z1151,(R Z4994 u103 103),Z1151,Z1151⟩,⟨Z1853,(R (R Z5500 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u120 Z2773 120),(R Z6470 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z518,Z4314,Z7578,Z518⟩,⟨Z1356,Z5105,Z1356,Z1356⟩,⟨(R u109 Z2115 109),(R (R (R Z5640 u60 60) u107 107) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3183 u46 46),(R (R Z6790 u16 16) u80 80),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z724,Z4518,Z724,Z724⟩,⟨(R Z1464 u124 124),Z5230,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2363 109),(R (R (R Z5804 u60 60) u107 107) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3498,Z7086,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3559,(R (R Z7197 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z883,(R (R Z4578 u60 60) u124 124),Z883,Z883⟩,⟨(R (R u93 Z1499 93) u125 125),Z5261,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R Z5866 u60 60) u124 124),(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩⟩,⟨⟨(R Z164 u8 8),Z3762,(R (R (R Z7404 u16 16) u44 44) u80 80),(R Z164 u8 8)⟩,⟨Z1029,(R Z4929 u103 103),Z1029,Z1029⟩,⟨Z1734,Z5424,Z1734,Z1734⟩,⟨(R u113 Z2603 113),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4136,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R Z1198 u88 88),Z5027,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1934,Z5540,Z1934,Z1934⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6586,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z565,(R (R Z4360 u60 60) u124 124),(R (R Z7662 u88 88) u104 104),Z565⟩,⟨Z1391,Z5141,Z1391,Z1391⟩,⟨Z2185,(R Z5685 u103 103),Z2185,Z2185⟩,⟨Z3323,(R Z6823 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7249 u104 104),(R u65 Z34 65)⟩,⟨Z933,Z4613,Z933,Z933⟩,⟨(R u93 Z1531 93),Z5296,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z6046,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3823,(R (R Z7420 u16 16) u80 80),Z191⟩,⟨Z1091,Z4952,Z1091,Z1091⟩,⟨Z1770,Z5449,Z1770,Z1770⟩,⟨(R u120 Z2660 120),(R (R Z6337 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z475,Z4211,(R Z7500 u128 128),Z475⟩,⟨(R u93 Z1292 93),Z5061,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1973 u104 104),Z5589,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2968 u60 60),Z6658,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z605,(R (R Z4411 u60 60) u124 124),Z7738,Z605⟩,⟨Z1412,(R (R Z5175 u60 60) u124 124),Z1412,Z1412⟩,⟨(R (R Z2289 u107 107) u124 124),(R (R Z5722 u60 60) u124 124),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3384,Z6914,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R (R (R Z7300 u16 16) u44 44) u80 80),(R u65 Z66 65)⟩,⟨Z983,(R (R Z4664 u60 60) u124 124),Z983,Z983⟩,⟨(R u93 Z1582 93),Z5345,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6134,Z2522,Z2522⟩⟩,⟨⟨(R u72 Z275 72),Z3876,(R (R (R Z7437 u16 16) u44 44) u80 80),(R u72 Z275 72)⟩,⟨Z1131,(R (R Z4976 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1822,Z5479,Z1822,Z1822⟩,⟨Z2751,(R Z6418 u104 104),Z2751,Z2751⟩⟩,⟨⟨Z501,Z4264,(R Z7546 u44 44),Z501⟩,⟨Z1333,Z5090,Z1333,Z1333⟩,⟨Z2003,(R Z5619 u107 107),Z2003,Z2003⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z6772 u44 44),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4460 u60 60) u124 124),(R Z7812 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,Z5210,Z1442,Z1442⟩,⟨(R u109 Z2321 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3460,Z7050,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,Z7350,(R u1 Z103 1)⟩,⟨Z1000,Z4906,Z1000,Z1000⟩,⟨(R (R Z1653 u80 80) u88 88),Z5385,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z314,Z4086,(R (R Z7456 u16 16) u80 80),Z314⟩,⟨Z1158,Z5000,Z1158,Z1158⟩,⟨Z1860,Z5512,Z1860,Z1860⟩,⟨Z2778,Z6494,Z2778,Z2778⟩⟩,⟨⟨Z530,Z4320,Z7583,Z530⟩,⟨Z1360,Z5110,Z1360,Z1360⟩,⟨Z2136,Z5653,Z2136,Z2136⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z6799 u44 44),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4523 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1472 29),Z5238,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,(R (R Z5814 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3505,Z7093,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u65 Z21 65)⟩,⟨Z907,(R Z4589 u103 103),Z907,Z907⟩,⟨(R u29 Z1503 29),Z5266,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R Z5970 u16 16) u80 80),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z172 72),Z3773,(R (R Z7408 u16 16) u80 80),(R u72 Z172 72)⟩,⟨(R Z1036 u88 88),(R (R Z4934 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1749,Z5429,Z1749,Z1749⟩,⟨(R u113 Z2613 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4155,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u65 Z440 65)⟩,⟨Z1203,Z5037,Z1203,Z1203⟩,⟨Z1943,Z5557,Z1943,Z1943⟩,⟨Z2893,(R Z6606 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z579,Z4364,(R (R (R Z7672 u44 44) u88 88) u128 128),Z579⟩,⟨Z1396,(R Z5149 u103 103),Z1396,Z1396⟩,⟨Z2205,(R Z5693 u107 107),Z2205,Z2205⟩,⟨Z3335,Z6834,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7269 u104 104),(R u1 Z38 1)⟩,⟨Z955,(R (R Z4627 u103 103) u107 107),Z955,Z955⟩,⟨(R u93 Z1535 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6062,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z227 65)⟩,⟨Z1101,Z4957,Z1101,Z1101⟩,⟨Z1787,(R Z5458 u107 107),Z1787,Z1787⟩,⟨(R u120 Z2667 120),Z6350,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z483,Z4227,(R Z7506 u88 88),Z483⟩,⟨Z1307,(R Z5065 u103 103),Z1307,Z1307⟩,⟨Z1978,Z5599,Z1978,Z1978⟩,⟨Z2982,Z6690,Z2982,Z2982⟩⟩,⟨⟨(R Z612 u80 80),Z4422,(R Z7749 u44 44),(R Z612 u80 80)⟩,⟨Z1416,(R (R Z5190 u60 60) u124 124),Z1416,Z1416⟩,⟨(R (R Z2293 u107 107) u124 124),(R Z5727 u103 103),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨Z3413,(R (R Z6935 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,Z7307,(R u65 Z70 65)⟩,⟨Z988,(R (R (R Z4683 u60 60) u107 107) u124 124),Z988,Z988⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5357 u107 107),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2526 49),Z6154,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z282,Z3881,(R (R (R Z7443 u16 16) u80 80) u128 128),Z282⟩,⟨Z1141,Z4981,Z1141,Z1141⟩,⟨Z1830,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1830,Z1830⟩,⟨(R Z2760 u56 56),Z6434,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z505,(R Z4284 u103 103),(R Z7556 u128 128),Z505⟩,⟨Z1345,(R Z5094 u103 103),Z1345,Z1345⟩,⟨Z2041,(R (R Z5626 u103 103) u107 107),Z2041,Z2041⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4470,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1450,(R Z5216 u107 107),Z1450,Z1450⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z5771 u60 60) u124 124),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3465,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R Z7373 u104 104),(R u65 Z116 65)⟩,⟨Z1004,Z4910,Z1004,Z1004⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5392 u103 103),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2558 113),Z6251,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4099 u107 107),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u104 104),(R Z325 u8 8)⟩,⟨Z1172,(R Z5006 u107 107),Z1172,Z1172⟩,⟨(R Z1867 u104 104),Z5521,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2787,Z6518,Z2787,Z2787⟩⟩,⟨⟨Z541,Z4330,Z7618,Z541⟩,⟨Z1369,Z5117,Z1369,Z1369⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5657 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u127 Z3257 127),(R Z6806 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4530 u107 107),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),(R (R (R (R Z5825 u60 60) u103 103) u107 107) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3531,(R Z7152 u44 44),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R Z7227 u88 88),(R u65 Z25 65)⟩,⟨Z923,Z4595,Z923,Z923⟩,⟨(R u29 Z1507 29),Z5278,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),Z5990,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3799,(R (R Z7412 u16 16) u80 80),(R u72 Z178 72)⟩,⟨(R Z1041 u88 88),Z4940,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1755,(R Z5435 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,(R (R Z4179 u60 60) u124 124),(R (R (R Z7488 u16 16) u80 80) u128 128),Z455⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R (R Z5044 u60 60) u107 107) u124 124),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z1949 u46 46),(R Z5566 u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u113 Z2928 113),(R Z6618 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4382,(R Z7690 u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1403,(R Z5157 u103 103),Z1403,Z1403⟩,⟨(R Z2212 u44 44),Z5708,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3351,(R (R Z6856 u44 44) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z7280,(R u1 Z42 1)⟩,⟨Z967,(R (R (R Z4639 u60 60) u103 103) u124 124),Z967,Z967⟩,⟨(R u29 Z1554 29),Z5322,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6082,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3854,(R (R (R Z7429 u16 16) u80 80) u88 88),Z247⟩,⟨Z1111,Z4961,Z1111,Z1111⟩,⟨(R (R Z1812 u103 103) u107 107),Z5464,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨(R u49 Z2682 49),Z6366,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,(R (R Z4243 u60 60) u124 124),Z7513,Z491⟩,⟨Z1316,Z5071,Z1316,Z1316⟩,⟨Z1987,Z5603,Z1987,Z1987⟩,⟨Z2992,(R (R Z6749 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z616 u80 80),Z4435,(R Z7773 u104 104),(R Z616 u80 80)⟩,⟨Z1424,Z5197,Z1424,Z1424⟩,⟨(R u45 Z2307 45),Z5733,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3434,(R Z6971 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,Z7311,(R u1 Z89 1)⟩,⟨Z992,(R (R Z4699 u60 60) u124 124),Z992,Z992⟩,⟨Z1606,(R Z5367 u107 107),Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z6182,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z287 72),Z4062,(R (R Z7447 u16 16) u80 80),(R u72 Z287 72)⟩,⟨(R Z1145 u88 88),(R (R Z4988 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1846,(R (R Z5491 u60 60) u124 124),Z1846,Z1846⟩,⟨Z2768,(R Z6454 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z509,(R (R Z4303 u60 60) u124 124),(R (R Z7571 u44 44) u88 88),Z509⟩,⟨Z1351,Z5100,Z1351,Z1351⟩,⟨(R (R Z2056 u8 8) u56 56),Z5633,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3169,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3169,Z3169⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4503 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1460,Z5226,Z1460,Z1460⟩,⟨(R u109 Z2359 109),(R Z5789 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3491,Z7082,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7383,(R u65 Z126 65)⟩,⟨Z1008,Z4916,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5403 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6270,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4112 u60 60) u124 124),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u72 Z332 72)⟩,⟨Z1190,(R Z5013 u103 103),Z1190,Z1190⟩,⟨(R u45 Z1873 45),Z5527,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2817 120),Z6546,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z550,(R Z4338 u103 103),(R (R Z7635 u88 88) u104 104),Z550⟩,⟨Z1382,(R (R Z5124 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2165,(R Z5664 u103 103),Z2165,Z2165⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z6811 u44 44),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4542 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),(R Z5250 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3539,(R (R Z7189 u16 16) u80 80),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4556,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1493 93),Z5256,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z5854 u60 60) u107 107) u124 124),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩⟩,⟨⟨Z141,Z3758,(R (R Z7401 u16 16) u80 80),Z141⟩,⟨Z1023,Z4924,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5418,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4130,(R (R (R Z7470 u16 16) u44 44) u80 80),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R Z1195 u88 88),Z5022,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1924,(R Z5536 u107 107),Z1924,Z1924⟩,⟨(R u127 Z2831 127),(R Z6570 u104 104),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z562 u107 107),Z4351,(R (R Z7645 u44 44) u88 88),(R Z562 u107 107)⟩,⟨Z1388,(R (R Z5135 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2182,(R (R Z5681 u103 103) u107 107),Z2182,Z2182⟩,⟨Z3319,(R Z6819 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R Z7240 u104 104),(R u65 Z30 65)⟩,⟨Z930,(R (R Z4610 u60 60) u124 124),Z930,Z930⟩,⟨(R u93 Z1528 93),(R Z5290 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2498 49),Z6034,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3816,(R (R Z7417 u16 16) u80 80),(R u72 Z185 72)⟩,⟨(R u93 Z1077 93),Z4947,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,(R Z5446 u103 103),Z1761,Z1761⟩,⟨(R Z2652 u60 60),(R (R Z6330 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z470,Z4198,Z7495,Z470⟩,⟨(R u93 Z1281 93),Z5058,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,(R (R Z5578 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2952,(R (R Z6649 u44 44) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z599,(R Z4392 u103 103),(R Z7713 u44 44),Z599⟩,⟨Z1409,(R (R Z5166 u103 103) u107 107),Z1409,Z1409⟩,⟨Z2281,Z5718,Z2281,Z2281⟩,⟨Z3359,(R Z6873 u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R (R Z7296 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z979,Z4656,Z979,Z979⟩,⟨(R u29 Z1567 29),Z5335,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z6118,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3873,(R (R Z7434 u16 16) u80 80),Z267⟩,⟨Z1120,(R Z4971 u103 103),Z1120,Z1120⟩,⟨Z1818,Z5474,Z1818,Z1818⟩,⟨(R Z2731 u125 125),(R Z6402 u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z498,Z4258,Z7528,Z498⟩,⟨Z1327,(R (R Z5085 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2000,(R (R Z5614 u60 60) u124 124),Z2000,Z2000⟩,⟨Z2997,(R Z6756 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4451,(R (R Z7798 u44 44) u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1439 u60 60),Z5206,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2317 109),(R Z5741 u107 107),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,(R Z7017 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R (R Z7336 u44 44) u88 88),(R u1 Z100 1)⟩,⟨Z997,(R (R Z4724 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1630 u16 16),(R Z5374 u103 103),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2551 113),(R Z6207 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,Z4074,(R (R (R Z7453 u16 16) u80 80) u104 104),Z293⟩,⟨Z1153,Z4995,Z1153,Z1153⟩,⟨Z1854,Z5501,Z1854,Z1854⟩,⟨(R u120 Z2774 120),(R Z6474 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z519,Z4316,Z7579,Z519⟩,⟨Z1357,Z5106,Z1357,Z1357⟩,⟨(R u109 Z2116 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3203,(R (R Z6791 u16 16) u80 80),Z3203,Z3203⟩⟩,⟨⟨Z741,Z4519,Z741,Z741⟩,⟨(R Z1465 u124 124),(R (R Z5232 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2364 109),(R Z5805 u107 107),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3500,Z7089,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R Z7198 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z894,(R (R Z4579 u60 60) u124 124),Z894,Z894⟩,⟨Z1500,(R Z5262 u107 107),Z1500,Z1500⟩,⟨(R (R Z2482 u104 104) u128 128),Z5899,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z165,Z3763,(R (R Z7405 u16 16) u80 80),Z165⟩,⟨Z1030,Z4930,Z1030,Z1030⟩,⟨Z1735,(R Z5425 u107 107),Z1735,Z1735⟩,⟨(R u113 Z2604 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4137,(R (R Z7477 u16 16) u80 80),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R Z1199 u88 88),(R (R Z5030 u103 103) u107 107),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1936,(R (R Z5548 u60 60) u124 124),Z1936,Z1936⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z6590,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z567,Z4361,(R (R Z7664 u88 88) u104 104),Z567⟩,⟨Z1393,(R Z5142 u107 107),Z1393,Z1393⟩,⟨Z2186,(R Z5687 u107 107),Z2186,Z2186⟩,⟨Z3325,(R Z6826 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z7254,Z35⟩,⟨Z934,Z4615,Z934,Z934⟩,⟨(R u93 Z1532 93),(R Z5298 u107 107),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z6050,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3824,(R (R Z7421 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1095,Z4953,Z1095,Z1095⟩,⟨Z1782,(R (R Z5451 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u120 Z2661 120),(R (R Z6341 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z476,Z4219,(R Z7501 u88 88),Z476⟩,⟨(R u93 Z1293 93),Z5062,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1974 u104 104),(R Z5590 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2970 u60 60),Z6662,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z606,(R (R Z4412 u60 60) u124 124),(R (R Z7741 u44 44) u104 104),Z606⟩,⟨Z1413,(R (R (R Z5180 u60 60) u107 107) u124 124),Z1413,Z1413⟩,⟨(R Z2290 u107 107),Z5723,(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3385,Z6918,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R (R Z7302 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z984,Z4667,Z984,Z984⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5347,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2523 49),(R Z6138 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3877,(R (R Z7438 u16 16) u80 80),(R u72 Z276 72)⟩,⟨Z1138,Z4977,Z1138,Z1138⟩,⟨Z1824,(R Z5481 u103 103),Z1824,Z1824⟩,⟨Z2754,(R Z6422 u44 44),Z2754,Z2754⟩⟩,⟨⟨Z502,Z4276,(R Z7547 u44 44),Z502⟩,⟨Z1335,Z5091,Z1335,Z1335⟩,⟨Z2031,Z5620,Z2031,Z2031⟩,⟨(R u127 Z3038 127),Z6774,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z671,Z4462,(R (R Z7831 u44 44) u128 128),Z671⟩,⟨Z1444,Z5211,Z1444,Z1444⟩,⟨(R u109 Z2322 109),(R (R Z5762 u103 103) u107 107),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3462,Z7054,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R Z7355 u44 44),(R u1 Z104 1)⟩,⟨Z1001,Z4907,Z1001,Z1001⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5387 u60 60) u124 124),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2555 113),Z6238,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z317,Z4088,(R (R Z7458 u16 16) u80 80),Z317⟩,⟨Z1167,Z5003,Z1167,Z1167⟩,⟨Z1864,(R Z5513 u103 103),Z1864,Z1864⟩,⟨Z2779,Z6498,Z2779,Z2779⟩⟩,⟨⟨Z531,Z4326,Z7603,Z531⟩,⟨Z1362,(R (R Z5112 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2144,Z5654,Z2144,Z2144⟩,⟨(R (R Z3208 u125 125) u128 128),Z6801,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4526,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5239 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),(R Z5818 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3506,(R Z7107 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z7208 u44 44),(R u65 Z22 65)⟩,⟨Z920,(R Z4590 u103 103),Z920,Z920⟩,⟨(R u29 Z1504 29),(R Z5269 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z5974,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z173 72),Z3793,(R (R Z7409 u16 16) u80 80),(R u72 Z173 72)⟩,⟨(R Z1037 u88 88),Z4935,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1750,Z5431,Z1750,Z1750⟩,⟨(R u113 Z2614 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4159 u103 103),(R (R Z7484 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1206,(R (R Z5039 u60 60) u124 124),Z1206,Z1206⟩,⟨(R Z1945 u46 46),(R Z5559 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u49 Z2908 49),(R Z6610 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z586 u16 16),Z4372,(R Z7673 u88 88),(R Z586 u16 16)⟩,⟨Z1400,Z5150,Z1400,Z1400⟩,⟨Z2209,(R (R (R Z5695 u60 60) u107 107) u124 124),Z2209,Z2209⟩,⟨Z3337,Z6845,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R Z7275 u44 44),(R u1 Z39 1)⟩,⟨Z959,(R (R Z4628 u103 103) u107 107),Z959,Z959⟩,⟨(R u93 Z1536 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6066,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z1105,(R Z4958 u103 103),Z1105,Z1105⟩,⟨Z1788,Z5459,Z1788,Z1788⟩,⟨Z2670,(R Z6354 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z486,(R Z4231 u107 107),(R Z7509 u88 88),Z486⟩,⟨Z1310,Z5066,Z1310,Z1310⟩,⟨Z1981,(R Z5600 u103 103),Z1981,Z1981⟩,⟨Z2989,Z6694,Z2989,Z2989⟩⟩,⟨⟨(R Z613 u80 80),Z4426,(R Z7751 u44 44),(R Z613 u80 80)⟩,⟨Z1418,Z5193,Z1418,Z1418⟩,⟨(R Z2294 u124 124),(R (R (R Z5729 u60 60) u103 103) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3417,(R (R Z6941 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,(R Z7308 u88 88),(R u65 Z71 65)⟩,⟨Z989,(R (R (R Z4684 u60 60) u107 107) u124 124),Z989,Z989⟩,⟨(R u93 Z1593 93),Z5358,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),Z6170,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z284 72),Z4050,(R (R Z7444 u16 16) u80 80),(R u72 Z284 72)⟩,⟨(R Z1142 u88 88),Z4982,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1831,(R Z5486 u103 103),Z1831,Z1831⟩,⟨(R u120 Z2762 120),Z6438,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z506,Z4288,(R Z7567 u88 88),Z506⟩,⟨Z1347,Z5095,Z1347,Z1347⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5627 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6782 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z696 u46 46),Z4487,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1451,(R (R Z5219 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u109 Z2356 109),(R (R (R Z5776 u60 60) u107 107) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3467,(R (R Z7071 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R (R Z7376 u104 104) u128 128),(R u65 Z117 65)⟩,⟨Z1005,Z4911,Z1005,Z1005⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z5394 u60 60) u103 103) u124 124),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2575,Z6254,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4109 u60 60) u124 124),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u72 Z328 72)⟩,⟨Z1174,Z5007,Z1174,Z1174⟩,⟨Z1868,(R Z5524 u103 103),Z1868,Z1868⟩,⟨(R Z2810 u56 56),Z6533,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z543,Z4332,(R Z7622 u128 128),Z543⟩,⟨Z1370,Z5118,Z1370,Z1370⟩,⟨(R (R Z2158 u44 44) u46 46),Z5658,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6807,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4534,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1483 29),Z5245,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R (R Z5826 u103 103) u107 107),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3533,Z7174,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3585,(R Z7228 u88 88),(R u65 Z26 65)⟩,⟨Z924,Z4596,Z924,Z924⟩,⟨(R u29 Z1508 29),(R Z5279 u107 107),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),Z5995,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3800,(R (R Z7413 u16 16) u80 80),(R u72 Z179 72)⟩,⟨Z1042,Z4942,Z1042,Z1042⟩,⟨Z1756,Z5438,Z1756,Z1756⟩,⟨Z2628,(R (R (R Z6321 u16 16) u44 44) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z459,(R (R Z4180 u60 60) u124 124),(R Z7489 u88 88),Z459⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5045 u107 107),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z1956,(R (R Z5569 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2933 113),(R Z6619 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4384,Z7694,(R (R Z591 u16 16) u44 44)⟩,⟨Z1404,Z5158,Z1404,Z1404⟩,⟨(R Z2213 u44 44),(R Z5709 u103 103),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3352,(R Z6858 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7284,(R u1 Z43 1)⟩,⟨Z968,(R (R (R Z4640 u60 60) u103 103) u124 124),Z968,Z968⟩,⟨(R u29 Z1555 29),(R (R Z5324 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z6086,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,Z3857,(R (R (R Z7430 u16 16) u80 80) u88 88),Z255⟩,⟨Z1114,(R (R Z4963 u60 60) u124 124),Z1114,Z1114⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5465 u103 103),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u113 Z2708 113),Z6378,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z492,(R (R Z4244 u60 60) u124 124),(R Z7515 u44 44),Z492⟩,⟨Z1317,Z5075,Z1317,Z1317⟩,⟨Z1990,(R (R Z5605 u60 60) u124 124),Z1990,Z1990⟩,⟨(R Z2993 u124 124),Z6750,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4436,(R Z7776 u44 44),(R Z617 u80 80)⟩,⟨Z1425,Z5198,Z1425,Z1425⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z5735 u60 60) u124 124),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3439,(R (R Z6975 u44 44) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,Z7314,(R u1 Z90 1)⟩,⟨Z993,(R (R Z4700 u60 60) u124 124),Z993,Z993⟩,⟨Z1624,Z5368,Z1624,Z1624⟩,⟨(R u49 Z2531 49),(R Z6186 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4064,(R (R Z7448 u16 16) u80 80),(R u72 Z288 72)⟩,⟨(R Z1147 u88 88),Z4989,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1847,Z5492,Z1847,Z1847⟩,⟨Z2770,(R Z6458 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z510,(R (R Z4304 u60 60) u124 124),(R Z7572 u88 88),Z510⟩,⟨Z1353,Z5102,Z1353,Z1353⟩,⟨Z2083,(R (R Z5635 u60 60) u124 124),Z2083,Z2083⟩,⟨Z3171,(R (R (R Z6786 u16 16) u44 44) u80 80),Z3171,Z3171⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4504 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1461 u124 124),(R Z5227 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2360 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3493,(R Z7083 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R Z7394 u128 128),(R u65 Z127 65)⟩,⟨Z1009,(R (R Z4918 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5405 u60 60) u107 107) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z6278,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z334 72),Z4114,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u72 Z334 72)⟩,⟨Z1191,Z5014,Z1191,Z1191⟩,⟨(R u45 Z1885 45),(R (R Z5529 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6550,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨Z555,(R Z4339 u103 103),(R (R Z7636 u44 44) u88 88),Z555⟩,⟨Z1383,Z5125,Z1383,Z1383⟩,⟨Z2174,(R (R Z5669 u60 60) u124 124),Z2174,Z2174⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6813,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4543 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),Z5251,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R (R Z5840 u60 60) u107 107) u124 124),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3540,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3553,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4558 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1494 93),Z5259,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),(R Z5855 u107 107),(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩⟩,⟨⟨(R Z162 u8 8),Z3759,(R (R Z7402 u16 16) u80 80),(R Z162 u8 8)⟩,⟨Z1024,Z4926,Z1024,Z1024⟩,⟨Z1712,Z5419,Z1712,Z1712⟩,⟨(R u49 Z2591 49),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4132,(R (R (R Z7471 u16 16) u44 44) u80 80),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1196 u88 88),(R Z5023 u107 107),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1925,Z5537,Z1925,Z1925⟩,⟨(R u120 Z2867 120),Z6578,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z563 u107 107),(R (R Z4357 u60 60) u124 124),(R Z7649 u88 88),(R Z563 u107 107)⟩,⟨Z1389,Z5136,Z1389,Z1389⟩,⟨Z2183,(R Z5682 u103 103),Z2183,Z2183⟩,⟨Z3320,(R (R Z6821 u88 88) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,Z7245,(R u65 Z31 65)⟩,⟨Z931,(R (R Z4611 u60 60) u124 124),Z931,Z931⟩,⟨(R u93 Z1529 93),Z5293,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2499 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 Z186 72),Z3818,(R (R Z7418 u16 16) u80 80),(R u72 Z186 72)⟩,⟨(R u93 Z1082 93),(R (R Z4949 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,Z5447,Z1762,Z1762⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z6331 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z471,Z4203,Z7496,Z471⟩,⟨(R u93 Z1286 93),Z5059,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1971 u104 104),Z5579,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2953,(R (R Z6651 u44 44) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z600,Z4403,(R Z7715 u44 44),Z600⟩,⟨Z1410,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1410,Z1410⟩,⟨Z2283,(R Z5719 u107 107),Z2283,Z2283⟩,⟨Z3373,Z6874,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R (R Z7298 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z980,(R (R Z4662 u60 60) u124 124),Z980,Z980⟩,⟨(R u93 Z1580 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2520 113),(R Z6122 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3874,(R (R Z7435 u16 16) u80 80),(R Z270 u8 8)⟩,⟨Z1127,Z4972,Z1127,Z1127⟩,⟨Z1819,Z5476,Z1819,Z1819⟩,⟨Z2734,Z6410,Z2734,Z2734⟩⟩,⟨⟨Z499,Z4260,Z7533,Z499⟩,⟨Z1328,Z5088,Z1328,Z1328⟩,⟨Z2001,(R Z5617 u103 103),Z2001,Z2001⟩,⟨(R Z2998 u124 124),Z6759,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4458 u60 60) u124 124),(R (R (R Z7802 u44 44) u104 104) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,Z5208,Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3456,(R (R Z7038 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,(R Z7340 u88 88),(R u1 Z101 1)⟩,⟨Z998,Z4904,Z998,Z998⟩,⟨(R Z1631 u16 16),(R Z5376 u107 107),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2552 113),Z6210,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z298,Z4077,(R (R (R Z7454 u16 16) u44 44) u80 80),Z298⟩,⟨Z1154,Z4997,Z1154,Z1154⟩,⟨Z1858,(R (R Z5506 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u120 Z2775 120),(R Z6478 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z522,Z4318,(R Z7581 u44 44),Z522⟩,⟨Z1358,(R Z5107 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z5645,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z6794 u88 88),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4521 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1468 29),Z5233,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2365 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3501,Z7091,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R (R Z7199 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z905,(R (R Z4580 u60 60) u124 124),Z905,Z905⟩,⟨(R u29 Z1501 29),Z5263,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5935,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R Z166 u8 8),Z3764,(R (R Z7406 u16 16) u80 80),(R Z166 u8 8)⟩,⟨Z1031,(R Z4931 u107 107),Z1031,Z1031⟩,⟨Z1736,Z5426,Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4140,(R (R Z7479 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1200,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1200,Z1200⟩,⟨Z1937,Z5552,Z1937,Z1937⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),Z6594,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z568,Z4362,(R (R Z7667 u44 44) u88 88),Z568⟩,⟨Z1394,(R (R Z5145 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2187,(R (R Z5690 u60 60) u124 124),Z2187,Z2187⟩,⟨Z3328,(R (R Z6828 u88 88) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R Z7257 u104 104),(R u1 Z36 1)⟩,⟨Z936,Z4616,Z936,Z936⟩,⟨(R u93 Z1533 93),(R (R (R Z5300 u60 60) u107 107) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z6054 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3825,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z221 65)⟩,⟨Z1098,Z4954,Z1098,Z1098⟩,⟨Z1783,(R Z5456 u103 103),Z1783,Z1783⟩,⟨Z2664,(R (R Z6342 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z477,(R Z4223 u103 103),(R Z7503 u88 88),Z477⟩,⟨(R u93 Z1299 93),Z5063,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1975,Z5593,Z1975,Z1975⟩,⟨Z2978,Z6666,Z2978,Z2978⟩⟩,⟨⟨Z607,Z4414,(R Z7745 u104 104),Z607⟩,⟨Z1414,(R Z5181 u107 107),Z1414,Z1414⟩,⟨(R (R Z2291 u107 107) u124 124),(R Z5725 u103 103),(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨Z3390,(R (R Z6932 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R (R Z7305 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z985,Z4668,Z985,Z985⟩,⟨(R u93 Z1590 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6146,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3878,(R (R Z7439 u16 16) u80 80),(R u72 Z277 72)⟩,⟨Z1139,Z4979,Z1139,Z1139⟩,⟨Z1825,(R (R Z5482 u103 103) u107 107),Z1825,Z1825⟩,⟨(R Z2757 u56 56),Z6426,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z503,Z4280,(R Z7549 u44 44),Z503⟩,⟨Z1342,Z5092,Z1342,Z1342⟩,⟨Z2032,(R (R Z5622 u60 60) u124 124),Z2032,Z2032⟩,⟨(R u127 Z3043 127),(R (R Z6779 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4463,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1445,(R Z5214 u103 103),Z1445,Z1445⟩,⟨(R u109 Z2324 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3463,(R Z7067 u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z113,Z3719,(R Z7363 u44 44),Z113⟩,⟨Z1002,Z4908,Z1002,Z1002⟩,⟨(R (R Z1655 u80 80) u128 128),Z5388,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2556 113),Z6242,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,(R Z4091 u103 103),(R (R Z7459 u16 16) u80 80),Z320⟩,⟨Z1169,(R Z5004 u103 103),Z1169,Z1169⟩,⟨(R Z1865 u104 104),Z5516,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2780,(R Z6502 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z536,Z4327,(R Z7609 u104 104),Z536⟩,⟨Z1363,Z5113,Z1363,Z1363⟩,⟨Z2146,(R Z5655 u103 103),Z2146,Z2146⟩,⟨(R Z3209 u125 125),Z6803,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z767,Z4527,Z767,Z767⟩,⟨(R u29 Z1475 29),(R Z5241 u107 107),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2384 45),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3527,(R Z7138 u44 44),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,Z7210,(R u65 Z23 65)⟩,⟨Z921,(R Z4591 u103 103),Z921,Z921⟩,⟨(R u29 Z1505 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z5978,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z174 72),Z3794,(R (R (R Z7410 u16 16) u80 80) u128 128),(R u72 Z174 72)⟩,⟨(R Z1038 u88 88),Z4937,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1751,Z5432,Z1751,Z1751⟩,⟨(R u113 Z2615 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4167 u107 107),(R (R Z7486 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1212,Z5040,Z1212,Z1212⟩,⟨(R Z1946 u46 46),(R (R Z5560 u103 103) u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2921 113),(R Z6614 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4374,(R Z7675 u88 88),(R (R Z587 u16 16) u44 44)⟩,⟨Z1401,(R (R Z5154 u60 60) u124 124),Z1401,Z1401⟩,⟨(R Z2210 u44 44),(R (R Z5699 u60 60) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3339,(R Z6849 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R (R Z7277 u44 44) u128 128),(R u1 Z40 1)⟩,⟨Z960,(R Z4631 u103 103),Z960,Z960⟩,⟨Z1552,Z5313,Z1552,Z1552⟩,⟨(R u113 Z2512 113),(R Z6070 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u65 Z233 65)⟩,⟨Z1107,Z4959,Z1107,Z1107⟩,⟨Z1789,(R (R Z5461 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u120 Z2673 120),Z6358,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z488,Z4235,(R (R Z7511 u88 88) u128 128),Z488⟩,⟨Z1311,(R Z5067 u107 107),Z1311,Z1311⟩,⟨Z1983,Z5601,Z1983,Z1983⟩,⟨Z2990,(R Z6707 u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z614 u80 80),Z4427,(R (R Z7753 u44 44) u128 128),(R Z614 u80 80)⟩,⟨Z1419,Z5194,Z1419,Z1419⟩,⟨(R u45 Z2302 45),(R Z5730 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3427,(R (R Z6944 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z87,Z3684,Z7309,Z87⟩,⟨Z990,(R Z4687 u107 107),Z990,Z990⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5360 u60 60) u124 124),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2528 49),(R (R Z6173 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z285 72),Z4058,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u72 Z285 72)⟩,⟨(R Z1143 u88 88),(R Z4983 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1834,(R Z5488 u107 107),Z1834,Z1834⟩,⟨(R u120 Z2763 120),Z6442,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z507,(R Z4292 u107 107),(R Z7568 u88 88),Z507⟩,⟨Z1348,(R Z5096 u107 107),Z1348,Z1348⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R (R Z5629 u60 60) u103 103) u124 124),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6783 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z714,Z4495,Z714,Z714⟩,⟨Z1453,Z5220,Z1453,Z1453⟩,⟨(R u109 Z2357 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3488,(R (R Z7072 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R Z7379 u44 44),(R u65 Z118 65)⟩,⟨Z1006,Z4912,Z1006,Z1006⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5398,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),Z6258,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4110 u60 60) u124 124),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u72 Z329 72)⟩,⟨Z1186,(R (R Z5009 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z1869 u104 104),Z5525,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2812 u56 56) u63 63),Z6534,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨Z544,Z4334,(R Z7633 u88 88),Z544⟩,⟨Z1380,(R Z5119 u103 103),Z1380,Z1380⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5660 u60 60) u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6808,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4535,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1484 93),Z5247,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2397 45),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3536,Z7177,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7229 u88 88),(R u65 Z27 65)⟩,⟨Z925,(R Z4599 u107 107),Z925,Z925⟩,⟨(R u29 Z1509 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),(R Z5998 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3810,(R (R Z7414 u16 16) u80 80),(R u72 Z180 72)⟩,⟨(R u29 Z1044 29),Z4943,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1757,(R (R Z5440 u60 60) u124 124),Z1757,Z1757⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z6322 u16 16) u44 44) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z460,Z4192,Z7490,Z460⟩,⟨Z1254,(R (R Z5048 u60 60) u124 124),Z1254,Z1254⟩,⟨Z1957,(R Z5572 u107 107),Z1957,Z1957⟩,⟨(R u113 Z2934 113),(R Z6622 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,Z4386,Z7703,Z593⟩,⟨Z1406,(R Z5159 u107 107),Z1406,Z1406⟩,⟨(R Z2214 u44 44),Z5710,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3353,(R Z6860 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R (R Z7293 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z969,(R Z4643 u103 103),Z969,Z969⟩,⟨(R u29 Z1556 29),Z5330,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),Z6106,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,Z3861,(R (R (R Z7431 u16 16) u80 80) u88 88),Z256⟩,⟨Z1116,Z4964,Z1116,Z1116⟩,⟨(R Z1814 u103 103),(R Z5467 u107 107),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),Z6382,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,Z4247,Z7516,Z495⟩,⟨Z1321,Z5077,Z1321,Z1321⟩,⟨Z1996,Z5606,Z1996,Z1996⟩,⟨(R Z2994 u124 124),(R Z6752 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z618,(R Z4439 u103 103),(R Z7779 u44 44),Z618⟩,⟨Z1427,Z5201,Z1427,Z1427⟩,⟨(R u109 Z2313 109),Z5736,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,(R Z6994 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,Z7316,(R u1 Z91 1)⟩,⟨Z994,Z4703,Z994,Z994⟩,⟨(R Z1627 u16 16),(R (R Z5370 u60 60) u124 124),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2532 49),Z6194,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z289 72),Z4066,(R (R Z7450 u16 16) u80 80),(R u72 Z289 72)⟩,⟨Z1148,Z4991,Z1148,Z1148⟩,⟨Z1848,(R Z5494 u107 107),Z1848,Z1848⟩,⟨(R u120 Z2771 120),(R (R Z6462 u88 88) u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z511,Z4306,(R Z7575 u88 88),Z511⟩,⟨Z1354,Z5103,Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z5636,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3181 u46 46),(R (R Z6787 u16 16) u80 80),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨(R Z721 u80 80),Z4507,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1462 u124 124),Z5228,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2361 109),Z5797,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3495,Z7084,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R (R Z7398 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1017,Z4919,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5409 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6282,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4115,(R (R (R (R Z7467 u16 16) u80 80) u104 104) u128 128),(R Z352 u103 103)⟩,⟨Z1192,(R (R Z5018 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u109 Z1905 109),Z5533,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2820 120),Z6554,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z559,(R Z4340 u103 103),(R Z7637 u88 88),Z559⟩,⟨Z1384,Z5127,Z1384,Z1384⟩,⟨Z2176,(R Z5674 u107 107),Z2176,Z2176⟩,⟨Z3280,Z6815,Z3280,Z3280⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4544 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1489 93),(R Z5252 u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z5844 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3542,(R (R Z7191 u16 16) u80 80),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35946 ok35946)
