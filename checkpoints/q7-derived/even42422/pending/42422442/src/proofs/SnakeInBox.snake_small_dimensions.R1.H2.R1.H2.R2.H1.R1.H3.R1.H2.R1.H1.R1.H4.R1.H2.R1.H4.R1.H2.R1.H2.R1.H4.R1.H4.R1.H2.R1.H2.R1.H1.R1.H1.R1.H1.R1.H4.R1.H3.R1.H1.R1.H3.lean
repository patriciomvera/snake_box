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
private def s25318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 9297933719155262193694) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 891797947766325260) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 9445777891021384646692) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205143286557491204) (lf 810743601377476654) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 123156577386536) (lf 15772000427) (lf 15772000427)) (node (lf 7047028807) (lf 1062940781927301158) (lf 7047028807) (lf 7047028807)) (lf 1108019665060905138)) (node (node (lf 783713206178758790) (lf 14227767331) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 954858784286212142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433429) (lf 6789149491433807593480) (lf 7852433429) (lf 7852433429)) (lf 3482023)) (node (node (lf 819742003734659206) (lf 954846689658306584) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288719529) (lf 1135012667535769664) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101313244) (lf 140748495257636) (lf 15101313244) (lf 15101313244)) (lf 3178821))) (node (node (node (lf 1335435) (lf 954870333587488792) (lf 1335435) (lf 1335435)) (node (lf 100617059360903) (lf 864777995108745246) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728441) (lf 698140415546802196) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906726059) (lf 1044936275599491120) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342651529) (lf 918833290969448500) (lf 11342651529) (lf 11342651529)) (node (lf 90673421238057828838834188) (lf 819749695953223724) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 101165472284728) (lf 128106595131529) (lf 128106595131529)) (lf 1103514964915290292)) (node (node (lf 46731190509587) (lf 6641530511643681980440) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 109963242962996) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167561) (lf 81373255860236) (lf 5839167561) (lf 5839167561)) (lf 3326231)) (node (node (lf 84122707067016) (lf 6420241642551826022428) (lf 84122707067016) (lf 84122707067016)) (node (lf 1007679) (lf 13422477384) (lf 1007679) (lf 1007679)) (node (lf 1925349) (lf 15972810800) (lf 1925349) (lf 1925349)) (lf 3408207))) (node (node (node (lf 11074084997) (lf 783715955963707422) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 1134993975838162974) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 85222218137622) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676909) (lf 7305793459875714990136) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957888517) (lf 105564055715904) (lf 24740957888517) (lf 24740957888517)) (node (lf 34637904994343) (lf 9298077842039919706156) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551661581) (lf 127553751547984) (lf 59928551661581) (lf 59928551661581)) (lf 14020102025499227553852)) (node (node (lf 117108525703317) (lf 7084324427007554584600) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 138550545711156) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 90169885884436) (lf 1827027) (lf 1827027)) (lf 3227941)) (node (node (lf 846763051944411276) (lf 98966515908636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 704590) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 127556637229126) (lf 7047258149) (lf 7047258149)) (lf 3490139))) (node (node (node (lf 4764852231) (lf 1134999476013858856) (lf 4764852231) (lf 4764852231)) (node (lf 101716168335497) (lf 98967321215016) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834057990151) (lf 15973179502) (lf 47834057990151) (lf 47834057990151)) (lf 16040943791)) (node (node (lf 13758734477) (lf 112155421147171) (lf 13758734477) (lf 13758734477)) (node (lf 35737416622125) (lf 7822239238048180518958) (lf 35737416622125) (lf 35737416622125)) (node (lf 100948774286038799349235726) (lf 82472499068936) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 2105473)) (node (node (lf 47830836387863) (lf 819738700300075032) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 140747555733526) (lf 16980353181) (lf 16980353181)) (lf 3195187)) (node (node (lf 319523) (lf 116558702215196) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 698134917183275016) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 9002758795676143108132) (lf 7449944167) (lf 7449944167)) (lf 3195245)))) (node (node (node (node (lf 548875) (lf 3383707) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 783713202352799774) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564831) (lf 1071941932861472780) (lf 1564831) (lf 1564831)) (node (lf 13282128667113555558440) (lf 891803990382477350) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9740205152083657170948) (lf 900827139535339566) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1417261) (lf 783720898397323308) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 101165472088112) (lf 57729796874309) (lf 57729796874309)) (lf 68727329169461)) (node (node (lf 9530605704) (lf 1335382) (lf 9530605704) (lf 9530605704)) (node (lf 29140480991253) (lf 123156980039726) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 891787497708060680) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211529)) (node (node (lf 1677910037) (lf 123155503644696) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703129) (lf 9298113881832055013440) (lf 106115288703129) (lf 106115288703129)) (node (lf 843877) (lf 108862791794726) (lf 843877) (lf 843877)) (lf 3293509))) (node (node (node (lf 872488965) (lf 1134996726496591896) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 109961766567966) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140750441922748) (lf 882790749048438804) (lf 140750441922748) (lf 140750441922748)) (node (lf 1941613) (lf 1153022668266995760) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793297612932) (lf 1135006070465912884) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 7822284272944942678060) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 107762542051396) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1684411689229533238)) (node (node (lf 29139004465157) (lf 702645109988229144) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859460773) (lf 112162266251316) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839069209) (lf 140746884644876) (lf 5839069209) (lf 5839069209)) (lf 3440925)) (node (node (lf 101165338624136) (lf 94568469331996) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548467) (lf 1008918473160114252) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 12348686392) (lf 1925351) (lf 1925351)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 10603749406) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 6420241649148895789096) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 11007123492) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127590605) (lf 8560181070686570725444) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 12886237248) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 11543363628) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 134150821412944) (lf 130305886822541) (lf 130305886822541)) (lf 1153060609204256988)) (node (node (lf 99516339626117) (lf 7527055291976643887128) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 105565330604086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 127553281785876) (lf 1728667) (lf 1728667)) (lf 3227943)) (node (node (lf 8117414155484147122316) (lf 864776895597117468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 16912449614) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 15570108496) (lf 7852564517) (lf 7852564517)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 900814494413422636) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 105564391079976) (lf 128105521160357) (lf 128105521160357)) (node (lf 109964519030918) (lf 828752501791981604) (lf 109964519030918) (lf 109964519030918)) (lf 17248936169)) (node (node (lf 7527046286980775231620) (lf 954875284275494988) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369121227842879528) (lf 7527136368864564609070) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 53331750412361) (lf 101164197019656) (lf 53331750412361) (lf 53331750412361)) (lf 2105569)) (node (node (lf 87421443301523) (lf 9297978751853001097240) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813353) (lf 900825483825446976) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338127) (lf 1153003976569258006) (lf 6510338127) (lf 6510338127)) (lf 3424567)) (node (node (lf 1368227) (lf 138548935098396) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 85221278351368) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 891802890870849572) (lf 7449927751) (lf 7449927751)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 774708756306296856) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 810734800117071902) (lf 30239724216359) (lf 30239724216359)) (node (lf 70922862534705) (lf 747682759824424974) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638257865) (lf 8560118003799113007142) (lf 15638257865) (lf 15638257865))) (node (node (lf 92919001325703) (lf 107214061289518) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403964941) (lf 9297942734051098345516) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 8255045680) (lf 57729259970569) (lf 57729259970569)) (lf 134706483601589)) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 100067638165556) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1152996279987863560) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149)) (node (node (lf 3825410069) (lf 7084261378811794538524) (lf 3825410069) (lf 3825410069)) (node (lf 864792845495992488) (lf 123158187999296) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 843843) (lf 130853024677926) (lf 843843) (lf 843843)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 878297595318222876) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 86867190595614) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 1071941933398343700) (lf 581699) (lf 581699)) (node (lf 13429720636300764741676) (lf 108857020432432) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11476770955) (lf 1135007169977540662) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674276) (lf 9298023798844391161900) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 1153029265337311300) (lf 15772262603) (lf 15772262603)) (lf 16577781943)) (node (node (lf 86321931657363) (lf 86871619387416) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 12080234548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549291054145634376) (lf 101164599672846) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3359007)) (node (node (lf 1286299) (lf 7527055294175667142684) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 1008918473160179788) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 140749837434936) (lf 1990891) (lf 1990891)) (lf 3408215))) (node (node (node (lf 7231862348606289805445) (lf 810740302842593320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 7379481348182792060968) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670172896167502018) (lf 1007664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 1062957271447371844) (lf 1957999) (lf 1957999))) (node (node (lf 13758472331) (lf 1135012667535679552) (lf 13758472331) (lf 13758472331)) (node (lf 131403384971407) (lf 116559775957036) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464460) (lf 1062977065811017832) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1139544861982818492)) (node (node (lf 6641530511650192507012) (lf 6715425574329711493144) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 100061330128950) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 140747421515796) (lf 15101305037) (lf 15101305037)) (lf 3359023)) (node (node (lf 10551960982613777399830) (lf 9298023790048298139676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 9298167936022699835476) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 134156257230956) (lf 15638241477) (lf 15638241477)) (lf 3162467))) (node (node (node (lf 10134610055) (lf 94568939372588) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468516) (lf 109962437656616) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646665) (lf 1062939682415673380) (lf 1646665) (lf 1646665)) (lf 17181819116)) (node (node (lf 43433863667727) (lf 1135019264605519939) (lf 43433863667727) (lf 43433863667727)) (node (lf 3691405331) (lf 105564793733166) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 127552476479496) (lf 5839167571) (lf 5839167571)) (lf 3162371)) (node (node (lf 100615582834823) (lf 8265006119719660945432) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772715033) (lf 918839882871832640) (lf 31339772715033) (lf 31339772715033)) (node (lf 6375989279) (lf 101166076067876) (lf 6375989279) (lf 6375989279)) (lf 3522875)) (node (node (lf 29140078370853) (lf 8264898036627138740254) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309039) (lf 698136016963354636) (lf 4228309039) (lf 4228309039)) (node (lf 16040927463) (lf 1107975676205858852) (lf 16040927463) (lf 16040927463)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 864774695634100248) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 819741999371829278) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806492703664705601584) (lf 85221681266702) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15638012073) (lf 9445831935316424818726) (lf 15638012073) (lf 15638012073))) (node (node (lf 13490004101) (lf 11677491246) (lf 13490004101) (lf 13490004101)) (node (lf 59926403915789) (lf 8264952087519248678956) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 135250333057072) (lf 7047028745) (lf 7047028745)) (lf 134705544077493)) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 105565196386356) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839052823) (lf 9002902895471056437256) (lf 5839052823) (lf 5839052823)) (lf 3178773)) (node (node (lf 101715094462613) (lf 711654508803112988) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845361676440) (lf 109956934778952) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 942147) (lf 13288128560) (lf 942147) (lf 942147)) (lf 3391821))) (node (node (node (lf 4630683653) (lf 10469531676) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 116558836432926) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 85222217875478) (lf 1630403) (lf 1630403)) (node (lf 15906726093) (lf 1099005860212703280) (lf 15906726093) (lf 15906726093))) (node (node (lf 7453250302387237781643) (lf 918839882200670272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 918828887218683948) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 1062958374113345606) (lf 42336231399437) (lf 42336231399437)) (lf 1007723)) (node (node (lf 117108525670547) (lf 92369177608216) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 1008905279020646452) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 738668407435853838) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 1286173) (lf 95667980976156) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 138552156323916) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 129755526299716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342681))) (node (node (node (lf 2617319431) (lf 107213658636328) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 8264925063722461151272) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 13288824902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943791) (lf 1044943972181082182) (lf 16040943791) (lf 16040943791))) (node (node (lf 11610988677) (lf 13423108168) (lf 11610988677) (lf 11610988677)) (node (lf 1071952929991475342) (lf 9298167914032467279916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523106831) (lf 1099009161364930670) (lf 44535523106831) (lf 44535523106831)) (lf 140753999085758)) (node (node (lf 7822230220957683957892) (lf 8264952076524132401176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 116560447045686) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353237) (lf 91269531746326) (lf 16980353237) (lf 16980353237)) (lf 3506479)) (node (node (lf 999903581552459926) (lf 112160655638556) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980123837) (lf 16912449622) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 6789149506826970382372) (lf 15906676901) (lf 15906676901)) (lf 3228009))) (node (node (node (lf 13355901063) (lf 11543085091) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 8265096200508301541416) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 882796796832153638) (lf 40136939708425) (lf 40136939708425)) (lf 16577896691)) (node (node (lf 11745222795) (lf 639043) (lf 11745222795) (lf 11745222795)) (node (lf 16308936883) (lf 112161863598126) (lf 16308936883) (lf 16308936883)) (node (lf 1089987672217763986) (lf 6789140484234552836104) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 3260675)) (node (node (lf 711652314142883974) (lf 918817892639277080) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737953443865) (lf 954868679756595264) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843297) (lf 127554355527716) (lf 1843297) (lf 1843297)) (lf 3440961)) (node (node (lf 95119098552453) (lf 774706002561171486) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 747682759690207244) (lf 12953575599) (lf 12953575599)) (node (lf 16577847527) (lf 8560118002699601379364) (lf 16577847527) (lf 16577847527)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 90117) (lf 90117)) (node (lf 125906229502117) (lf 7527055295275178770462) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564855) (lf 85221547048972) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 9445831934216913190948) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205152082650513412) (lf 819750800632234030) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745452171) (lf 9298167911833444024360) (lf 11745452171) (lf 11745452171)) (node (lf 4899528713) (lf 1071947981182058534) (lf 4899528713) (lf 4899528713)) (lf 2007157)) (node (node (lf 9597722761) (lf 14228414548) (lf 9597722761) (lf 9597722761)) (node (lf 1482805) (lf 116559910174766) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 9002758780282980319240) (lf 64327135043605) (lf 64327135043605)) (lf 3514795)) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 954868679890862144) (lf 106115288719513) (lf 106115288719513)) (node (lf 140752589668572) (lf 11140464678) (lf 140752589668572) (lf 140752589668572)) (lf 3195205))) (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 864777995645616158) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115624304824) (lf 10403086356) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040943819) (lf 1062950674377408560) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490135177) (lf 12080930868) (lf 13490135177) (lf 13490135177)) (node (lf 130303739125925) (lf 8264961094718503436332) (lf 130303739125925) (lf 130303739125925)) (node (lf 127556839325892) (lf 1044936279022436408) (lf 127556839325892) (lf 127556839325892)) (lf 9298262528114529304756)) (node (node (lf 29139004497941) (lf 6715317487938654404632) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 918833285265195060) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167513) (lf 90169349013516) (lf 5839167513) (lf 5839167513)) (lf 3408153)) (node (node (lf 101165338640532) (lf 6641602571436743295004) (lf 101165338640532) (lf 101165338640532)) (node (lf 417835) (lf 123158724870216) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 16375513136) (lf 1990885) (lf 1990885)) (lf 3440975))) (node (node (node (lf 13221568645) (lf 864780749256523806) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 123155906297886) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 1044920335768289302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980484301) (lf 882806687403638840) (lf 16980484301) (lf 16980484301))) (node (node (lf 42333143932933) (lf 105558888177728) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189316623) (lf 954857684640317484) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386436) (lf 129752774836304) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 14020088513050675347516)) (node (node (lf 99516071190661) (lf 8264916047727113371672) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 7822284278442500816950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827019) (lf 91269397528596) (lf 1827019) (lf 1827019)) (lf 3309861)) (node (node (lf 990878240020267148) (lf 9297969746852769595420) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 138546787303502) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 129755660517446) (lf 7315693637) (lf 7315693637)) (lf 3539291))) (node (node (node (lf 2617434119) (lf 783720904101576748) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160359) (lf 8264961092519480180776) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217785703672605851654) (lf 16510050422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911023)) (node (node (lf 95118293049477) (lf 112161125417036) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622121) (lf 819750795464851502) (lf 35737416622121) (lf 35737416622121)) (node (lf 100949364644900102929465358) (lf 90169080578056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 70926889394241)) (node (node (lf 47832447000599) (lf 7822239225953552613400) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 9298167919530025418806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9298167940976408625308) (lf 738672805482364950) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3424565)) (node (node (lf 352291) (lf 10469687324) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 10402988040) (lf 16980091053) (lf 16980091053)) (node (lf 7986815079) (lf 9445480653445977653284) (lf 7986815079) (lf 7986815079)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 734172511369134104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 8264925058224903012382) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 698140415144149006) (lf 1581121) (lf 1581121)) (node (lf 13282128667113555558440) (lf 1044926379994775590) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268778631) (lf 918829992434565166) (lf 10268778631) (lf 10268778631)) (node (lf 26941055131661) (lf 7822203208151649861676) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 107762541953072) (lf 44535120437257) (lf 44535120437257)) (lf 13724904574675183108148)) (node (node (lf 1163404) (lf 704579) (lf 1163404) (lf 1163404)) (node (lf 64324987412517) (lf 9298167915131978907694) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 74772159791112) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227913)) (node (node (lf 3825410071) (lf 138548666662936) (lf 3825410071) (lf 3825410071)) (node (lf 101716973658265) (lf 1008911876090413120) (lf 101716973658265) (lf 101716973658265)) (node (lf 876645) (lf 11140726822) (lf 876645) (lf 876645)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 756694358065217564) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 918821191174160414) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140750441922744) (lf 891797948303196180) (lf 140750441922744) (lf 140750441922744)) (node (lf 68726792478797) (lf 891820483057057840) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1006739467) (lf 864791194952532022) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 864785692227010604) (lf 130303739076749) (lf 130303739076749)) (node (lf 127556839325832) (lf 1044942876092203076) (lf 127556839325832) (lf 127556839325832)) (lf 13798700558169410289718)) (node (node (lf 46731190509573) (lf 85772107743256) (lf 46731190509573) (lf 46731190509573)) (node (lf 6936804533563976614036) (lf 9298077846437966217268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510256201) (lf 81373390077966) (lf 6510256201) (lf 6510256201)) (lf 3473693)) (node (node (lf 1269787) (lf 9297933718055750565916) (lf 1269787) (lf 1269787)) (node (lf 1548459) (lf 13690847308) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 127555697705016) (lf 1990887) (lf 1990887)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 774711505823563816) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 774711500119310376) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111478853765) (lf 11141341222) (lf 117111478853765) (lf 117111478853765)) (node (lf 139104127590573) (lf 9002902928456405270596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887797121271134789636) (lf 12885450816) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 91276186993368266130636814) (lf 1135001672419491884) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097464516) (lf 134148673929296) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1153060609204256956)) (node (node (lf 117108525670533) (lf 783709903281045528) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 109963377180726) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 129752305074196) (lf 1663131) (lf 1663131)) (lf 3326247)) (node (node (lf 1302559) (lf 864776896133988380) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 14227783764) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 15838576720) (lf 6778560549) (lf 6778560549)) (lf 3490145))) (node (node (node (lf 10134560903) (lf 900827139401121836) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 7527172394363048755240) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035937878814244998) (lf 882795697320525860) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17248919785)) (node (node (lf 1171471) (lf 13691543628) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430824) (lf 864786791201767470) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 53331750395977) (lf 107761266884616) (lf 53331750395977) (lf 53331750395977)) (lf 2105537)) (node (node (lf 100615582834835) (lf 7527136356769936703512) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 109964048269376) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338079) (lf 828744800177422358) (lf 6510338079) (lf 6510338079)) (lf 3359035)) (node (node (lf 1400995) (lf 6346436652957855711262) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 882790748243132424) (lf 4362592311) (lf 4362592311)) (node (lf 7449927719) (lf 1044925280483147812) (lf 7449927719) (lf 7449927719)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 783715955561054232) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8264952079822667284510) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11806208975238779568176) (lf 85221681004558) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257833) (lf 882796791798988838) (lf 15638257833) (lf 15638257833))) (node (node (lf 110511187370119) (lf 954858784151855150) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 7084360466799689891884) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 127553751547952) (lf 7047094345) (lf 7047094345)) (lf 139104664461525)) (node (node (lf 3422740499) (lf 15033172035) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864341) (lf 7527136372163099492404) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 9002893888271801679880) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3244301)) (node (node (lf 3825410057) (lf 7379409283991684235292) (lf 3825410057) (lf 3825410057)) (node (lf 864792845495992472) (lf 9298167925027583557696) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 843811) (lf 134151559610406) (lf 843811) (lf 843811)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 864780749122306076) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 10603839518) (lf 26940786663461) (lf 26940786663461)) (node (lf 614467) (lf 10403102742) (lf 614467) (lf 614467)) (node (lf 13429788191944845393964) (lf 1044943972181000240) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 13624254603) (lf 900825489529700416) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 7527172396562072010796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 108862053679174) (lf 13758980235) (lf 13758980235)) (lf 135805928259766)) (node (node (lf 99516071190675) (lf 7379454317788934766616) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 8265096207105371308084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549285556453179416) (lf 107761669537806) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3408159)) (node (node (lf 1302683) (lf 783712102304301084) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 13690912844) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 108864805060676) (lf 1925315) (lf 1925315)) (lf 3424599))) (node (node (node (lf 1105927) (lf 900827139132686376) (lf 1105927) (lf 1105927)) (node (lf 31339370061833) (lf 7527055300772736909352) (lf 31339370061833) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 12349300792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1648378493627318350) (lf 1071964470836330564) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 95118293049483) (lf 918844288233209928) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 1008900880974135340) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1071984265065775208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17249001711)) (node (node (lf 7822122132367603810436) (lf 7527082313574408159256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968418983) (lf 1008906378532208694) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 738671705970737172) (lf 16980386013) (lf 16980386013)) (lf 3408175)) (node (node (lf 10551960982613777399822) (lf 109961632350236) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 138552693194836) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 140753327095916) (lf 15638241445) (lf 15638241445)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 107213927071788) (lf 11208351879) (lf 11208351879)) (node (lf 1044928033423917192) (lf 8265060171711282511912) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453701) (lf 1062939680268189732) (lf 44535120453701) (lf 44535120453701)) (lf 17181819112)) (node (node (lf 9961593105863866925062) (lf 116553870327875) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 92487031301390908245950482) (lf 109962840309806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309199059) (lf 134149546344456) (lf 16309199059) (lf 16309199059)) (lf 3187075)) (node (node (lf 100615985488019) (lf 105563317338136) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 8265060184905422045248) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 107763145932836) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 92369580261406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 698139315498287116) (lf 4228309023) (lf 4228309023)) (node (lf 16577798375) (lf 1153011673150652452) (lf 16577798375) (lf 16577798375)) (lf 3277175)))) (node (node (node (node (lf 1335431) (lf 864780748853870616) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 8264961087021922041886) (lf 96218610196615) (lf 96218610196615)) (node (lf 11806492703664705568816) (lf 1044920335231418382) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1049465172316979368) (lf 882806686598234160) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 92919001325701) (lf 1135002774548742190) (lf 92919001325701) (lf 92919001325701)) (node (lf 90671650296583557193433100) (lf 98967589650476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147973) (lf 140747891277872) (lf 128106595147973) (lf 128106595147973)) (lf 1135041812513980628)) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 9298023803242437673012) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 1044909887320621064) (lf 65426780905495) (lf 65426780905495)) (lf 3277077)) (node (node (lf 101715094462601) (lf 86871887822876) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 13422411848) (lf 516157) (lf 516157)) (node (lf 548899) (lf 655408) (lf 548899) (lf 548899)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 9298113863140357341214) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663171) (lf 828744803063103510) (lf 1663171) (lf 1663171)) (node (lf 15906726061) (lf 1153049056546455600) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 105564055650368) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 7822338316140471222316) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 1071965573368102982) (lf 59928820162629) (lf 59928820162629)) (lf 2072701)) (node (node (lf 117110136283283) (lf 6420241640352802766872) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796951) (lf 12080300084) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810643) (lf 6789140487533087719438) (lf 1810643) (lf 1810643)) (lf 3522847)) (node (node (lf 1279055281468424212) (lf 9297942725255005323292) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 855787295240175770) (lf 1008922871206674510) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1876069) (lf 130855037943876) (lf 1876069) (lf 1876069)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 107213658701864) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335525) (lf 95668786282536) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 1269840) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 1098987168514834502) (lf 1958119) (lf 1958119))) (node (node (lf 13758472325) (lf 13422362691) (lf 13758472325) (lf 13758472325)) (node (lf 1071961176664260750) (lf 138550008840236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806735) (lf 1108016360619688046) (lf 61028331806735) (lf 61028331806735)) (lf 140753998954686)) (node (node (lf 7822230220957885309060) (lf 98966247473176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 1008906378532274230) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 10066722838) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 999903581552459918) (lf 85767678967836) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 138553498501216) (lf 12685058221) (lf 12685058221)) (node (lf 16443547845) (lf 7305658340891777351716) (lf 16443547845) (lf 16443547845)) (lf 3260777))) (node (node (node (lf 13356032135) (lf 11544059948) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 116559507521576) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 891803996086911014) (lf 5436416071) (lf 5436416071)) (lf 16443662515)) (node (node (lf 10671480967) (lf 138546787237955) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 954858784151945262) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 9002749773083725561864) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 819742003801809042) (lf 112160387203096) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 106115288719541) (lf 105558888267840) (lf 106115288719541) (lf 106115288719541)) (node (lf 8657838175) (lf 129753378816036) (lf 8657838175) (lf 8657838175)) (lf 3506497)) (node (node (lf 99517145063557) (lf 774706003098042398) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 85221546786828) (lf 12953575583) (lf 12953575583)) (node (lf 16040911047) (lf 7305793448880598712356) (lf 16040911047) (lf 16040911047)) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 783713201815928862) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 1044920335097200652) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 828753594659766310) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869319544422404) (lf 864786796906020910) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772016811) (lf 138549740404776) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 1098969578946330662) (lf 57729259986953) (lf 57729259986953)) (lf 68727329415253)) (node (node (lf 9530605704) (lf 14227767363) (lf 9530605704) (lf 9530605704)) (node (lf 31339638579221) (lf 1008901980485763118) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308434414017740820) (lf 9445480638052814864392) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3547567)) (node (node (lf 13745439023113) (lf 1008889885857857560) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107875993) (lf 8265096213702441074752) (lf 101717107875993) (lf 101717107875993)) (node (lf 17181712606) (lf 101166210285606) (lf 17181712606) (lf 17181712606)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 10201096216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 8265006123018195828766) (lf 127005875298439) (lf 127005875298439)) (node (lf 1153027620231151800) (lf 747682760227078164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943787) (lf 1071957873766367280) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490266249) (lf 12080144436) (lf 13490266249) (lf 13490266249)) (node (lf 130303739125901) (lf 100067101294636) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514207752328) (lf 1071957876786708536) (lf 110514207752328) (lf 110514207752328)) (lf 1135041811574325428)) (node (node (lf 46731190542357) (lf 7084252369413516525592) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 7822338320538517733428) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272585) (lf 9395634188) (lf 6510272585) (lf 6510272585)) (lf 3375389)) (node (node (lf 828746454143238280) (lf 7527046286976412385308) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 138551887888456) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 17180917808) (lf 1876163) (lf 1876163)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 86867190505502) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 9298167906335885885470) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 1071941933532561430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980484269) (lf 891813886658396216) (lf 16980484269) (lf 16980484269))) (node (node (lf 42334217674757) (lf 1008911880586788928) (lf 42334217674757) (lf 42334217674757)) (node (lf 61026184060967) (lf 94563771990060) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124497688531386380) (lf 130852286480464) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 141304224719085)) (node (node (lf 117108257235077) (lf 94568200896536) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 864791189785149494) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 9932505108) (lf 1826971) (lf 1826971)) (lf 3326245)) (node (node (lf 990895282651873428) (lf 819740899860201500) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389140541) (lf 15033172046) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 130855172161606) (lf 7315693605) (lf 7315693605)) (lf 3318163))) (node (node (node (lf 4764917767) (lf 878297596391964716) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402121) (lf 100066832859176) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 747687708499165220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040960233)) (node (node (lf 112710479093893) (lf 954875282128011340) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605737) (lf 8264961095818015064110) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 91268592222216) (lf 44535523156041) (lf 44535523156041)) (lf 2105597)) (node (node (lf 47832447049751) (lf 8264961083723387158552) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 891795194289455126) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 417827) (lf 1134992876326535196) (lf 417827) (lf 417827)) (node (lf 16980091037) (lf 738675560167014408) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 828752495148138532) (lf 7047274567) (lf 7047274567)) (lf 3162479)))) (node (node (node (node (lf 1106053) (lf 756694357796782104) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 95668115193886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356228145) (lf 10403037198) (lf 35738356228145) (lf 35738356228145)) (node (lf 1621353597059530792) (lf 1098969576328527910) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 11342520455) (lf 918841538044854318) (lf 11342520455) (lf 11342520455)) (node (lf 59926672416811) (lf 8264925065921484406828) (lf 59926672416811) (lf 59926672416811)) (node (lf 7047028805) (lf 108862053597232) (lf 7047028805) (lf 7047028805)) (lf 139104664576213)) (node (node (lf 1163400) (lf 1597526) (lf 1163400) (lf 1163400)) (node (lf 64324987412501) (lf 138550143057966) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 1044909887320358920) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293449)) (node (node (lf 31337759285257) (lf 6346391615862070296604) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288604825) (lf 12885606464) (lf 106115288604825) (lf 106115288604825)) (node (lf 827459) (lf 127554489745446) (lf 827459) (lf 827459)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 774708756574732316) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 8265060166213724373022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140750441906360) (lf 85222083919892) (lf 140750441906360) (lf 140750441906360)) (node (lf 68726792429645) (lf 107757508788272) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2885787659) (lf 12215148598) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884109) (lf 8265006130714777223212) (lf 130304812884109) (lf 130304812884109)) (node (lf 127556839309448) (lf 1062957274601717828) (lf 127556839309448) (lf 127556839309448)) (lf 1684411688424226870)) (node (node (lf 46732801187861) (lf 6641539518842936737816) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 98961818501172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510256153) (lf 90169483231246) (lf 6510256153) (lf 6510256153)) (lf 3490077)) (node (node (lf 237595) (lf 6641611578635998052380) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 8265096220299510841420) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 129754720993336) (lf 1892547) (lf 1892547)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 878296496611885096) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 8264916056523206393896) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 393243) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127393965) (lf 9445624786226239815748) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10537246859) (lf 13087801408) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943850287122169894) (lf 954857684774584364) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990904631520952460) (lf 135250333057104) (lf 990904631520952460) (lf 990904631520952460)) (lf 1153060609204125884)) (node (node (lf 117110136348821) (lf 783709903817916440) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 8265060179407863906358) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920077649821850) (lf 130851816718356) (lf 999920077649821850) (lf 999920077649821850)) (lf 3391789)) (node (node (lf 10551816850382935736334) (lf 8265006121918684200988) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 1135023662652112980) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 15972810832) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 918828892922937388) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 900812289685913640) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035937878814244998) (lf 891802896575283236) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140753462198504)) (node (node (lf 25840603750411) (lf 13690830915) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 7822284274044454305838) (lf 1466419) (lf 1466419)) (node (lf 1513254010252525640) (lf 108860778528776) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 17249050849)) (node (node (lf 87421443301511) (lf 864774696573861912) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558569) (lf 918839882334961728) (lf 35737953558569) (lf 35737953558569)) (node (lf 6376054863) (lf 91270471270436) (lf 6376054863) (lf 6376054863)) (lf 3391803)) (node (node (lf 1466531) (lf 6420223629252828135454) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 85221278613512) (lf 4362592303) (lf 4362592303)) (node (lf 7986798663) (lf 1071946878650023972) (lf 7986798663) (lf 7986798663)) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 810737553325326360) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 98966650126366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 96718788228421268288241712) (lf 882790748645785614) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241481) (lf 8560181054193896308774) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268778629) (lf 11677319203) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416805) (lf 7527082324569524437036) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416009) (lf 129752774836272) (lf 5436416009) (lf 5436416009)) (lf 139104664461493)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 864790090273521716) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839151175) (lf 891787498379329544) (lf 5839151175) (lf 5839151175)) (lf 3211535)) (node (node (lf 10330428896601853558792) (lf 7526983236581629083676) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 833265998702641304) (lf 138551351017536) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 876611) (lf 12348489776) (lf 876611) (lf 876611)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 918823944650850332) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 1134993975838097438) (lf 31338833174565) (lf 31338833174565)) (node (lf 680003) (lf 738675561106538518) (lf 680003) (lf 680003)) (node (lf 13429788191944442740780) (lf 1071965570347876400) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 11476787339) (lf 900825483422752832) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 900814488709169196) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1053954476615417994) (lf 108859906195526) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1024123)) (node (node (lf 117108257235091) (lf 756688306053644312) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 116560312827956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549291054011318296) (lf 129751902421006) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3440927)) (node (node (lf 1269907) (lf 783712102841171996) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 123158993305676) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 13153992772) (lf 1925283) (lf 1925283)) (lf 3178841))) (node (node (node (lf 1006706695) (lf 918841537642201128) (lf 1006706695) (lf 1006706695)) (node (lf 57728186064937) (lf 783718699374067752) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412634141899923931268) (lf 13153894427) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503516619794991923246) (lf 1098986069003206724) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479093899) (lf 109962102161480) (lf 112710479093899) (lf 112710479093899)) (node (lf 855780147877691534) (lf 11543429164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097415308) (lf 1108013062084804712) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16577847487)) (node (node (lf 7822230220957885309074) (lf 810731501045317656) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968418967) (lf 12214452278) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101304989) (lf 1153002877057630228) (lf 15101304989) (lf 15101304989)) (lf 3440943)) (node (node (lf 855771350710796430) (lf 918820091125661724) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 15033172054) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 140753863966836) (lf 16443613413) (lf 16443613413)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 954857689941966892) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468488) (lf 1008898681950814248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 4899528773) (lf 1071946881670430756) (lf 4899528773) (lf 4899528773)) (lf 17181802728)) (node (node (lf 9961593105864873598982) (lf 5772001347) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12282405043) (lf 7822338317239982850094) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 140746616209416) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 100615985488007) (lf 9298023787849274884120) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 112163071557696) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101321375) (lf 108862657576996) (lf 15101321375) (lf 15101321375)) (lf 3375425)) (node (node (lf 88255274414891845003001860) (lf 6420241643651337650206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 10403020812) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 7231952429390097743908) (lf 15638257863) (lf 15638257863)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 918823944382414872) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 100066161770526) (lf 127005338443943) (lf 127005338443943)) (node (lf 11806492703664571351088) (lf 1062934733740933134) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7449976939) (lf 891813885987192880) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187370117) (lf 819754099167117364) (lf 110511187370117) (lf 110511187370117)) (node (lf 90673421238059478307651620) (lf 9297969755648862617644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 882806692436803640) (lf 110514274869385) (lf 110514274869385)) (lf 1135041812513980596)) (node (node (lf 1220629) (lf 6346382606463792283672) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 7527172400960118521908) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038389123694614) (lf 1098953083654373384) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3211543)) (node (node (lf 101715094446217) (lf 8264898035527627112476) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 1135017065582280776) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 15570108464) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539277))) (node (node (node (lf 9463472261) (lf 878294296917508126) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1008893184392740894) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728707) (lf 882790749182656534) (lf 1728707) (lf 1728707)) (node (lf 16980484325) (lf 1153055653616320560) (lf 16980484325) (lf 16980484325))) (node (node (lf 24740957888523) (lf 954868685058244672) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189349391) (lf 8265060173910305767468) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 1098987171132375110) (lf 44535388872717) (lf 44535388872717)) (lf 70926889558125)) (node (node (lf 86321931657349) (lf 6641602569237720039448) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508519) (lf 123157382692916) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 7305649321597894688782) (lf 1810635) (lf 1810635)) (lf 3178789)) (node (node (lf 1279055281468424204) (lf 810733700068573212) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1548349) (lf 14227767374) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 140750642741316) (lf 7315726437) (lf 7315726437)) (lf 3391835))) (node (node (node (lf 1543626759) (lf 11275624488) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 7527082322370501181480) (lf 92919941079177) (lf 92919941079177)) (node (lf 47834058006599) (lf 15570526312) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911023) (lf 1153030364848586822) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611119757) (lf 13423370312) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664227982) (lf 8264952088618760306734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 1153055653616377972) (lf 61028197523471) (lf 61028197523471)) (lf 140753462083774)) (node (node (lf 1237015) (lf 9297969744653746339864) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 12214517814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 101165136543766) (lf 16980353229) (lf 16980353229)) (lf 3211569)) (node (node (lf 8191210140077751713934) (lf 10469621788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 90170356359204) (lf 12685058205) (lf 12685058205)) (node (lf 16443547813) (lf 8560036937906308562980) (lf 16443547813) (lf 16443547813)) (lf 3309929))) (node (node (node (lf 1122313) (lf 11543273516) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 1008898681950879784) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 91269867634726) (lf 57729796874311) (lf 57729796874311)) (lf 16577880275)) (node (node (lf 11745222791) (lf 116561319477332) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 95663283617838) (lf 16308953267) (lf 16308953267)) (node (lf 7852433477) (lf 9445471630853560107016) (lf 7852433477) (lf 7852433477)) (lf 3350935)) (node (node (lf 819738705199775878) (lf 83568655712280) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107974313) (lf 1008911876090347584) (lf 101717107974313) (lf 101717107974313)) (node (lf 8657838161) (lf 134151425392676) (lf 8657838161) (lf 8657838161)) (lf 3522881)) (node (node (lf 125906229469349) (lf 8264916051025648255006) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581247) (lf 828747552983023628) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 8560181053094384680996) (lf 16040911015) (lf 16040911015)) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 8412526040113757855906) (lf 7822203200455068467230) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564847) (lf 1062934733606715404) (lf 1564847) (lf 1564847)) (node (lf 1621353597059760168) (lf 882796790993518630) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 9740205152083657170950) (lf 900815593925050414) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8633859947400709554314) (lf 6715398563727063498796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416069) (lf 1107976778201088038) (lf 5436416069) (lf 5436416069)) (lf 68727329415221)) (node (node (lf 9530605704) (lf 123158389325910) (lf 9530605704) (lf 9530605704)) (node (lf 64325255864371) (lf 11677646894) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 828737101985349640) (lf 134704470204565) (lf 134704470204565)) (lf 3178761)) (node (node (lf 31337759301653) (lf 10201251864) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703145) (lf 116561118134336) (lf 106115288703145) (lf 106115288703145)) (node (lf 17181712604) (lf 107763280150566) (lf 17181712604) (lf 17181712604)) (lf 3260741))) (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 105563719991326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1153027620231151800) (lf 85222083657748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1071986469458493610) (lf 1098979471933243440) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 110512261243017) (lf 1135006073083625524) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460010125) (lf 864785691690139692) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 891820488761327684) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023543)) (node (node (lf 46732801155093) (lf 7526974227183351070744) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 8265060178308352278580) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510272537) (lf 129751768203276) (lf 6510272537) (lf 6510272537)) (lf 3391773)) (node (node (lf 101165338640520) (lf 774704903586414620) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564861) (lf 954875276826361932) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 108863999754296) (lf 1876131) (lf 1876131)) (lf 3539279))) (node (node (node (lf 11074117765) (lf 10940039198) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 138549069316126) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681115943859833552900) (lf 1098963531296833558) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906480301) (lf 891820483728162884) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 1008913531800387648) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060943) (lf 1008900880974069804) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124496039062568972) (lf 134148203872283) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 139104664395965)) (node (node (lf 117110136316053) (lf 6715398552731947221016) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104703966975552176150) (lf 8265006136212335362102) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728715) (lf 101165002326036) (lf 1728715) (lf 1728715)) (lf 3162407)) (node (node (lf 990895282651873420) (lf 100066027552796) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 1135030259721961550) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 140750776959046) (lf 7852564549) (lf 7852564549)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 810742501865848876) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 8265006128515753967656) (lf 101716168319113) (lf 101716168319113)) (node (lf 126457260597442) (lf 90170355744804) (lf 126457260597442) (lf 126457260597442)) (lf 17248936173)) (node (node (lf 112711552966797) (lf 954875276826345539) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681343016) (lf 100067235512366) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53331750412365) (lf 9127198728) (lf 53331750412365) (lf 53331750412365)) (lf 17249050817)) (node (node (lf 84023517546404981246148614) (lf 100065759117336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 7527172407557188288576) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338135) (lf 1098960780235505686) (lf 6510338135) (lf 6510338135)) (lf 3408183)) (node (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 9298023808193998979228) (lf 747682759421771784) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047274535) (lf 882795691481890852) (lf 7047274535) (lf 7047274535)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 878294296514854936) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9297942726354516951070) (lf 1368103) (lf 1368103)) (node (lf 70922862583865) (lf 738675560569667598) (lf 70922862583865) (lf 70922862583865)) (node (lf 1621353596925313064) (lf 1153012772662280230) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 13490004103) (lf 95668451000366) (lf 13490004103) (lf 13490004103)) (node (lf 24741897609229) (lf 95669054717996) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899512329) (lf 10402529328) (lf 4899512329) (lf 4899512329)) (lf 139104664576181)) (node (node (lf 1147016) (lf 138546787303491) (lf 1147016) (lf 1147016)) (node (lf 31339638464533) (lf 8264961099116549947444) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 1098953083654111240) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326217)) (node (node (lf 1677893641) (lf 6420178592157042720796) (lf 1677893641) (lf 1677893641)) (node (lf 7084382990303170461848) (lf 1135012667535835200) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 942183) (lf 129753513033766) (lf 942183) (lf 942183)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 783715955829489692) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 112160789856286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 1044920335634071572) (lf 565315) (lf 565315)) (node (lf 68726792233005) (lf 1153029265336860720) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722763) (lf 12214362166) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 105564659515436) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302231115) (lf 1071964473856475204) (lf 5302231115) (lf 5302231115)) (lf 16577880247)) (node (node (lf 83418980840614172431630340) (lf 8264852997332330070040) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 1008905279020580916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510157849) (lf 9529851918) (lf 6510157849) (lf 6510157849)) (lf 3522845)) (node (node (lf 253979) (lf 6715398554930970476572) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 116561923440716) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 130854232637496) (lf 1892515) (lf 1892515)) (lf 3539285))) (node (node (node (lf 13221798021) (lf 783718705078321192) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 94569274638376) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747289221) (lf 1269808) (lf 117111747289221) (lf 117111747289221)) (node (lf 9298226494919463764140) (lf 1044942872669454404) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988683) (lf 1135012670153392192) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943850287122169870) (lf 8265096202707324796972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 140747891277904) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1153060608667254972)) (node (node (lf 117110136283269) (lf 95667712540696) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 112162400469046) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305045) (lf 134150351650836) (lf 15101305045) (lf 15101305045)) (lf 3457325)) (node (node (lf 10551960965571011592206) (lf 105563585773596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 123159530176596) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 17180917840) (lf 16443580645) (lf 16443580645)) (lf 3539297))) (node (node (node (lf 13355786375) (lf 918841537910636588) (lf 13355786375) (lf 13355786375)) (node (lf 828755251310133384) (lf 900812290222784552) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 126457193447558) (lf 1044925283906158628) (lf 126457193447558) (lf 126457193447558)) (lf 15973843176)) (node (node (lf 25840603750407) (lf 1135019264605519907) (lf 25840603750407) (lf 25840603750407)) (node (lf 3691421747) (lf 8265006131814288850990) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791076936) (lf 9127460872) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17249050817)) (node (node (lf 100615985504407) (lf 864774697110732824) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 7822338327135587500096) (lf 35737953558553) (lf 35737953558553)) (node (lf 6376054815) (lf 11006246948) (lf 6376054815) (lf 6376054815)) (lf 3506491)) (node (node (lf 1351717) (lf 7379454321087469649950) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 1062934733338279944) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 1098968476816900132) (lf 6912794663) (lf 6912794663)) (lf 3228021)))) (node (node (node (node (lf 1138823) (lf 819744752580083736) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 7084369466302363254814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806492703664705601592) (lf 891797947900542990) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241449) (lf 9445777892120896274470) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342520453) (lf 11678277678) (lf 11342520453) (lf 11342520453)) (node (lf 59926672416781) (lf 810742496161595436) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874249) (lf 130852286480432) (lf 57729796874249) (lf 57729796874249)) (lf 139104664330421)) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 8265006135112823734324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667591) (lf 8560181037701221892104) (lf 7986667591) (lf 7986667591)) (lf 3244303)) (node (node (lf 84122774184073) (lf 711654508266242076) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495894168) (lf 112163608428616) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 876579) (lf 13153894448) (lf 876579) (lf 876579)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 10940022812) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 8265096195010743402526) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 747682760361295894) (lf 1614019) (lf 1614019)) (node (lf 16980484331) (lf 1153030364848504880) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624270987) (lf 918839888039215168) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 109962706092076) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 1044943975603830854) (lf 1679437) (lf 1679437)) (lf 1007731)) (node (node (lf 99516339626131) (lf 8264898033328603856920) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 9298113875234985246772) (lf 1499191) (lf 1499191)) (node (lf 12765696389844098957338) (lf 6125057700878335901710) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3473695)) (node (node (lf 1269899) (lf 8264925057125391384604) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 9298167931624653324364) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 127556503011396) (lf 1990819) (lf 1990819)) (lf 3277145))) (node (node (node (lf 1543577607) (lf 92369916117032) (lf 1543577607) (lf 1543577607)) (node (lf 57727649128457) (lf 783718699910938664) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670170696942895236) (lf 13154607172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958123) (lf 1153029265336959044) (lf 1958123) (lf 1958123))) (node (node (lf 10537246853) (lf 109964249645128) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260774) (lf 123156845821996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806791) (lf 1071986464089030764) (lf 61028331806791) (lf 61028331806791)) (lf 140753999085790)) (node (node (lf 7822230218758660702340) (lf 7822230218754297856024) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 954863182332723254) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 90170020102166) (lf 14832804045) (lf 14832804045)) (lf 3457327)) (node (node (lf 999886538786652302) (lf 918820091662532636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 1135030259721961558) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 747687701318516772) (lf 15906676933) (lf 15906676933)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 1008913530458210348) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962452104) (lf 11274928168) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259987013) (lf 91269867372582) (lf 57729259987013) (lf 57729259987013)) (lf 7986913395)) (node (node (lf 10671480971) (lf 1335374) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 8265060175009817395246) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 738665108900970504) (lf 16309182611) (lf 16309182611)) (lf 3219847)) (node (node (lf 6715326495144419672198) (lf 109961363914776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638497305) (lf 9298077853035035983936) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826975) (lf 11006509092) (lf 1826975) (lf 1826975)) (lf 3408193)) (node (node (lf 99517413531813) (lf 7084324430306089467934) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 738675560435449868) (lf 12953575607) (lf 12953575607)) (node (lf 15638257831) (lf 7305739405685070168100) (lf 15638257831) (lf 15638257831)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 954852741401444376) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 7527136360068471586846) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197744825) (lf 1071941932995690510) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040960235) (lf 101160438923312) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111941) (lf 864790095440904244) (lf 110512261111941) (lf 110512261111941)) (node (lf 90673421238059478307651596) (lf 7822239236948668891180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 891813891691561016) (lf 128106595147913) (lf 128106595147913)) (lf 1135041812513849524)) (node (node (lf 29139004465171) (lf 6420169582758764707864) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447589) (lf 900818886755680308) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272597) (lf 9445777875628221857800) (lf 6510272597) (lf 6510272597)) (lf 3277079)) (node (node (lf 828746454143238280) (lf 92369446043676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516139) (lf 116561655005256) (lf 516139) (lf 516139)) (node (lf 1892581) (lf 15838576688) (lf 1892581) (lf 1892581)) (lf 3359055))) (node (node (node (lf 10000343173) (lf 878296495940796446) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 10603905054) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 891797948437413910) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 1153056753127964720) (lf 15906676941) (lf 15906676941))) (node (node (lf 42333143932939) (lf 954868679756505152) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060971) (lf 112161729380396) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 1107994370387132486) (lf 59928820162573) (lf 59928820162573)) (lf 14020102025499227619388)) (node (node (lf 99516339658901) (lf 6715389545532692463640) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 9298167918430513791028) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 828740400520232974) (lf 1810587) (lf 1810587)) (lf 3195173)) (node (node (lf 10478020865789331144716) (lf 8264952078723155656732) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 123151745466446) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 13288210502) (lf 7047258181) (lf 7047258181)) (lf 3473755))) (node (node (node (lf 2617368583) (lf 11274838056) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402149) (lf 8264952085320225423400) (lf 128104447402149) (lf 128104447402149)) (node (lf 56630687948871) (lf 15838961772) (lf 56630687948871) (lf 56630687948871)) (lf 1958063)) (node (node (lf 13758603405) (lf 1135017065582231619) (lf 13758603405) (lf 13758603405)) (node (lf 26941189365801) (lf 98967723868206) (lf 26941189365801) (lf 26941189365801)) (node (lf 100949364644900102929465414) (lf 81372987424776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 135255903944894)) (node (node (lf 30238650343447) (lf 7527091320773662916632) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 1135007169977696310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 10066984982) (lf 14832738461) (lf 14832738461)) (lf 3244337)) (node (node (lf 303139) (lf 8265096193911231774748) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 129752774959212) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 8781397866791225835556) (lf 15369543845) (lf 15369543845)) (lf 3342697))) (node (node (node (lf 9740061028098481635332) (lf 13087637548) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11611234443) (lf 11274993704) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 1044926383417786406) (lf 44535120453641) (lf 44535120453641)) (lf 16577880243)) (node (node (lf 11745353871) (lf 1008922877850550356) (lf 11745353871) (lf 11745353871)) (node (lf 16308920467) (lf 11677581358) (lf 16308920467) (lf 16308920467)) (node (lf 5704818709) (lf 747672308155727880) (lf 5704818709) (lf 5704818709)) (lf 3449251)) (node (node (lf 819742003801809030) (lf 10201186328) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 101717107974297) (lf 12885540928) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585337444088922192) (lf 135250937036836) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3547567)) (node (node (lf 125905424130181) (lf 94568603549726) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819292335) (lf 882790748511567884) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 8707755005684329529380) (lf 16577781959) (lf 16577781959)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p25318 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18041a68ede9efb01ec75f4445885e11122c3c07703d20d6c2c34eb183d23ac27bdc51908c93d660f08f589d630d2c75847b58bce1ed27bcc0751d813dde2df85e10c113d8e3008f628fbf1c3c3ef86088d531aa404247e9833a1fa2236c43900f211b27bac5570a193d3e21c8f4e8fc31fe43f04f73803e04023adc1e10eb51fa601f80a88cab19543a587730fd13d8637485730b051dae404876b07491ee61fe86eb08511ed60f0823d1ec11e361ef832a8a671e343fb87b50a65144e0f48eb08a1f143c29d85128e43044427f81670a661c843b987b89ee317cc76f4457886e115a7b7c46301e61c5c3c84f6d8ab6070a3adc21305d61d1e3ad8746811312840444f6b869e05f27b2c43700923d9218dc399072e1004190831b077518c630e86309ed319fc1dd4f678b5a16bc0124f65899211521acc67b07750d4e1a98359077508b60f4822c8113174430d4087880e0eea000c087000202227b1c34d04593c6e217802f08893ba60cc8ee88f0702ec08746ad8e4e1cca354cf1b0f05163e356858f0d513d8616182129ebf0ae408045ed886217b428b84649ebb10247adc57703b13d6616282129eaf10bc2e384fd08893d5603d8ed29ea719e42ed85b89ea313fc2224063867e018a386c7c50e193d3e037846c9e9b173c30d403783be00da031c1e100c53d2e1fe8e9c867b078419e8243042a3c5c30647498e921c5e3f887169e93004400681769e8f00340bc40638bce018c10a44678872119a38fc7e70e3d0cd60fd814f06630cd41d483309d6301ec7584b1b83262c6c1e78a9283270f141df83c11539063e29c84030db505fe0c9818f1a8d05ee0bf801902f53d161b986a49bab37546c083151aa133ce66f8cf3062a338a7a1c1e7008e0812352c95b06f22c622c0c11502a1153e2a785808d3f1a942d1869e9e831bb42c14f3f90061d3e3f5874e9e7b17943054f3b84f60b3a79cc5df04193cde33c869c9e6b19e42ed869c845f1004202822e9e670ffc1ae4f31822a05e2797c7990ffe1e823efc7730fbd07ce0ef8033053207ca796c14d065d3a360d98e8d0a993cae0f485878c0208ba2c2c5870a7216123b8c3a50efe1dc23b4c7f50ed1071e0d881c69e5313cc3404f2783d609fc0124f1380b63c4a1c3c387071a0542792c5ef08c710c42314f2385ea0eea790c1e90bfa16e278fc7d10e0d3c76041873f8e7e3c6e3fc87088fb31f643afc7f10ebd3c6630482131e2f1f443ea475b8fee1d6a78acf0f0f513c4e218846301061e343fb87069e230fb420a4443885e110a787c7f70f1936766ce8f0f1b1a08cc6bc4f0f849608fc6b64d9d9ade367411c8d829e1b14fc2a584cc9e17077c0f94f09885e16fc24484428197032c3898740806f0c3c2e0803703e93c1e2df848d0c153c1634b86cc9e0715dc20486dc9cef100473b4f018aae11242664eff835e0fcc0af81d09dd706bc1fa80f103a51a4e1f68eea8d1b1a4c34685b89dfb0f3c31786c09df715fc20c87cb0f9a1dea0ecc1b303b11bfe1fe86dc8a031bfc39a41bb835a14040dd46f78aba1b3a0adc6cd0d9e19e42ea85b882ab0554008815a885b079c02085dd064a099c105442b885a0e9c21546f580161bdc37a4ef98c4612d2237c079087217fc2374ef78b8207ca77ac4030db13bce33c834f0d653bc617e83ba9ddf155c2684eed85ea0d7a775c3c508313ba608a817c9dcf10dc0f3804f00493b96772860a8fcb1fdc3f24c1f983e1532772cee10fad3b8e2ef804f08a91e263e287889dc31fe439f4edf8cf21aca76ec30307251d162fa846a8dfb1bf43a240b9836e02e23dbc7e70f6d11a621c846888d710e42354edb8bf6180c16b4ed388723b4a382c73b0afe1c143e74ec9803e0602398cec90e613b662708ed78e021cda76ac22f0bfa180436f4ed38c0611aa768c60104593b3e0f4822e9d9b04540bb4ecb87c207123cfc56909c215fc3cf8ec990121f1a763c14b027200920a2c135028a0092762c27d05b507162ad81c49d87155c2854ec1887211ba75fc4390c0611ba757c1b11d5d3af60f48603045d3aee1eb84288e271fc43894eb987b210a275bc8090f3d1c6e3f3871a8fc71fc43f14eb58cf21a6a759c7f90f053ac6301822c8f4b1c9c3e447018e021e923a6c7ff0e991ece3fe87c88dff1bfc3d94ea783623a9a757c55f07ae071a756c7890f8a1d0a755c7630fea1ca2753c5611d4d3aa63c187f90fad3a9e1f281c690031d8c3fa88009d4b09f416b4ea38e062012750c3d508453a7e1c684229d3b0e247344e9b83d607b41dd4e9984fa0ad274bc3ab05ad1afe35a86be9cf70fac73d4e959d06105a749c7770e4f1ffc3934e9183ee3a3e1ed82ae9d1b04640ec4e8b887610f42a64e8985ea3a1e13e83db07753a160d681ba9d071ff43bb4e8187ba04fc20d4e7f859e0e8c1a24e7d8422360a73dc2ef068939e60a381a89cef06cc0b781d89ceb1cf43e8c7f70e8d1df6382877c8de71bcc3e8859c8eaf1fac3ab4e7396960d9c590475190121d42738c1150049076e0d981da8ffb1ffc3fe4e6f8eea39b640487308e731f3439c4e6b81760ad21c3c3871cd30f4c2114e6787b60ac2732c5690ad628ca381c7030e5907160d881410389398e2d885a9083b06cc0ec816f0d65106e0d881c4873710741cd841a9cc306b41e181ba9cbf06bc2b583ef03a1) (q (ReplayFast.packedGroup 6 0x1ef43c34003800634b2152c383084502c61528621016118361fb84248b1f00d425e84ed0f561ea47598f0f1a79128e17a832a867f1804115433d85fa3ca210bc2850b7103d62838458800703d422d800300da0cf42388217067e183421f84a30bee08b419b860f1ea2163c6bf460f867a000c07a845b042e0cfc306843f094635c403685f7045a0cdc22d84710b1e35fc1ad8dfb1aae062c05189868b1f01842f685170f261ef42c7460d842e0cf46b984a11af10cfe1328d78842f03d46bb84d9067a11c410b80031ea235fc28b8bc0842f136403085e508c63c3c3ea8d6f0b1209546b842158c4a02c6058828681eb35d4001806d1d7d018e1fd8428800734b46b68d7700c637b419e8471042a12846b78d7300c23ce43cb874b0bde0b0c10b833709b21e4438b80f501e6000c3c78eb31eae355c19f8d52842b0cf423880631aee35bc10a823f1af103d63f380f4856f183c4f740639ada0cf46b1860d067a11c46bb8d3b00de12746ce8d7900c60ada3f3c1cb0fce085a306c7f3067a11c46b7860d1af137b6051833c9ac7127c6ba4d3b9a76358a6f3c23f0c19358e6f4860d1bf9354e6bf8f711af91ffe30784ec8fb7100c1dd47b78756071a29ac3270a1114c63b7872489fb17ec760421580be1ffa031c05d0bce18346f385bf1e0e018c10a87d50fb637c419b87d10f6e17fc1098edf059237bc6f684fd0da637cc2be853502c614c215bc60d056e379a306c60d1e310ade2f3805f0b7e3c1c15b82150faa0cdc3e88f191ac63ba46a9460d8fa218327a9c4091def15dc0ed4a6f8276046a4f7c0351ded171e2e38444926724cc537816113dd3b5616182129d53010c73dc5d108a937762f9861a8f5b0fec0ea433d9a5a37dc6ee833d0f5a35da6fdcdfb1ae937e617d811a9bbb37dc6ee47f38fe637e46ec823f1bc937fe2858b998a8e13323d6cd571aea136428c8b988c1f1eb43c2460d8faa162630785890c1937ee28c8d569bef01bc2344b4b974205945a54ddd9bba35da6fac4b30171376e636854c867b0cf401e810a9a7b110c2c484629a7737f46ed823f1bd116ee7548efc867b01ac19e85bb1a7609b46b845bb80d60cf42dd8d3b9ea602a22ddc06b1aee0cf42348ed5021616ec69e82611a7613646fb4d3d846211a46bb8d3d09b234b269ecdfd1a7a376c6f485e71e321f443ea86091dfa16f46fd8f651bfd16ee0358469046239ec1308d3b1bf237dc03085e508c61e4478787ad0faa13b43048efd096e16ec22a8df49cf708c42348e7a9ea7066c6b84ed580d63b546bb4f458756106a78cc05f0586179c1094efd8b7e18223e9c5e508c63c54277433d9aee0cf403584691a5a37746ba84d91732145c6bf87d314da0d6c6b6823b1add1f4e11882651cf50cf60358469067a1f4c6968d751af213645cc8a6d0a2e090c6bf835b1ad93bde25e8f08867b3bdc03584691a5a35d426c833c9def01ac76ac4690fa539ee6968d751ada35bc03085ef05861fd63fa8eea88db175c22a433d867a08c46968d791aea01842f284631e1e1f54306433d80d611b47698d2d1af235b46bf805f0679377623d8d749013033401247ff9e7217bc16187f48ff315d40ed47f78aaa070a3a4c0f30e92084a3fac7970e96084a3f9c7f31bd608ec6ee47f3848609546eb47f18bfa08aa3f5c48708f637ea3f3c33702f51c6e38d800a8fa7124c23d8dfc8e43062439047cd80d211aa19ec5e706791f2e2f38f188f6b07a476a405580aa1ed23e2c4371ea51f0e2058f448f83077c77b47bf8d6a3bf20e6c1af0399074e0d781d28d871ad436141f583be07d20dec1ad037906fe0d681be888f10bc223477f86ce39ea0e8c1af03a1073e0d781ce842f078410b446588621192109c1e104251b0635a86c08e771dfc39d472f8efe1cba3b6c7cd0ed91dce3e687ca8e1f1dcc38746fb8f8a1bea3cac7c50f291e6e3f5879a8ec71fd43b147618ffe1d8237cc7ff0df11e663ff87988edf20243b7476590121d923dec7e70fe51eb63f887ac85e71fe417947118ff21c42378c7f70de116763e9859c8a6f1f0c29b47bb8f7e14da3b7c7bb0a6d1db63e085368ec31ef429b43a58ede0e9237cc76d07490bce3b082f280171be400546f18de2002a37dc6fb00153ce62f7806709b2118a792c1b11ed908be0f4822e9df3079c79c41f38b8a07ca775c0671e4910ee21d8ef889f315c47754037849e00da08dc1b502350a1e0f58286845707a4115422983d208a225ac43b096907060d881c0838706c40e141c983620722106c1e70419082e0f3820a840f079c103420983ce0822113c1e9044d114e21b845288b310dc22c430183da0c0221ec43d09f108160f3820483af06cc0eb41dd836607720eac1b303a93e2e1e886be88ab10dc22a4451886e11421adc07706b511b62ff846c9d7b01ec75e4ee3886e3b8a69bc06100ce34da7c4c3b507620d7a78bc16900493b4607b8024856f123478b42158bce0784768821485670acc1d582b69f0f12742354f19847e3c627c2c5fb08d5018e2f18ed100c53d962eb8f649d130ffc744472d8e5a0e943e6876e9ea301b41308f628e971dcc3a54f1983c20b1478c4f1780723c1c7548f509da33c5c305435b83d20d6c7684f3d8b7e3cf27c1c1e9069a18041144f6383d23d8a7a8c42f0b7e3d427c0ce9308253dee2188f7a9eff) (ReplayFast.packedGroup 6 0x9ca25cc3ad07720ad412d8c81180e19440db81b3086e10e46568cb9006a17bc03384b918e20a4c2e582331e16138c39e44b9990210e465c80670bde10dc65680350b4a06dc0d98209046212e4668826b17de11e4041870709c71f4476a82131ebe307225cc231190210e465c80670bde10dc656803517be0ee40d581b1076611dc2df8cc30f121e54222844313de118c23284b909e215b43b087a109c603ac16182d51062031c4324cc38bde1f746b98cc284b7152c0da853f036e07a4012843708721694269825b180e32b465c803520ea31c4104823104ba097c5f78cd10922016c2f287df8b7e1f7a83ac437195a0a4c4379073897a330a3e5c437195a172c1498035087232e4426826517de11e43e55071887232e421b8cad08ee092c3e0886b109a1d0c052870d17de3c7602d808284b714fc2a5843709a6021429f854b086e134c14a886f04b62ffc25d8c0284b710dc12d47cb80b63c72303cee10fae181a042c5a5087210dc042829710de096e26084bf195102160da81b117fe30045fb85c3041208c412d825d04be2ff45f08c05005e124402d85e50c121f5c3ee8eb30e1a111404284fb030606340a98bf28b7b302460385bd075a0ee415a8bfb036a0ecc0db8bf905ae0b14837829517ee079c773802517fe10e4600806708ee1f2a837c1b5036e21944318024a0db0a545fb4f058ab20f7c78245338a2e14cc2f6506b818e06f2834c219070a09d2833c147071606920ffc61904e6079c01281ff0b71419631c863f0b713e7e27380c7037a3e7c80150638dc63a54360506187d60d0420b87798ed21de282fc1eb03d20b5282ec28305b5416e31e86370b71416634786950b71415e2d5859f0d41415625684a50bea3b02829c40102de0752828c40102ea0752827c21905b141362cf85a90c9e19ba825c08d021941261f286cca00f1584803502f8ac240ba81fc3c105c240fa823c0a1021d1a8e2d886a2a08b177410650318ac240c2821c21b04dd2da61c2821f04dd0b762738b6885b30b741d882d8a0830504792501f87ba407a81fc27b053d40f605d8106a07713c43b750398dd240de32f9032a06b05042854f8987fe08647c482d6a067101c36e5031827e40ba7a0c0df1d4d154e2a98f40a05f0f9420d502d81be070a815c79b0e6d08a63008228a0531a2418b50278dc210aa812c3fd08453a7e1fc8e9e884f0f4c1c48426a04701cc11350218142041a80fc13f03813efe08e8fbea03b0fe474e501b879a3e8c344872f100e402280cc67d0879405e1e98fa4a0234044167501580ee089a809c5d9040d404639c875886130c240df500f84320b5a806c6ef0855402e2ee85d90da13abe06f8eaea01318bc361500787ca1b3a802c3e50389400e25784c4a00308847994fff8d5e1ac431dc6410c7616e27fec095021d0a961fb82a49ff70f2c34486be9ff307dc17b832a9fef0f8406e81c1026204f404580a11e4e3f2a7f8c0d91fe13fd613e840705b53fce0fb832a9fe3033c0124fef83ee09ba7f6c54309a13fae25984d1099a3fa62eb84569fcf1db44024fe5843e0d7220ac4151fc73a0c3604fe18a1a151c2684fdf81c2043a7eec4af09853f6e37485849e8315cc7a048018796200435f4fd98ed21cd27ebc5fd04513f5632f840705ae3f4e03982da9fa313d408d4fcf846e382a3d7c72f0f5d3f363fe86be9f9703740e082b5055e04f42ec820a9f930ff41ea86e708513f1e1e886290d813f160fb832c9f870f547d24fc181ba3a9a7dfc683065d0d0e10883429f7b03740e04fbb811604027dcc4af09c53ede0a3832e9f6b01cc0124fb38c8a1b3a7cec10b021e0abc03482671f393ec632380e105693b5e76b84e29f5f15d473b4fad8bfe119a7d5c1231d09200640083169f530ccc1da82b09f4f053420d4fa587f210a2185c30b05413e8e1e380c7025a06fa7d0c38d08551c8e2fb8228832b1c8c0ca4f9f8f361caa7cec04101513e6e2ee82069f3303740e347238e4e1c8a734c3f706f639a27cbc04b04093e5610c82d49f27174c1034f91840e08142cf800d04553e3e2aa81c69ac7172c6b14f8d8ba60104104473f848e358a01cc18d00721cfc0004e7180e239c278ecf1d1ac5189631283ba8f0f01cc3c34f7380e23dcc0c04f858bce17043044f7b80ea3e122e3c5030b8d1aae03986aa8c17179c3054f71808e0822783c5df1e0d3a260258e889edb19ec1804f5980ee0d2c1164f578092114a7a8c5c11ac510ee2ef804f08b102ce059843a9e731ddc20b4f318bca12140168f198b821f7a312c625050d3c1e02784568fbf1f7c0414ee5888a110c27884c50f361eea696c25f1a593b462f58f589d1309a42e98dfb8646082a6f6c3111bd937c62e584429bdb17240fa4d7f8962189a6bcc2f506c135d60418f1f042535ce23e860894d712f45354d6380660a4c785403980720c3c0fa47d98bba082a2c4c2e90fb216226abc59f08d5354e1ed8e989a7b03842674d3b8ba608223e9c4d90fa5017e02f82c30bce1d6a696c5f70ba608b4115820b1d1208223fac5df04151fc62ef82088fcf010410247bd8b823b923c9c13f07ba157c20d47678bce091410944d58ece0d12267c4cf0a7a13523c7c5ef00ce0b1426b87f48f0f0b4c2fe8ece8e9704547688f308d570b4c3f845bb8b7627ba33bc0651ef5183e33b8f570d56))) (q (ReplayFast.packedGroup 6 0xb0c52a888f107f025c01247d587660ee43c782d50a9600541d688e9055e316c0878c4f010a14fc23d883f099a1f5425e884b10aa0a4c04c8ab290ab319469b8c0f0bde136405582c31edd212e0da81b7004a21b442a88e2907f0ecc1dc82d508f606d40db8043004a20fc60f86650f2a212c052886910aa235242bc4d91819212e425885710ab0a4c26c8c0e907f221c0528bdf109d1f566358c1518f20a4c26c82c315111e3e00a83ad077223a41578c5b021e313c2a5853f17ea084c634878f099a096c23e84731955096e3ca825b0132025c5358c5684b71e540da81b704b600923c7c795036a06dc021802508f6096e3c78c490526096a3c7c86909730a4c624421387720ecc5f64015875a0ee447482af18b6313c0428545076614fc21b8015107e2ffc5fc8bf7097211cc03385ef00761e3c60486650cce301477e87d70faa3acc77087d11e1e3c243e082131dd60b8427384290b06231a41fc88d075a0ee447482af010a152c29f8437099a005462d810f189e0ecc76a82d70cca1e5441f885511230a4c6354855897a11cc46980a510a922361dc88e9010a152c29f8437099a316c62783b305aa32b44468c1f0cca1e544488c7f18f2179423e85ba912317bc1618c1508e6306c11f85ba911b223444884bd09b23052656cbf917e21364161889091d3316c0db81b51dce152c29f84cd03ce043c02080251946313c5fa81b7036a079c02080251dce315c29f8549097a11cc46980a510aa312c11f823b18ba314c744850b184613fc4744ca388723162426c1b5036e212c426802484cf199c17482eb199e0a2414984111aee3284020826717c932066408c008b1f15141d986650cd61b72003c473006a13b42c787ab000e1c440644c95871609ba640c4d7181131c626b84ec98d319940424c0798fa31e463284bd05262aca129c25319452fbe2f986de97db0b5c76a453389fe14ca5f5ce751da107be5f5849103dd2fae5f6848917d52226653888918d52f862d8864e9113016c798487f8106016c62c486b84963d42418c61f1e41208611c8c66903f06d429f8549036e322c29a8c270a1613fc0c48821103e009229ac1b5036214fc2a481530a6a05423efc1b5036605e23e5c201055d1cf602d805900ae323463b8eb11871134e118825904a232246fd8c66898306d40db8f66810b313c0428c5e80ff015c0c2807e869702ac0644085875a0ee415a80850b7a2f8c1a5804318ae14fc2a5804309a60a5c260434b8a9614fc5f080430082134c78e834a8b7b01f408744c189822afa1a5c86b157d0b4e0db81b305a604020ffc34b1e9106360da81b3030606340c28c69186a0d2c0bb41ef892e32a2042c3ad07720ad42a581b5076614fc0db81ff0f96079c0f78ee717ca35d401284d308721cf43ef8297010a30245ff8c0117f216f416b82c5180a09ac30c8be108f222223efc4390a7e152c26983b903620ecc6038cd7195a32e43ef82d719020b1444680c710611f7e2f480350462097412f8bef19a211e402d87de8e7b317c1d683b9056a14fc2a581b7036a1f2c77384d303ce00946ba81ef03fe0ecc04282d70e791f2e0ff83ad07720ad40da83b3036e32546618f1d0f960b5c0f4887f00491f2e78e81b5036e41bc78f873d19ae31c41628033190207a401285ad20e208ac66882310f951cf683781b7036604040da81b7183e07a401284370e793c7e83781b703663024163810117e13c7678e906d180d330e64a81ff075a0ee415a854b036a0ecc29f81b709a610dc01281e905ae3b5460f906f1e3a330c6034f1d85260a5c6384c1f983e0b1c1618c82983f152c2a2853f0a9230441628c1e9dab06dc0d98100992b07fc1d683b9056a152c0da83b30a7e06dc0d98c9517f6325c6338ed50532134c21b802503d20b5c63b906f0592040460941ff875a0ee415a854b0a7e07fc64a8bfb1aea134476acc67053221b425f8c8e9aeb2fec64a83ad07720ad42a581b50a7e06dc0f38ee717ca00942698c8b046210e426085c3006a32346ba88d3088602943c58be90e1e3c726bac47708f2324c1358be89a7731e41618c1499872fe45f88bf705860a548374be5836a06dc5f244b984622fe4119823f17ee34ec60241ff89720eb41dc82b50a9606d429f81b703fe0a5414b8bf703ce3b9c01284d317fe10e42d28c01041221ac601847311a6029430c84a6983b06dc0d98101057235d25f3cf1f010507fe25c83ad07720ad42a5853f03fe134c435886c97cb08240f385a5004921c61e1886f87de105a436c1b5036e21b4437802490d721ac25f84bb17fd21ae60184c1195120fe0da81b704b621c4012887310de20fc435487190e221b4434883f89ca316a39ec1b310e621bc41f80f1182a13045f8425b836a06dc12d8025014a213212dc0a5109507fe1d683b9056a096c0da81b7086e3b9c012873d17be212c052884b0b6a16bc2db81b5036e07fa5efc79509422196432823304922f9a432cc65047a2f923cac795049608fc632479598de08cc63f473d836e06d421b80250b4e152c29f886489730eb41dc82b504b6152c0da853f036e301c64084b9004a079c2d38c71052608cc425873d195a1e54432c4d108a91e562da85af0b6e06d40db80a503fd126e24e849b04e51cf61d683b9056a079c6388c070526152c29f843f09a641cc43644e3814a) (q (ReplayFast.packedGroup 6 0x84c24e40158006314c11d8c4e800708c40018183033a066c26e809903d23d8c43485030a6a3b4c00a8c3318b2308c62b8c6300ca14ca29ac1e910d2066c0ce81b5036e11c404e84c1004a08b421c833718663164611806518ae146439045038b9a17dc051861a885b040c0034099800608c404c80a3085913760018231012601b404c842d8b9a19946ee83b30a8a1b7a001c23107720ecc29f8549000614d4034806d00de01ac16a8c371872302c61f823f04660b0c6218c350cca3e34744842d188a1d246108c470a22137461e850315f514d600181b5036605e4619421385561e3a001c003007b003401e800680071d1411882130f7a01a4036806f0f121f3429a873f0466000a3e6c6650b9a01bc03680690f9a023c6ee47bd84261d1411880a9000e040c3de8789093e14d439f80030466207a3dec4c104620ee41d9822b05b6000c627824b0cca3172109c7450462084c054886903d21ef2109c5d704620ee41d9806900da01bc16a87bd0f1219946ee80030f9a08cc60f8c7d182231ec64382130f291f361d983b905aa323c6098c8d18ee325c64c821305921e5628d8afc8f131e543c447bd89422f7c3c4cc93104231da3a2c2310bb21d1410447498942191c75447458556001c04783b9075a3e7239fc5490a7e142c63d8c79184a146427f818913011c6e23c84628c0f06d40db81e900f60092301c2c90bd6136c3a44497846e125c2f38f188b77136462c45b380ea3b5225cc00d02010ade039810084cf0f44360425d9cde105a12dcc93090a323212ac3b30a8a1b72109c4db09b232ea0acc7770825027e23e87d28133313c62e823f189502160428c7704ae31fa042c23d048a324a01ac71b025d005601a848d002900d665384811955005623a8cb6800f02140038035002a19946604015821e00540f48869006a32a400385fd189e02140da853f0a9206dc04c809f0bb201041058025087232cc23b815904aa32847b18f59085a0c8c6668c41199230b4288851b0a062f2a0acc1b5036620f442980a3101e05e442d81611881027e01a8c03189e005400380990bfa08ac15c810f010a35dc125886b0e821d7c1334099821e00540f48869006a32a42df8c03189e06d40db823104c209746508d770e7e3b843eb8097004a10e465984771e7900d6087801503d221a462781b5036e2fd404c823104ca097401a8439107d00d604f8cab18de32dc25e80350526172c78584731d5a110a04fc54b0a8a14fc2a4809f02b227bc2dd878b0bca1bf44358dda82b3329c63585e50f7a21aa04fc47d0912329a04cc015000e1aac0854007821e00540f48869189e06d40d88213000e08c4130825d0132027c5fb8c0518122ffc5fe803b0b8212247bb87d71d663b8422281f5006e13ec1818bf3007e056204fcc4f021e00540f488690426001c118825d01320eb41dc82af0a9614fc266809f056e16cc25c87890912096a2d9c54b189e043c00a853f03d221a42668213000e0eb41dc825d055e08c404c8085012e16ca15bccb718de334c65584d7052612f455c409f83d206d40db84390c06009404f846a8133300c6548cc5198235dc6b185e10b7e181a003cc5b189e043c00a8213056e07a443481b5036e026402080250872001a04ccc4f021e005410982b70a9614fc0f48869099a02141dc83ad055e16cc3a28603013211aa3a2c54b0a7e13343a28ab914961f3425e8bf7049630123e6ccab049631aa3a2cc810e8a12f404c8ab308e6122465b4745994e135c65745b3836a06dc012886d0b4a16cc32788730ce6139c3768876856f0a243c782b70e891e3e0208be4856f07a443484b9056e1224602829318dd0ade0f482b71d7e1e2215bc869097206d40db845b04b62fdc6028c810496216453680990049096e14984bd18de31d415b8c708427043c00a8c4f04ca084c1448f8d04b51d1660182931aed12e64488bfe84270ee41d980150bee043c132822b05b607a44348213000f316c5fa8c5918c2315c26b84bd000d1276624824718a5084e24f87cc802b1d1400a821284b712e45fa40158e8a0054087825b18b212747bd425b989e043c62d88e9075a0ee4157801518d2152c29f84cd19462fd462b8c5d0912096a3c4c54b0a8a14fc2a48c010526376a3a2c015075a0ee447482af18b6043c62780850faa1d1460f86650f2a1e3c0198293105e21ac3a087430e261e2442589ef1a75212e2eb8043109a029422a84b70696305c02184c11f0d20be60d82c318fd1e3e63282c3181d1d1662787d507660ee416a8015075a23a4157810f03621d142d78863105e0a4c0638c6d11163e1c786474598b6313c3ea83b307720b5400a83ad11d20abc08781b5036e21a44258ca308e200943a287950f1e0a4c635848918dd1e3e04b8a488e8b152c2a2853f0a921e3c3a2885490d306d40db843700860092425cc4f0faa0ecc1dc82d5002a0eb447482af021e152c0da85450a7e15240db84cd19460094425879510d2127c42ac85518f521a63ca854b0a8a14fc2a48745180e21561198dda9097026404b8a508fab0ecc1dc82d5002a23a462d810f189e30045fc8bf117ee08cc1618439036a06dc3c784c1004a11ac052884e8f1f152c29f8043099a026404b8a5514a21394529401591d2316c0878c4f077206d41d981b7002a1e3c16a87d517f22fc45fb823309b2) (ReplayFast.packedGroup 6 0xc960278ef8864715dc78180f31cee17e435942eb9f0241aa169c4171d2641aa155c41b038e02bc763425b87a21c9c3fe8e851f7e3e2a129c12504770f44742422f84323cca109c0dd203d07fe37586fe83df037c82041df82be397a0d5c3b1074e0ac2055c3dd038900d605580310069065e2b7816103a1063674b8424830b03ac0e941158dde3ae207ac3ff1f2903ce2bb84090db502662578536811f05bc200835c810b0ed41d481f70561020e16b82db015e3ed2040c3b1074e191c15a407f8abe071a03dc64d0ded016e203865f0db1015e0fb827680ab10240ea403d87d60b8413d8413074a0ce41654039808e0aac106403786920e741a3402d845e0762015c04d01e900a60358115032e05f200ac07102010006000801517c5009e1c6826e802b0054034842c802b317c00a802b00da0234035806f07660ee416a84710006317c0148f65005a32cc0138c410a32295a016c0530006317c23d8493182e300463d8cb7015619943018cba805711c401e800709823d94235802998ae11d462c4015807a000c0da81b7005600546068c5b005a009421c85bb005100b66278c0d076607a482f88870586312a00ac03d036a06dc052802d004a10e400a402d876607a482f884f189630341618c4e80570ee41d981b3011e01b4035808d01160b545288933187230dc1618c0a805306d40db88d511ae0092013c029191d005642c8c5b10ae3162000c0010b1e317a000c07d18be16f400084711eca07bc62e400198ba16f462f81b1036e000400a8027005e00b40c28212802b000402d85bd002a00ac01b84390c0e0124654402b8006014c03d802a802b000402d8003002a00e4029802b80ea323c0158c7c80730054000803798fa016464780030bce3074015cc1917ce015200ac00300b610e430385bd008a011c2df805700f6000403e801505a6043200acf77198900062de8003002a00ac0068049008a011c0408c4f01320b4c01b85bf00ae3ddc77e8c751862178c01c8cdb194a0d3479582b900fe1e143c5875f0e1e1bf4175800103ea102c0c18edc80ff3ddc2e38f7f19b1015e00687d70fba3acc770870d088a020c0008057030601fc3ef8c2080ff02140c64037836631ac61485c1195e178430487d70fba3b843868037000201fc64e818303fe30f204cc07d0219021609381f4810300ac006801500060204041800100b2015c0c187df186d02062de802b008e01140248013002a016c001870d0fba02140408059092d020638687dd0e123acc21c800318be31e40408c250c3e17ec2e38efd190a178c2ea8c870cf216e2042cc6b18ca16fc305402b802a016c21c85bd0006317c0da81b70c0e00ac25b84c9010a03cc04187090e0e3acc3e882531e1231ac63c81e700aa009403a809881e706d40db805300b200940f38c64810b16f400a802b00b610e43038003010a317c26484b700061c243868eb30fba3c247c28c788057016c21c8607002a16f400181b1036e03a4144802b0f821d0c386808581060164625402b98be06dc0d880e9055610e4303800318ce319402c85e701061c1c38687d10fba01543b38efd0109005602d84390b7a01f40018c5f036206dc013802f005a00ac0798607002a13240748289055631946f38589010b026415c85b2802b31ac61485d9002a0aac106832304e9016e2de807d18be016c013802f005a02142648c56810b06c40db80e9055608ec635405b8356077c0018c5f1966016c04187091d66096c25b80850309096e001805b01061c247708c5f036206dc074828905561f046bb41ab83be000c0d5870910fd06ae05d800318be152c0d885450a7e15240db8eb31dc2096c62b8f09096e03a414482ab0f8206ac6ed425b80fa317c11dc4ab1ec9077e0238045009202ec00181b303be1c24041800100b6016402b8183194e30ac6368c7b187e16fc01c81ff193d077e00188891dc23acc0018c5f0b7e111427d81ab185631b42e381f5197a0c0c09385d500021a8438686790fba32fc2f18efc835716fc21780030356016c2f280831e261c1c3868f0f0fba119411d86b70d722f740ef86f284a712dc2648c8f1e12322a079c1b1036e03ca11dc56d0bca16fc6b98443095e3b92109c0e9055635da0c2c4c9195102660d881b7182a026460740f3804e00bc0168c8b18ce026626482ab01d102162df8442810331fc6418f7718f100a663e82c31831000e62f82310b1e000c0428081002a001c03d82310b1e000c0408015000e084c042807300ee0ee41d980f304ae32dc6218c1b030a00a404c82db19a633541638794830b32dc26c8cc081e7163c00180850462020400a800700e601dc6468c130476136464740818102324c1288c668103095c1248c6e8007000c5f140298c3e163c11883b70a9202142fe82131eb208ec12b8249196e306c6218c6f0862016c2ec8015000e301400e800d005202ac790820b04120c8c1928289185e1a040c281111f060ae407987150e2e1c4437a87910e160d2c2c9871b010212dc65584711dc508ee2c782130462096c61c8c8d19261cf412885e518ce118c2ec80150f2e001c5fd870f001a00a404084d3030a309a109c21304b2095c644421384a6324a00ac047002902661dc83b31f063f4c7b1406590ca31dc633823717d100562ec82ab0411000e00a8c4b00da000c1188c4f000e)))) (q (q (ReplayFast.packedGroup 6 0x134a62fc1f9013609da62ec77f0c11316e0f381e904e1309e0968c2686c30bec1b04c5987f6315e1ea842898a70d9c59e429185221daa625c6190ce9311e30c84490959221e44382ce988b0fec08a4c439cde16fa620c0f5076a08ba474c6eb08551dfe1e8877e85a30bec117425985a223a2047d05302de09640474c3f8ba6082a0cac123032930f62e982b29877305c2a38f008eff1c9c3fe8e8506263e2a3bcc7790efd30e609690288ebf17dc3af47798ef2104a61bc3c9025a3a1261ac77718670fac20b45bf87e616fa618c59f0d391fd63938e84809f013c3fa4c2f82ca15bc1a28fd903a130b63b187349857173c34e4c2998522c3c1b98b4698530da41b68b16984f3aac18b4bdf87a22f7c24b47d9856a0ac402387d8984b1b944484c238d5a1272610c3f90229307e1c4900c853b0f0414e429f87820a7a471c1fb11c530761ef86970ab21b42600c3dd1801010610480410655300609f8c01203d20be4178b90983739b40ae81ce9833174c2e78330947b058c0af8a3c8b6316c42d486b2982f11247614c158db2304e30086b2982307ac0f482d6981f3f641a042098656177410442a19e7e0a82606c21d05b1302e2ab84490a1105d60ba8173004901de605807705a9302e16d82d5181317f41164be987a61ee24c0cbe9068d187e2b081b1200e260430f8f0292670f740a48932980f30ec37c4c0587821062601c20f06b930062ee8f710655177619585dd065d295e2008a568bc30bd42f04bff823a40ba431c863053d24be0a1892e97fb0f4c8124bfb82760cba5fcce8308312fde7418f8a88cb12ec232424f849e382a5efc72f17bd096612c8360867f2f8c19f83609437195c50d4243848633a46c282451b552fbe2f88bee97d30c9c81749659d26105a128c2511bd63f3c686425197d209141288dd686e325941b88a6697eb0f0c5f9c1251d092fc60b89000863b0ed418e82b0930303cc78185770bf22602319c63317212fb66888e0f046e37ca5f4ccf7047233fa1b8c37116c12f9e1ed86950c961b2a0c2c56f03092f966828d11047e347a5f1c2f506b91e3e1e8878e95cb02ec5724bdf900e1b0a5eec1d900e2076a5b4c3db0292038c0e042c99b0634bc1648da095fb184c2dc4afb876a0aba12cc60100e608aa126c259049a09046b6425999ca08d4671424384b2090c1208cf084b3363412c8ce4832b0f440ca8e8486e30dc44c44ae58e06125a536c06b02f908a67eb82290db101b6036822c94d709dc138806d1e55295e0ba8fe48f2f101c3cb4a5582be0d120a6c55b0299294e25f86c094a30fac1b784168f1f3a147c5811d0f1d292e2ab8fe092cb25941bc836f14c525964b2836d126d1ed62bb84090f6929262bb8f0301e607640ed86510d4e05740758e7e8c6b0f1435f463393120de4540458b8c6a162c3194a1b8c7235fa505c147066127be0fb82b28f2f198c3308796930b191c15949819d16056a499c1fb065524be0fd83308e4738143918e2091d3195c05a48e382860caa37bc6430ded235e0a382f710fd23563bb841891a707b43de48c784fa101c32f805b0f16180475248918cbe3c0a111c2231d49223e7518496911b14e47f6488b85020eea444c16d1e2d221e20480eb1ded21fe0b48fd090ef05942b784131cde07421a1c7650ea208441b6834290e706d417b8e8690d30f444348e8490db08040a1833090d734fc8118e0490d33a8c7c54865a07e218e3a7872a90b72a041b68b6086870d0c1d182ca90b301dc11548578aee39da42ac5630a99214e5ea8523179d213e34d832e909b04dc0a4802490971a6c198483f89b6074a2c4c6190b1120f62b88efe905f2d841b7898890433a4c20c481f9cde1062326c6190c99203e22484ce8fe30cc41a4850e8fc70f7479647df82ca35723eec3ed07de282a3dac7b500e63bda3ebc2111c091f5605d8496842f0ed41d583b9042d1f4e4c28165125d1f4609980248f9b0764746817c8f8325945ad816114351ef617b80248f2f0f6c7438e9b05f216e22dec557089216f4284479589f20fd480847918e4a39b40e9478f8d060cca32cc6b10cb11e2e16b875f05b51e2620386b10d5e085a3c2cdc91aee08e46c542179d36085c1dd476787de0fac50d474587da1d123afc07304591d261cb81f704e51d161f58ae48e830be41dd41cd82ca073239fc5a30b3e1aca39ec7e30e811c861dd8e9b050216e238dc25d1dfd1c5e73784128e2b012422c470f803e05f2386c67d0b711c2e1088ce71b0601b411347098892132a05ac0b5050d1c1e10082b28dfb112428746b986320eea35bc57708121b7a0a6c14d0391196635785b88557156c155464d8432029c13a460b87d63a52304c77d082d181e32f86190cdd180e2b781d28bcf0fbc0e945e582be07322f1c6611afd178620083ba8b8f05740d145c18502189a1d9c3dd076516fe0b2856f03a116f62a384ca8b770a0c07a45b386f20e6a2c7c3dd0835162605380568a93196432e85b88a8b084c7fb418d87f2063229ac3c520c514ce1e68f9e80bf08fc02f451981222da2281c0fd20951376273900289a70f247d544c187b63f12179c1e505e512761e6906a892f0f440de4465807637c2221c3cf201110b61f08f988767156c7d3434b87ae071201cc5d9007100ae2ed802a8693013c3f843478ac2412219cc4a11d51) (q (ReplayFast.packedGroup 6 0x170e21c8cec897b10140ed42c5858a12f42aa883a897b0b1474581b11075123621c848708fa1fb2162c437058a36d475482c508fa123423b8dc8891b3aa421c82c508fa12262468dc088fb10e46df8dcf1d6611e423885ad0b4a186c33482310cd637346778d9b1b9609b413582650b8636a46bb8d8b0076019c5f58712858b3aa423885ad0b4a11f430d8ea908fa1cf421c84370cd219ac162848b097a11cc6e18ced1b3237142e1826d04d6369c3f5803b052a18c438942c5846211f421c84371b66365c6dd8db908fe135c2f4861d19d609946c38067058a1954768447d887210dc2448db308fa36da244c4730912370239ec439086e36f42398dc68c631cf43184eb985ea0f6c7f94d919b22127275ac0a309493ace21b8db49d6310243758ead87a610a2754c8dd1d5216143748ea9922a10e421b84a5121a149c7544eab87a21c9c3fe8a53092d3aa60518826897b12f425d888e9d471a0c08e88689d1715cc7454e978176223e44782669d2b0f5c7d24dfb8d2e37ea3f7cee301c20d223f6c7ed1b9212046df47ed892611ec6e0444580761112389c295048e3c2a379c3d11d2a099a004c7ed0fde1bcc3898009019139ce7398b6a8d531aa478d479d8f3a1cbc24e4e8d8be217f41394b998aae2e642884e898c8e19c2741c3ef0ad63bea72ec7771caf1c9c3fe81bb1f151d1e72b8e5d090e3932173c067058a3b443a382e69caf116c23d8e569c8b08d47074e439c8a11d47214e579cae11d472e4e7f9ae2361411b8ce89043208473045098a8e14f42844ded8aae1422223cded1d5a111a73ac3d90d9539ae11d86ad03a1382e26986ad032d37ee17a837f1f6d0a961ea82a49be3190c37286c89bd70f6437786f69823101c36c4ab187923a12497c205040e00342cf822c8c9b156c81a409f870a1932030c061013d21fe1e18ab0839b0fcc0e642d1870a0b423acc38b125d178e09a887e89ef0a142f142ff85fe13da1d6c3b9000218a41d682b4807b1d6401e40839822020a6f3c3e11f951d2e038874a85d70f341754965878625926edc9450a4e2b526ebc3cd03792ac61e68ab09b57005c00680e891fb149429588fc92cb25940de4d919d461efa6c6c3ef032d35fe393849701760f6c15a83b504b535d612d8497076a39aa38ac2f50301132626487149ae70f0c77d4d638a8e14f42864d3f879a3a1269bc1e71a6d0c7e2b086d084a30c7c1284ab187a22ac266cc01105ee04ec104414d87ba0532537c4f514dd21b617c8cd88bc306cc2f042d3879a0b4a2f5c2c50bd50c761ed820110da0c741954d3b878606f269bc1eb056134be78384ce9a3f18a4000475b8c263b3a2f5c5eb0eb534467378c049a1b28e428f8a3e863b0f6c18e4cff879a0b941754be187be416436845a38b462f8267bc3dd11a60cbc19681e71099161e35c886e805b18042c3802c99ab079c66a47058ad61c140e74b4b8a4a2d2a4c8ca1f13ee12744c84a2b93f629043178a2a81b7036c0124ce588060d72537c2f714dd336e1f7841899b31a447944cab9956149c2978ba097f71a445fd472187b61c8266bcb75155e12744e747d1808a1f4266ac1e904dd334e16f825099a30f6c7d447158bae1c52667c2f7066526ae1b2841685fb100c35782fc8d730f0c1e083c513550c7e18f86b88fb70bd43ed4ccd8e7e3ad2664cca9130e147c4c14cc5876a0eac1994cc3810a0e2c2604cc193da2e3265fc5d31bb92f8e038807317c532f611a8d6e99770f740d887bd9d361ef41dd42c7858e0b0c6c84cb98b56167c34d4cb780e201a40d24bf9878a2fe431a4c9583ee325203fc0df00fd32ce2b583ef0e6315fc39881d2995f25cc2968b86995b09740e94a0187da1a4c6028a0093db147c5c349eb995a27b417089ea995b0b8c17289f49957261c2928976909f17744274ca98a4e14b45e54ca78a4e2e32387c0170e1d32962ad842c994730dc650c6ad0b7d327e24e8e9318093276050810c99330d248098f43099d314e2ac868d0d991f061e887270ffa125c36080bb18a5189631287c094ab0fcc52a4a3d88aa143a3e9c5d90419045e08b83ba8c4b28f43e9401f803e0bec3124c299852298c52f836714cd187e20481b107ca3a6c30f4c9781c6324e09e81c0822f0d5408b477987d61de2647c19b03b11c36745870d0a992cce0928b32859f012c0d44117822e0b3a646cb3312b2148c59c4c8b871607ec04d826e859f19fc180429b85de0f2413d83f1059e1d4c3aa87270e9a1da40df829b061e0d12644c2ef185f0fcc6174c8783e2299a072c55f027a0392168c16b05a132161e283671ff6320e7418f1099030e0c2154c7f86e62e4263ec2451c1d277e09189de98f7360463ccf9b20261b2a63bc1f11add0e8e17783a2862f0efc18b40e581ca070a63ac3c50d810d0615d834094ab1cd43b48a5498e309ec1e386f894ab0bbc1b58a5498df0dac18b4c6d801e007c0ab406387ae018a03dc3e300f531ae1b3871698d30f8c1dd4c278efe1cca3bcc3670ef12bf630b8afc9807048c0a88d4487470f246138c3685db0e8c1768c030595314e31482b28cf719ec34e472d89a60fc4177872c98730f2461b8eab18710d7e5c88c5316c10bf617e835e8d0308641ff8ea489ef13dc3404c6785de0d9c8304c658c521a0c36149df824e277a631cc371d463fea630c37512ca) (ReplayFast.packedGroup 6 0x8f46f140278b4e004c01185b703ce009c1c3869d1a5621ec69acda5052a3602695c1e70d7a353c4168da3052a35f235ec6bd122d341e6a282951a81340e214824d80b207ac0f6824d0776079c6248c4f10cf0a5443d424d8842219c0f381e90499017e48b805f1145219e2108cd510b912262448d031c1a08dc68740598002016474d423f83d2079c11f405987a6219c02c4cf39a0e08dc7024c2b86ee208a433c8a303ce07a46ce81eb10f607c46bd8d6f0cca0b7c16b88968bd707a40f38d931b4608cc6be405f8d12240a02cc05910ba0f5c1e985eb00be20da2f5c1e903d616dc0f38c5b0856219c615866b0206367c6d68d7b1b1e374416a8d3506220b0c440405f87ae0f4c2058013004609b41c68387114621ec0f481e71046048c6a28d431a8235241498d2100be040c695405987ae0f4c2d381e90026008c2db81e710ba09bc1398027070e1a7441b840b1046228c0f481e719e6048c6a28d431a96016433285eb1a99009e0f481e7004d219e215866b0b6e079c6938dad1af6233c61588670622374268fc1eb03da0f5469b8d1f0775340e12482331a053a7e1878e9e9d6b0d9c61a4eb38142335261ac7c118693aa61f583ed110530e61778c389d3f0c444344e8b8792318240ac81506d60d9c40d4815902a0dbc44f4e7f852a3492738c1b107ca3a6a672c1e903da3392729c30f11451fb63f688d89c9f100c74d482d90ce2044091882c997b32f47274e518cbe0b5a467c2971af60a4c6cf429785320a5c6b748a79052229c1ba88ce9c9f07a40f38e499ae236141198d94997b07a40f38cbd1b05391e4648c898dc6245a31bc3671911189e31b8e470dba14e42a186cf0756189a723c3a707621b3c29e86269c87196477a43a386ce0e8a720c09b03f209ba71ec65f0dbd38b62fa8f789c230864776483185b620c416a425d84ba074200bc017001a38422a8c5750aa138ae1f682e1193d386620280ff03a9380e371862f1c05384e73784f89c2315d444480fb03ad007607b801c9c070f147f184189c0305743fcce6d1cbd0aa62ba87f9003a0762151ce6d09f1027615182a90775024e04e809300490116057804500391c760ed84ff874e071a234c3991b2911162e584ff08890bce03a84688227044c19d82f30e3a059a6f7c4cf064a35da01ac23b006a125a2a8c5510b050ca60b5817101b50a9e02382a706524112368c7db0d65176e02484c908b2176c368401d803a39c267bc01d19ed1c8600e872097c300745f048d3803a234a3dec01d0f7932ee00e8cba98a7007462947d1803a1f42426c01d109905d600e8174911300744444797803a1e5a10bc01d042d196600e86589bc300747ff4789803a1e22155c01d0555020e00e808290630074418463b803a18ea2a4c01d0a91051600e81449bb3007482d4dcd803a41926e5c01d20b1372600e8ec69b8f00747f84545803a15123a5c01d0e9532fe00e8f268d1b0074346415b803a056a2dcc01d0b71009600e80248d1709a465f400980121a2a037c06f1f0d34b60258d2c88a7010c2294dc58efa30ce1b38c3295fb007466a8afc9b8731c43bb460f8076183a6dfc375120d36ee1da83ab0655036e00e80d101b5202600e80d7101124e649c8a6106ea29a26dcc0111e8d36d61b982e50735361e07f90529a7b03fc2028ec499f70efc1ba8416815302a408742c781d60b1a132c57704c933e61fc8ea497e70f5474f42c7858e0b223f9c0dd055d099637386fe849f0f345f942478fe6093c123824b04663842127c265046a093a678c3fd0db124566ec8de5047a33e2132ce050472388200ec01d04ca245238bc7171b190dee1e9837a847f37cc700823f1bc512f607f84bc97d702ec0854a51879a0a5c0de491b87fa0452486c0ff1ea5241e6c68e6f10dd23fe1e18e8291fb1b8c31a48dd8cbe413a3a3c27d0c1b101c30642c589ce15fa00ec747058a0072466c0a3021920ee3219006831b1bac32f82190319209e7018e3d04663862400c4030aee0764079834f08551fae1fa8e0a8fd3191c69e479589f212bc07884e71dad1d1e413852712191cf61f186450d951c4e1f18fb28ddb0fb4209463183e20b946f246099002201c1ce86088c3b03c43ca414d81be0532306c65f05b5170e0808c9c8b5b1bbc78245a587ca07221bdc37b0c1910e61e984388983157c816448d88f233c2244cdef1bc208f467d4487814606a223ec085098110e617a837b065d10de1e28a50849b093473f44278c5e14ca208c3fd084d0b9e0ae8e5e858b10e421b8eb484d71cbc04c42658b0a1b8437682c51235007646e8439003a20ec23a8488803b104421c861d04ca170c318826d003a1cf2132c4710b5a169430d843708f619ac72886691ca6170c716801d046209ac13287131c260a54173401d803a1b84246847b090e11f441d461d886e36ca246c437090e10e46d94487803a1b84246401d803a104621c8475090e36fa00ec439086e1d1c2e1883b0fd6104400e85c308e216b421b87e91e9a143c2c2861c8fd720ec21c843704da10463f584111c5611ec716483b887210dc41d8e490926391a41dc48108f6393a3f5c439086e390c23d8e408e7b10ac4664713887210dc3f58d768cab0f543dc463188e216b42d2861a8c3b23f4483852111fd170e2e1848308ea10dc67545c38b8610e421b848f1b65))) (q (q (ReplayFast.packedGroup 6 0x154443d884b112e0b846b78c51051e104a419c3851159206e2a8801303ce00846d28d81055a0a4c14a8d291ba6190c07442bb8b5e16dc20485771cee1acc15d86da8583009c464424b90ba226c125802710963aa4443424b804e16bc0f4801b03ce3354425888507ea210c2bb88c11d8239dc45d824b06fa09c430c88b308ba36241608d988497206c41981e90026008c44f824b02a2048c1608d4299ab0fb4644c84b112d313e3728d509137226c1f48908913723241f683e90aa20a642d28551189e212c44d4c4f906e0a242d785a70b6e07b40f382ad0f8235bc62787770e420e6c74f88a298d713a477d4c6987ba01fa349ce130d2523de1df88f697ef0dcc67f4865818e219424e469b8026008c60e837d02a61e321a7c5a70026006c2db80210d3633dc1a743d783620f5c15f48c59c8e1694462491583d2079c48a8bf719e50d261a48c678096143a1abc20111a50d461ab835107751ffe088805d0de1119625d87ff08c931862ac86a8863f0f9418f46a98b9e1734364454f8ae6153a27fc1d703aa14e427f402f805e1aa21d6c011001a05f20dac1b51b8e0eb262dc2b3009e133a624c6830ff618d20c4c3c30eea1ddc73687271cbe0624742434387e20d0a60ac2131bcd1c262ab870898070efc6df46278dca189a5fdc4071c7929261ef8dfa930b173c79b42178762085a3e6c3f114910e765ee87cc807b1dec01e42ed873a0bb200fc1b5003d23962038c1486870b8c1a1431d82860c723bcc3bf0ef1238e1df8c66914f0be45fd488f8716238a430c3f7022900767ad801d1ea515461f188e4862303844c242bb8b5e07a42db81e71d6602841c282730aee1acc33486de855b21ec15683d51a6e19141ea81eb03ce0abc06e82ba857f07ac0f683fd07750aee48b81eb03ce0f5415780bb1a6e18a44478836855b212c43d81eb03ce0ab469b82b31cce0ef41f183e11192228c05d8837112e0fb4171896506ca0aec4308eb3114d0aee0d680bb03d2079c35a84970e4a1cbc4038f8b060e0c443b582bb1ad90ab6425887b11920ab41d381eb03ce0abc05d86290c8a07ac0f387f3106e223c48b42ad912e07b40f58629000231a40f387f3106e0f0c1f682e318060afc43083db055a228c630904710510afe1f68837078606b431481e903ce1ad413386f30ff620141b287030aa208ec4518305061e1dac15d82bf1bc6199c6ef4c038c52000474d488391460dd4411481387863ad23f9c3e10fe5092e419889f0026008c601881a847f220c409423983d208fc1258e0f047238ea125c2330496385a5fbc1e903ce245411982491a01242668f802691ef0fbc63585be862f0d9c177831691cb191469b48ab8dca1bda425c1e903d6212a450c3c310411e360f681e70f19220e420815f110522761938392901b20dc411880d10f5221e45583f1110922060af8d6a9097101c72846e990460dbc456434f8b4e004c01185b703ce054c4254299869e245c41b801b00421ba414c85c50202211c44b88f709f21ccc3938beb092d17162d785b71f5e1acc079455187b617121a7c823106e245c4408887081217ac2d78013004616dc374855101e621ec35983db02a2228c0918f5b069e351a443c5eb06ea228c1ed887b0aa31ba414c8f03112e19441f6827b05c215443928751110d154624e855111d5220600d802302f20a64411888106ca0dbc67288ac9103208c1e181eb03ce2424423889707de36343f587331cda228c3938775092e104c05d82e11d1e21ea428c3c303d6079c0de80bb055d20d61be8e108b8b07b40f3832d1d460caa147c1ad0eea1ddc3b58727051e375a223cf8b122d0a662b99038807701bc01d8365106e0e6c3bb87270476245a037c03b06ca07b40f3811d06660f7c6b7839b0eee1c9c3fe8837122e125c133829910f500ee7598da50b5e3354052803b00de366c6cc847b11b100ee62d866b03ce0cc401180210026006c67b815309f608c46b78d951b46367c6cb8d9b0b8a00ec25d8446904f233c4138d269057079c6ca8d71052a316c6d8866b1b59209e14b8e7f1a45077e0ef88ac903b0b84209481197ee105a2f5c1b30bd520361e182eb08261ddc3938bf50dee2392405c8111016101c37b880c902f15746f848158ad6105c4b28775017639b40e980eb0211203640e881305c20baa35ec835103a134c45045eb88123a6a2d2cc891221108e35b866901e510862b085a4849b205444e88ab06ea205a02fc1e903ce37cc7228e28804f0ff4013405983e20b7c6f94027802607ac00d81ed0042009c1ec8e710776001c6f580e8804f169c2db8059004e093443d86bd07a60f5c21088270d3a017c211826d0bd62032211c6290ce9017e211862900be19d42d7826d0112143a413c027049a1af42108059071a169c31485af0146186c33a46bd90f601640f581ed0776079c6248295189d108e0098023033a05421c3c1e903ce209a126c87b004e108c1eb83d300b207a40f581e7070e091c215866905ae093444082df197909360f381e9048e08c42d785a70c36028c1268836870f01641e983d710ba20dc4518eb3049b004c011815103ce341c411402780b20934681842b07ae0f4c01383870d792036011801302a2079c4158851101a341e0918d068d7b169c0f485b703ce1a74244885c870f07a40f3887b0d7a21745f6829519fa) (ReplayFast.packedGroup 6 0x50432680211bfe13d4279815301aa024c160c61109590afe2ab88691f1604744028ae51bfd0aee1f080dd1d310ab61e2860b0c690aae155836b06de2c62155c95b06ce25ca154cba10a562f2a14cc23f0f6e02e214ac131047d0a3e59e8bcf0d122f6a137c17503b109b634586da849b101c75241b581fe0b62001c00303690076001801c808b000c02240178006005a125c0031c85024e00180928493000c194424780060aa211fc0031011036e00180da8473000c5f0423780061c3211ac00318a507ce00187d083db000c4264175800605d20f5c003111107a6001865883cf000c6f041df80060aaa0bcc0030c7505de0018548828b000c0a2415b800637620a9c0031b9904960018dca8197000c6e4406f8006371a032c0030e9500ce00187c4804f000c34640258006056a00dc0030b71004e0018024800f0d6436640038196000c0038231003616bc33581e70b4e186c23886691ade004c6cd8d9f1b42128424f8d97004e366200dc01b00ca00ca00dc84b0b5e169c0f4800703ce091c118861b08e2000c334866b112e01bc00d89151bca388c70f8e250942127c70d8177004f135c232401b8036208c00381eb03ce0de461588c91146399c013401b800e006c00186e1024a0a6465e4125919207a400381e70036091c001802707aa19ac69b406f80061b8400382df0559006e032801b0067000c370803280cb000c20f890880431c242a38c1680370084009c00703d2079c6b78d83046e339a001c0030aa2009c46480130006006c1ef8551004e001c11881e710f6228c172837303e2379401083988037004c0018551000e1bdc00d887b11d60b941e085eb0aa6211c488802110460de467f8413106e1dd40d88e6d1c9e077a010c007046216bc2d381e903ce028c30d8d9c80370fb41f7884b0bd62102009c06f0006154400382c1002624541bc88228027000c2a8887b0026000c2a8802700de001c118839907be07ac00d81e903ce019401087bd07d23c141b282c105ca2604406406f8b5e212c00d85b700420434080857701e6102420e405f84923412011c23d19f9000e0038023004e0f5469b862900060afa011c02300de00ce00382ad05ca0b7c4258884804704940198007046216bc2d381e903d6006c01185b703ce3b0402f815307320e5c0bc832706420cdc0f688c5193637cc707823917da38dc1c38d690da217bc30d80891c7e11c4717851b0c1d07b602f8033000e08c40a9839906420e5c2b98e4f0a7e160a0a9c033000e07a40f3819d02a62fb202fc00700be054e2c288c4824b00cc003812502a6017a0bbc00703d2079c6f48e09046a38720a9c8c50a9e17140098023069e055a092c1b30066001c11881e903d6079c2c288c517da067418d40cb800e079c0f48d9c806700cc037cfdb118900ce6aa800703d2079c5f6805f0472383c6f982310b5e169c00d80230c360224238849f1c5e38dc22280670bde1e0478786770bda35a471f819b1ed5001e003803310ba0aec03788230a5e2362037c1e903ce00ee30c84e2800f24440a880068067217400383d703d2006c01181e7024a00ec0198e711d4e40bc37284070806401c1a38177113a356c138826f047e199408182c8806707ac00381e70fe616d42d3801b004200cc327884b049500ce42e80070076367c6cd803303da01ba019c03b1b3e079c6b78007037234940a9803303e612fc06541ed8b4e004c06f861908aa365c25d88ea82a7079c413403b90ba00ec037c1e703d209cc05285af003611ac3f6403b824a217400383d703d2006c01181ed02a609b401d86e1055a1b94415806f049a100c0bc835c80df0ecc1a7403b814a09b41eb81510076401c462806e8077212c00d80210cca00ec125c0df0202042a01dc1eb03ce1fcc2da85a700360ce43278e711d4e40bc20181031d9a092c12686e9076600ea125c1e91b0a34c46ae82c3047d054e00d8021021a212c08041518aaa3d82092c85d0036008442585c280df079c6e98da51b020a54156403b83d222f445b88b3110a11041638d32800f001c01383d51a6e18a400082be800f20dc464885d04960a3c003803b088e369403785a503ce35bc009802302a2394c6a2406f8786111c20c87770e4e1544009802303ce01bc0a88d45105a327c18a86bc80df111c1e184190eee1c9c6d28551024a1b140378820824b1544009802303ce30740a98d451a76208c09288cf10e9111e0f382ad088e206c2d282d3062a23aa2d2c1e903ce0d9437482710cd61a6a223c883055a0f0c0f3841705a61ddc39386bd0c86233c6eb431592ca190c467403b800e232442e824b051e004c011803b02a2228c14c83c303ce35bc6a2830f02460c54408882880770f0c14c84190eee1c9c01d83db10a100ee1e1829908321ddc3fe803b0d06111a14cc2ad05c23222003c8c904960a3c14c85a50dc2004c00d802303ce00842a8883307be3c1437b815301d21e3400383651d36202c48181251a8a210c6a048338026008c0a888331146048c41148338aa2079c6a28d411066210e690829310f520ce0f38d411a8a1544009802101d2190c4338d4a853323242a98298851f092c42e828f1192411c05d8eb306ca20dc4b286e10b090a3e464824b10ba3acc41b883307160d940f383c311460bbc14788c5122e25943798c35052e21ea147c3c303ce)) (q (ReplayFast.packedGroup 6 0x1401a400b800a002a298c0050de114be002859c8a37001437d4507800a1bd2282c36f16b913fe58384f91781039e32380e7101d137e323880e898715a45e044bf87da2c1a25dc56913b5123e2b4897c88df1d043684439857e32aa21ac36f0e3510ce2b48a3086370c6c35f44318d5a134a132c40903660f6413286e7064609647b480f2885f260421543418e661cd437c8769068110a6317886487d3295477f43d79d460cb2031c6eb00c50e863df87b305890e1e1f782e11a2213e21a4c2051f360d221acc7250ff6294413342c98dca1c4a010c23f192500262ab80db089e37fa002c3e90976242c2b3852511b6008447680090892001448c40938bfe11ba002c005059210bc21886e51e0603cc726865b08dd008647c83e9000a0b24218843309ce3d4c075879e801300841e886b5059206b421a84330ede0d6439287fb023a125c7c586c101761a0c3148a4a800b21241f4856b059200840d68435086600241c386b507a214dc3b680930e761cbc40287c9037a3e2c360857f0176294c0dd8629000a239c45f888d0dd623cc81b84f911250e1e1c3891880130e1c00486b5123100261c382c9004206b4219843507d215ac3b68805074200243418f8b12310e861f4856b070e04741ac8918801300841f4856b086610d40d685370e760e1c00483c307920f4446888a9087222c42df890e8013143c01081ad086610d41f4856b0eda20141c382c9001218a413383a111e2112446f8525121d0e8601081ad086610d41f4856b0eda2014164862904ce024c3e483870741002601083e90ad610cc21a81ad0a6e1cbc0de80bb1ac60b2404987c90eda20141c38eef0012099c47883a1858a23ea004c02107d215ac2198435035a14dc39781bd0592024c3e4857f097e23b2002c2c9004206b4219843507d215ac3b688051f16024c3e4857f0a6e1cbc0de84bf1d0a1df42cd8599000a16442c6859507de105c00482c919b50e1e1f484bb07d215ac1648021035a10d4219890b0a4e20942148387023a051c74288a50e4a1c9c736876f0eee16fc1d088af03a2074c1eb815d01d6123c465841706e6217c620889909f223e2247c559059210bc37384ff0a0e32c2214c55900420f0c1e488cb114a1a5c27f438787d2242c29388250ad600840d6843508660e1c05d81bd0e4a1c9c736876f0eee16fc1d08429115d0e1e1f4890b0a4a236c2b5848f0f9e0e1a247c3e91216149446d8527104a15ac01081ad086a10cc39d877d0b7e22bc1c387c70ede0e84214c1d102ba068c1ebc2c906ca0e0c1eb438785920fa42bf8c3b0a3623b2004c31314a20022164c2c907fa0e1c1ec86e108510e1e1f482c90dc20e1c32b8cf10b62242c2938c8110490e1e1f4857d07d223e42b4848f0dc200840d68435086210cc48c86b50f7614dc48587010e760e1c26f88490ca216fc12588ae891f0fa42be85a10b3e0b243708021085e10cc28283d9046a24142478e750c52192c324887d098623b2247c0210d060494452848f0f5e30da282c3e90afa15ec2d0859f05921b8401081ad086a10c4219891911f21ad41ac87bb023a1c0426f86510dfe33c42a085390976142c019850c862b185433a42c991960fa401081ad086a10c421988f90ad215f416486510cbe137c44c87a1062a1d8428288488a3b156401386c88a0b1b84079865b07d215f4218846f19690b261f486e10a0a1b8c48c8f030db2189c42486a7121612ec16488af03d23184339450587d20e9c46586e3123222ac204840711da212444c85050a37139c47c4505862a23e2261c79d09850e1e01081ad01261ec437080f30d4e10d4218838688df3b04237850180ea0152164c3e90ace10d421882c886b300840d6843508660d6227fc3d90dce1b321c3c3870a39138e1e181650ade0972263c6570c4d123e010842f086a04b428240219fb60084489432187c203740e4409b81360b440488012859305942df85010a39008641c84bb00420b24802891880430084164c8250a4e242a06ac6e3078a182447e401d88120072010c0d500422414765834b208202ec46586e3064218bc43e40d589f612ea010c4bb0696035445c88c30a4a008445a40d5838a0ef40a086b5086a10cc37180d5035e15ac1f782c90ede05743ba89ab0345035606a8567091d03563718141098e07141d3904111da039406a844909c621142bb81eb03b1138e29288da898f1ad4217843508663154287876f189112ee485851f1209111e0e2904107520e9c06b80cd088d0ab61b382ac89630f847de449f87fa1bac75d448f8ad223d2232c7bf05c2320a190c42f08660c8463a417182d605c411f44478bc611040f581d4888b13fc220c0fb01ee004a20fc1eb1eb90a6620e84010ab607540ed81730a8608fc14c831e883b03ec828431f81963c92026c65f0d0100ae1f285610bb61084026802b08b2175c18f43e99fb6244a1ebc41711950e1e0ae8f5c86d73d74753902f008a3d4a18ac3f506290d76258801a86b314c411d434f801a355a19bc3c306ea0ca67c084d2862b03c418a43278e4e1f5215fc449057e1a0c2de85090c523a5c780432190061e6c263431b8d061b0431485bc862b10c421985711db2074a164c1af086a10cc29b873b03a10b1e1e2886e834b028c0d2402f8b96123c01742c38f8624e2049c433086a1d82010c4490aae) (ReplayFast.packedGroup 6 0x10dc3e4878f104a16cc19685e08f8b29040c489e48f1f28240c489b488c31c3c02a445f81d2158c39f8395029628f205fc46108be02fa0c3c187194d0b163df88211009061e0c38eb105891b9e12c882c858b149c0c3878f058a1b9c3c6cf0519910b16162872b87663322162ce6908661f1416287c70f9239b439387fd0e563bfc5af87bf15411cae4cc849d13f51a6e2b483a0830f149c414878f030e329c2938f5301d615dc62281ff0f8a194439541878f1e1e3429389cb144615ac0c3869a8f1b1e3c293878c8f8b2b145e18d9113b51e3621983fd022a1a6c3e487270ffa1e343e289e48bc31f1c3e48e6d0e4e178209dc333027520de7ae8f53075a01940e048358dca1cf426380f31e0617e40924833880e21cc13e83db0c1a3f5407c800300de1f2c3de482d8b621ada412cae316a228642f6c4e70bd91e3e32a8ca68bc3209427c88108b4b1ff4393878e866707dc2d2413b87b6178413f840305ea06cc445813b06661a4434c872103d2196c35b413b829e04ec0ba844100a916961ed85e104fe100c17a81b31116080c10081e902ea1adc2d280549057149c414c49f171920964ed84d316591e064e584d31629166e2cd89e288df17e4237421f85061e02014cb69085a070429c8137088200a20f6c0dd07c22da40e0841d026e32fc2f0408d81ba0df40fb8e911b7609fc0f6808d043e3fba197c3b507560cba411c77b10431dcc34d481b97b210dc5ae432d8ffa1c9c17a83db14fe07dc1be832d06561a0c08e88fd1cc22792408c99909a62842014c1d70052041203bc0ff00ee3862406c4e7136500fe01f810e9017139c5bd4809987e0aca3c6c7bf15a91a6e1628bc086b31dd41ac8c0483930a0c1d5855b03921a6c07e80ca8e5715a43c682c4887f18a421f439f8782327c1cf872a8b1b1634162414b814a043a09cc14b02721a6a3ffc945093a24aa3f9c65d18191e061ff8f228de319743c046d18de21b442bf45d987c209f406e85d88fdb09f43f9422387fe06c41f0827d01ba3a642ec8ef102f205dc111443f887e3f723ebc14b027304e43eac0f901fa004a15dc17905751a6e1ff82d920ba0884065418987861a6c0c4886f0e4a062c3fc469b9cc20f0c0c4819110dd061e3e7877d0f921c9c3e38e6d0d36061c72f46f58ad60b142bf86f516fd1f464cb8a351b2227e2352c93906ee1a923e6c9f303e227fa3e2c4d3093a2a723e1c7c90e4e12744ff47bb842207c46f147b7817640ac26e474f8d5a3bfa395c49d018e218a185c3cf0c5e1ad424e80c70e4a1cac5ef876b0e9e0c2a3d9c2df18ed1ec60ae8e6a8f2b15ac3ca47af8e4e093a3d2c4eb09ce2e723cfc4e715911e762b487a505891e363e38eb70c91025e04b810e8bfb17f442c47818c2219ca3b7c5690589034e65f80d283f300340fc476d8d9a2dfa271c3f309c5008600880208e971b8c5fc47418d6a0262324c4e70c91048e1e481228e630f6c7fc42c388160b0a2f7c3bf0bdd03d613e80f48e3f0ffc41a471b88121f3201ec3c1007909761f7825c8e1b0f4472e46ff87da0fbc50646fb89d22eaa37ac4e70d9a2f244ee83c51d56062443787330316397a378c4e714651ba617187d68da71b8c5dc46cd8dc62f22316ceab0eed18ae273897e85bb0b745b684e916cd0b7627582dc8a5f0f7c09286cc81870dd41df881c817f125c13380c3017e18ac316852e830f0f0c730818710dd1a5e1f686968da315a451946c587b61f0436285468d9315a42b58a208bdb0fd42f646c583ee0e5a35ecee318cd1aae29689e08d3712742698a928d2f0b84701468d87b6151a2d9c2e30b651a2e1f682e118091a064d780e3135919f63e4872719ad11961ef86950d9510861e28464829301bc748404b87ba05240e04047841a012c02384208cef1ae42f78b1a8cb321fc0de45478ffa3f1c2a3425784ae08f470b464d8c8e312a324c5691f710abe65f82ae8c77185c00d43018d9e1b2c2ac905683f300440fc83008c4f33846ad823d1ab1188e2e68c3c8c1f0ed408d8cbe8c1736ec748460984e63a34767417f82fe337c0c88ce88bff395c39942419b5233bc1208d8a8bb30ad42ec82ae81a7004c06980b88bdf0f2c1e489d082470bbc0918c6e8bdb03c42da45eb89d2373a2f1c2811435176e2b484af09ce13822e5c559059112a66318ba489231f243e7877d0af512363998e6d0eea15ea242c44b095111de242849108ee1232248cdc1092233b2242cdb31b6e121467545c586ce30e22c4c38b0b11021e13e80868b7b186433a86d30cdd16e607585b58ad61cc205bc623016e12d2155c5b505562d222dac2ab0b6916de5bf84f915e116d64b383751621169635585a48b5f2c645ca8689170d0c0618085ab0459169e2738cb28b4b0bd41b14157801e055c2104091871607dc048904281c70efc61940d381a6038a2d0c3cb1f9916765bb8b6f1ff62c4a02fc05f1bc5166e4c384d3167516660f4805a8b2b33245ea443d87262202071c0e30025059e0ae87788017059c38f800a823319f408c843c8b2318946ae458d8f9e0efc6e2458587fe403a2c1c38d11d115ee1e2877f10dd0d4e1a9867f182515ce1e481bc8a9f153c59d409b8c2e026c834455187c2325a2a7c689179510ce2b584328a5f146c29745498afe1ecc3df45478e4e35d229bc1f71ccd001600287fe806b))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc2ec86e50e2614e473b8a430e2615641818b0909c639843928e6d09f22f120afc18f02be07a2318c3af076a0be4418415995ae03bc0ac863d0c621b9c07783e1093a1c9473686d30dbf16fc5ea46d3893a1c9473683ef0dca1b4c42d8cff14c518c656b863106060d7c36f83910e360c0c61286e500b6198c4f8471b87de2fdc54046df8c620c0c1af86df0dcf309452146df87de127416987250dc239b4369d0370aca074c07587f30c1a0eac012c4c700b640dc29c80248c630c0c1af86610722182c4ce86310fce3e4c49782428cc70b940f8873f040e3792330c9e70ac20f9420d8ea70a060a5231ec2ff02b1182e2b083e508363a9c14a808b01fa04322d2c1f114c505660ac80ee8a0b03dc050846f8286067a1f0c9e720622cf20accb0915ae0f840ac89e708de031c17083c10e8a131c3728a43036615dc7a9840901e63c0c07580b5016e1cfc328865b1e76006c22287530cfe1c9c1dd81bf07be138a237c1490b49056617083c10e8a1b9481890071d4e18a405d835f207e1d340ac43e18dca100c1f08ad71612215c237415b898e1b9428e80270c7a14140ad446f9486279c0a48bc4869b0d3427c4445898e156439f8236886706cc7a9840901e63c0c05a846e884f131c3728433031e1ac421343e183623a9c802903107ca401c1a380b11de218f435041c184fa070460a416d86fe182a03bc27d00ed034e06e8441088a05b40694091871602420e0c3e10aa203740e090210bf704c43ea440582e2067a048c09102661cc211cc3e304fa0ac474c840710e6080c04186630cc21e5c29f823880ef38646c3840501fe05a40b6807700de408207ac21905a203d41c285fa8d2f022c009460b85ea30022fecc7f150117ee07e80f91c82004a048c27d012117667e089e68b93100c7768d790bfa1b7a0a4cc2309f1050e09981430025024604881488b670e1462045a5958e2efc2978b5287af080c1eb85dc8b1f07dc1c5860a8a5f328424e451b8266004a282c1e90679138e59e812d179d078e0f181e50ed5119e0878dab015e040215bc2b704e50fde78887750ea21d9438d43438ada40ea10ec3f70dd6197c10e805a85e711746b242f18be619b2135c4f104d504de09b80fd05b10a7e1a1877503eb0fb417181f4853b195c0f441f586da104a0e3c2f308cd04de1ee858f026e08fc0e340ef9fb62622062c6b5035e12f431782e104f60f141f687331cda1ce43a687fd0df21dd401e829f053a110c17882c501de03b406285c90a360db43a181f4897f1ce401e44bd87da0d9c1778dc305890bfe37282fe83bf1b940ef446585c223da230c36709c50bce17983558bf63d5416c4035822200d21a9c3550f110aee0bd8352803f401c31e8fc10ac2131c1f281b1080610cc15d801e88bf0b843bc443d8da62dd20b1c16301e50a1e204857704163d747a9890d17ba1c3c1d68cbb0dce0a1a21ac82d0969012e7ae841d1ea605cc11f804b088110ce37284c70a5e0dbe2cf836e884f1abc0f4815b08c90dbe32d824a842b0bd419983db0b49061e0ab85271765055e0c386e102ae08541b78527200e18f41f2861f098e102c51f8bc109ce32a411a865b049605ec5ae8f050a0a10f21b7c215030e1b841b785271e06196c26389e31782077c56a85330a5a18a428e8bca86df149c73286e1147e278c1b78ad5093a1c947368eff09fe0bfc5ae436f8dc212fa10ac18702ae1b8c10a434d9cde0b161e083ed103908562938bd883bf3c0c32d865701e6191439e88350a3a19e4350815f8b9e19d20abc15702be329a0b1c6b31e06195c44880f3081206cc33c867f0e7a0eec14380b508c1057e03181870dc203cc781865b0aee10242bc8c591d6231147a98f5d100210ac07b80b7075a01941ce8edf08bd055e415815e803f092c32d801f046a056c778821502ae0a1a0afc163058a2fa40bd852714462d140af880b1abd058e162817b03be0d340b1835385560e4c6ae416382c6058450b434d94462d143c0856b0e9d077e48d81870a4e077a196c05b053316c439f864f0ce1077e1fe81df05310b160c382c51236329a17fc4c70cbe40dc2cc85390c7a1aa433642c5994e100c0ef852705332f046ed8bd9084e278a10ecfa508560eac1a682d683bf1b8462b4175883a0a6407b81df063e032c1d480d7047e05d47e841ed8d5a335a014c3e101ba07b401441f986de00da0c3c32d03f20dac19681f9030e149c7e0821c8577131c37285990c7a1b3a10ec43315aa28fc5e083c107de139c21a8e8319662d7417082e501d62c1c46e8a7e83f3061c0fc821d0aee149c25e8bd90d2e2c1a10ec52708660b145ec41f983f2376a105c3e101ba20da0fcc527065a0f840c380dd03f23d747a981c1007e01920fcc43310460f840d885b3160e09f420387ed0bb2088c41980870cbe3f5416b860d03f2082c33d8353043a03e400982ff057516ce1f685b319f6206c53f808d16750cb6196878f8a4e278a196c32d0a4e2b5424e87270f921dbc5e0435b8aee03fc32f8bfb00aa0b64827835a865b0cb437ac6e5097f1c4c2ac8cc8865b061c293832d0b3612fc2f0c4e71781166e32f8d3c897f130c2bf87c90f9e1c9c3fe877d097e2f641e28c75082e18a44f1859b06ca35fa196c40b065a1dbc37a8a30865b1f24393832d1066204421bc18913c50cb63e287cf0efa) (q (ReplayFast.packedGroup 6 0x1c9c3fe85ac80330064200850515f23d740b484090aee2f747a980f70026025408d89b9015205bc5868a8f0dc63642282c94f02ae2be2200c661003208564a78527160d077605d811d0d0618a47f041ab85c23bea0b7c57708122f740acc06f021d023e20082f520a60dfc0b7808f083a141200cc019015320d40ac40198aee102400c86e10dc603cc35381ab005227a41e180a910ae3d4c7ae8bdd16ca03ac07b816902860a7c037858f150906ae00c86e101e61a9c781865b0dc602a408d88571ea63d7435c80eb01ee07ac5b286b30cf20a7c3ac8a84815300643718604803315dc204860b00323d4c7ae8bdd01ee05a40378ffd03d50066014840b0032061c4bd898b12fe24ac24784e70afe1f2410a86c4803315dc20480e10c8e0c444f781ab066607746648019101e02a2305c57708120fb4305811b10ae3d4c7ae8bdd0d721ed407b814303d6025433086630cda27a44d489d908420d940d4466d9ea603dc7ae81eb012a10643bb87270f0634ea331c2e105c6322c52746619eba3d4c07b81eb012a05a4204857717ba193e06d810e8c17182c0c385d90e5624aa247c567091d182e3058c690f1e24aa305c60b1991130e2b384c28c1f05cc537460b99560afc302cbd90a4e262a2ecc1870b972514715897a83ab03841ed864703a90776220810914da077208dce81203e035c066811a8b5b294463a45918a3e2c0a2c0c6510dca3c0a29fc6e313d114ee070864718b514de1f78716861306bc1f986b50b7e1ccc39386f90516125a08bc1b308123c0c0798f53022e3d72150c6b5078e031c15087bf0ff620143b587030611135617783f118e2135225cc6e108fa03ca240c0df021511f635886af02a60602202d04102821012226c0df208d111610b82d68867197c33942918d6a0d64379829112c910be3758800854318bc06382a10f7d0ebe375865f1822101c21587b907563f547b182d686f741040e280d702e20eac09a808286e3261479b85d50cd9090e3a68de50c0a1f9c7c8824286c337cc7c987e71f2238ec63e8be485db0574176435d9aee404c6f742b582ca303c0e642b382d60d82137c40104dd06062678eef089a0d72008c011001a060208bc259022d093e68d84811a29003e00784b883af1754351864e826f1d0c5ea4085826e077c04241ab81b21c1a0afc14f003902160428fc9026d02160eb818302be02141b8839702f61642042c137049e1b941598be703ee0f8c36786cb010a06ac29c853f0d1e222c36e86db0bf2006a159c645026d0a061d68580849f04dc7e48b91167a093c2e58136849f057c0eb818307260dd409b8fc1049d057e0af8136849f060c0aa87811a8e2ccc4df41d585660ad410083b104fe07ac0ec81d50a8203ec0a1860e83e7191429b80a107160a0423e41d783ae04dc32a8b9083af04dc1f188ab049d046e0f5853b0a7207640eb83af01f611040f9811a849f102c09b86e50e2614e481b85d91769063e1ef88aa826f063c1ef88ab15ae063c09b86ef085e1044077837b188a16b452189e70dae093a09bc1371721058e05880b5021505663728432826f05640c1818f0dca04dc22283df1e06196c0b1443387be131c44884328c03009430082d8826f04dc5c844e3833e0284020413789c6063c0778445026e1d9c3728f051486279c36986ad049d04de22280ef0c1615840c78b090dca0d1c34a868f02ee239409b460b905e1d9c16287751cda1b4c5214445884e063e56b891b031d0aee0d986e50aee03cc7818f530cb602dc222418f97220aec0c784e30b87190c37284c7115614741d3865b05e21b62271c18302b113462ac84d0865303e482e42fb8e660c14638413585f604d47e8418f92362cf45c882bb0652063c0c186e5098e03cc781873f0cb6006c33c881702b10ca65c884e3031e0ca42e18b6114862f3c6518bd48b871b941af82bb136e198402d83910cc62672271c329031e2e441e3835f13ce138c3fa83e18eee0b121b5d057074e00ca0c7cb3d031e0bfc58442778c3212b4192827682b305645da418f85720ca415d81830dca131c201836f10ae063c3218817115600cc06882a717220ae41b586e70a32170a019c88d099e00cc36d436b858a279c3ba87771cda1c9c38d8c3709f228da194c49f057606e41f0836b16120ca415d436b8c160aea194cf4103060ae40c7cbb5031e2e4215dc91b15ae2cf45c882bb06d61d4c4c48b61184a0ca2268c64309a10ca61ba89e706520b8458442bb8ea60aea3c0c15513be351a1b5c75306d60aee31282ba8ea721843a9415b8dca131c1b7815a8ef30b941708a588ecb133c19288268ea70bfc3a944d181b613423a9c6e5098e007c1b7815b172226245848ad705c2055464689df1a89007e372801e820b3d0c3f381048e9f09947a9474d9c423e4c6f2424f849e12745d6432987d60f0419447438a522e8a227c44f09991cf6224905489a3133c268844f0966004a398c7271bad002e090800a8e372cbc61b8bba8dcf102c2fe46df8ade15c45df46d78e4a39b436f8b608bfb17f459e46d3832e2d6c41e8bbe808f0f942b0900b008d18f628c827f028517660ac818f0c8a1b9426387130e7a14e459e81250cb60bc436b415f8c8a1b94263871302be1cf2140c05705021a3c57e418f82b2063c37285d90e7a1a0c389855916c20e8c5e7418f82b2) (ReplayFast.packedGroup 6 0xb440db8bf11266004a089c29902260854342828d045a2d741b6c51f16b108b61f78299206215ac2ff81650f120db411645ff853204fc26085ff0afe2f042738bb28bff1f3c3be8ad50bfe3012342c13f071602840d4421586fe0852089c11307be1a12386c4e917791a1632f86e51822180601285f30ce517fe1728a7e8b671bc4154433b8cbe1b943008c108227044c3cb426787a2395a089c11303cb24346864113812e044c5e9851f17b1044e08986b506060a641e6856b035e060c13383ef06b239b40e881d302ba03ac30682790ed6079401a87270eee301420b82e5067629ec2d98b5882270c0c14c81830a3e0a34005c56b0e1a17fc35a83cd035e0fbc1ac8e5f180a105c0e9805d022603ac402860d0e0609e43b581e50676002a146c29904cf407466041138d6a0f347c582670d0a0a34089432b82860caa04bc09713c51e5e56a851f15a11e4e48689fe8f1b1a0c3f847898ad609741e287888e9b1ae412e45f782ca0972116c51f14f5087e289822d0bee12aa0dbc1b7043d1cae7bc84a6888b149428f8b9e82ef05dc22242459c1a343c1228e3885330a6418188330e0d1c2614c83db06061c1c13e8fb1030d10de0bd8d6085330c0c38387090dc2016c32f8437030e1cac3478e6905311cae38486e10f191c5e0c389308e1310dc0c38cc90d2a123c6ed897b13160e844bf4437886e1c2421b8cc9031e0ecc21c47098dc200dc5f4868f92e61b8c4c5443786061c1c21b86e1199240dc65585410a861c24378874d0d1d10de39587930e2e149c21b8a3e8f272fa4653478f831e2f4a3c4c3c115b51e0e1de88ab0d711e060c3897281730a0c07c84b301a202e2284cf7d0955132e2ab8ded0a12132c27981528eb33b6c7bc425797ca095c63e8e3a8eab1ffc4bd47539dd209623a6c69102a51d0e13e83db0f951c6e03c808e8e2f0c0c48687068873262c21c892a8e0f2fa438387170e361b84371878d13151c6e00c85470e0e24c4664871b076624ac21c897b0bda25fa38dccc90d2a262a38bc9730e0f149c0dd40c5818a16fa26fc0e109bd1b66086810b0116036a36bc52b1471109e04a869683e701140d341bb97d206ea0d2c6e3078615ac1f6868b06b21ddc3868e6d0e4e069472f41bb8376151c00c86d7171a1b6451f87070dc62f64818842713c62d741e1871715aa07cc53f84ff1cde07d238bc14917811c1e2f68bc08db3055c4c346d783762eca367c18712f11ade5c089c91b222a9a2ffc3d10bfd06ee35b8547171a06ec37086e3006e2f620ddc18f0d9e06ec2b58bd9078a13fc3998e6d0ffa1f1c18d857f0da72f042748ba083772f645e084f90d2606ec171864701c227bc53f46cf8af205343c9859483771ae43998e6d0e4e1ff43ba868b15b623f44d481bb15a11b1651386e3148d1ade00c8a3e8803038427184008b8f171c72f411382261daa354c18712dd1a8e050815d20cd183e4ff899b1c5628ba305c68b13fd151e0c88ade89c7028c08742e7890e028c08e87b1034d085617a83dd027e407c0b884e2832308547a58190834b00d40e9419183221aec0b782150032283457883ef078a183c4dc86a3151e0f6c3058b03028e2c1c2928af3014620541b28547034a1ccc17346a3842a064430789b9078a0fbc44a856b03060d646c88e6d15f2397c0e9860b160600d415f872715e61f242bf84e915fd183e30580ab1605182e28f8b06806b017401a8e8483232c34583851f0d2a2c0a005c3cd1bae02f474280310015062e0c8818b1cd50996224880f18ca2e620b7caf10dc62c3201bc3df0ded006601b80191d622b7a00cc03700322bc201bc16f1eba3d4c07b81eb012a215c3da8577006e00640d985790cc22c6432a8265093e1bac0ff80f3064610ac7d0865b0cae02dc39f86790332081c11b85630a1e112c6ee8a6119a62a6a2d6c5ab186105be0b78f5301d615dc01b849f188a07fc32a86510b5a061c3058955124224f44a9862f018e192479784dc8b5b1bac40085771eba127c14080f303fe196c76f85ad04b315dc20485571ac60e72128c08b01f604320b7c03700322c6201bc0190812183c74e8036811f024c27e86b6806f3d747a980f703d602540b4816f011e1ed401b40b59ea615dc20480b504b2398c35b40379eba3d4c07b81eb191602540ae80eb081206cc5578b4914d209ec1f8821105be0b2c3aa87690d460d9401b86a701e61adc334825904a11a8e2048f5d1ea603dc0f580950aee2f740a181a88d2b1b94782460f80323ac465389728303183c06d818083bb155c39387fd0476125c7c581dd04cd053e0a784a28d1f302c655466d8a4e25ca302cb8d0a4a2daa04bc51f13c1006604b801915bd007606f84c1007e00722aec6e50ab9025e00c8605012e3d740b484090aee2f744e08b3b047e41042a8c51f1669025e7ae8f5301ee07ac04a80eb081606e41e180970dc23c0c328855116622ca432487a10e4e1e0c0de45518cc6157429ec3e7022d025e1e18f5d1ea603dc0f583ed0cc22cc42b48b2909ce1dbc6b987c905c61c9c0de80bb012e2982069c4b1085a1544098853d01a5198e07090470a75182e595815712b91576079855d102e170c32186790d421aa433a45ad8b5a256a302c01912b6149c59d45ad8a5a2cd2200c0e10c8e34bc188418188fa03cc35b865b0cce0604348833c8153))) (q (ReplayFast.packedGroup 6 0x39b42db41e19632318c19d8b94825702d45134121939e002e305800b0f2d017624684f88017025c005805d02421a14581412187de15ac32f833b05b204845e9835909222ef45ac8e6d0afe08640e984db1efa29ec26c82e51c6904861f781af17a603b61e182ef0459017661b8c630e4a39b428f84ff06762f62005c097008201740058b251b2238ac3518b368017147c020800b0a8e0e1c7158b228017060c020800a80bb025c0208b35096e0fbc2b5852b0db21a2c170827b070e1dd447f88a109da39b43a8812102561eac3d48e5f03a61f9402e80ed0a0e07842cb85930ca60b3236cc0410a3e060c2a3800b80160cec5a045f786ce17da368c76f13b91b1e39387c90da228ba35cc76f132d182e05a8581133628e461b8c630a3e1c9c3bb86b90c16283235cc33b148104b60968aa9186e2a4a096c49d1a7e2dbc0968b128d47151c19dc60d07560cea2ddcbeb1bad16360208b1886c7100c1b14581816a15360208a14897702d44cd43f797d634ea11bc44b0a1e3e6c02840b78bf202dc11b41a589ea3dd205ac1a510ae3d4c07b8f5d03d60254204857717ba051405a86eb03fe03cc32d82d39dbe0b4a05ac66110ae069415d890d0082111c7a980f71eba07ac04a80b5081215dc5ee814502d206cc1f383bb1eda0b4e08780490a1d0a8613d81ad054108b61b38290834b0694204857717ba3d740b4823f1ea63ff422041bf80822a6a0d2c1a5045a0b4c2058f5301ee24340df42d3921a006411683c9035a069442b82d316ae2b345808b8305de0fc41b382e107ee0a443728bcc85a708b40d28f5301ee243416981bf8cc206fa169c90d0032215c33082d309762b0c7158ba68977159c25d8abb0b1a2a7a25dce2b175d0b4e5458ae105a62bd2116c9e1034b243400c81a5186e318c39387c90a3e08b43a7866117861dbc5d9422d921a006461b87270eee215c28f854d1ea603ac25d866116e106960d2822d0e9e198428f89a713b627941d089d6845b243400c88570a3e26d44d389c513960f1c1708367190a08b41fb42d387d60d9c169454d81c62b8c3458aa0896b0d9c4e34345808227020dfc019175e06b47ae816910ae06fc3a78bd30f2e2c0c5ac827b07e20a820dfc019079206b47ae815d1ea603ac2bb81b300822aa45768b4316f2031c13d82ef07e20a845c486e5098e045c78180f3096a194435390190c9215343d087a30d8e1c9c6388769037e33741898344897700645558b7b1f46406c3928b8f1d6e1604324422d8dca27920f1c80d136106962b384ba822326e417089a8802300446d58ec901d1036e25a8854818b02e436c80fd01b63ff400940c18f921f3c393877d0d162642020c0c5034a08b402080c5060603040dd80190222291c2dd899a82230c0c0888041808203140d2c0ab0531010618180c1008208b40c883f5035e0a6406281830d46078c35a83cf034a1dac4e741e3972a0e1c5e441a585c21a2c349877503c606944ee46a3860603040dd8525045a06441fa8299018a051c27d856703061a8c55b86830dfa2afc1e9c5ed1591010618180c1053203140a3801907a60e240d481a30142022c66c871500811a8e56d89a907a217fc7c541ed83da16fa116c695018b0c0c06080191a1a1a8c1168303018206ec0c882990d72025c3cb851f198204fc260821512022f4c5d780c516b11ae61168303018206ec14c8389012e149428f813f090e2e7a351c22d053240c404b422d8606030400c822d1a190b9e7a58298845b0c0c06081bb0ace064414c818307ea08b43cb85250a3e2f4c4808b9f034a33041c482e6845b0c0c060819103761e5c28f822d19821a161c38bbc845b307c14c41138b7e39bc3454111818200644ff40c181820a64089890d0156266c088822d022603044868a47147e16ee6c88587145d02fe05f85da8b0f149452382bf145104463c980c18532044c05581470f620fbc06081110b0e0dfc16885bb133e0b943c68bf88b770a6452480ab13d1161e11687b102220f040608299022602ac4f489e3138e16fc39985250ffa274c3df831b13b104460608299022602ac4d440c182221ec41e183030532044c05584fb0306161c11680c10d0a1e22060c3ef09f60c0c14c87f101821dd47008a6e8b0f0fbc14c86950b0e0d6473686a31cbd161e14c81470f96057472f87330e4e34ec24e80bb177230ec5ec85318a4a2e92097c727207a34ea088c7b107860fbc1818299022602ac2b584fb0306044411686b915b60d942c3874d0eea1a142dd41118f620f0c1f7856b022613ec181829903061a5456d85ff0d8218a456a85250c0e2ada060c3ef0ad6060c3f887750eee39b43938e5f03a6398469d849d01d6017408880bb018202f409781090e3202540458531002602e447747f1980a0b9454247cb8142419a381c45d0bb517fe3fd88051cda1c0c2ff47c58e4e16ea3d8c299022602ac80e89cf02260a6480e8aaf0d2a2e543b5cd910f62181235cc6b907de15ac1818299028e13ec0c187f10d062b6c35f86850ed61fea01ac87900691ec615f8b748f130fbc2b583590ed716ec3fc46858532051c393872f0eee201c2c388fd06ca1e322ffc1d10b7739b435a81af03a6078c01a42d187160bd410c82d117e2322c00980f90b750a3612f82d6845b1a5408941e58a4a274a089c11303c906de1c583dd05ea) (q (ReplayFast.packedGroup 6 0xaa446680eb0bc232ca013c009004e00d403c856b0a3e2f4c1d08bbc804f0024002802b004e00140208047001200ac2a886e5030640bc753829500a6022c6de8d8119ea147c0f8802e80f3147c5d74035816a3432018c7bf0c5e1fec29a8e6d06ca171a013c2a91d4e40bc14a808b094a01d4466400b8f7e18bc401879b09ba28ca004c00500fe0eac260813101ca037c0f7855f016a00243ea84e3021e022c7f58100801337d434b8106800b00c40048129016a00240058031025e00d40028559098e1b9405e80f901fa40dc0a285410c0a14343788026806b00c400480b50d92002c00280eb008204ac09687250e4e1cbc73687c9100e074c2bf83f307ea01e401a81e309ce167203cc22d15d500d617f8b48806301e4004800b0062170c0608005001200c407e80350c0900c600480310012002c04f8b9518c62e1a018c04100622aba04fc0090b1901e6004812a8063170c03c400b939e002604f800501d60104004856b07de32cc0e987331cda1c9c3ba800b00620324054857b186e038c56d8ad102b62a92064c727093a1a2c57c40318ad603ac1f781d31cda1dd43998cb300621e7c55f40ad9582139c56540a9952a139c54b403187de0f0c20c887106ca1c9c02080a9093a0b9401880e317720bfc5a740319646297427480a104ee2c72005c56b01d60fbc0e987330e4e398408e8e6d0eea21c41b28cb70e72002c01881bf0af630dc0718adb15a22a9409a84d080631c9c69d80bb07de0f0c20c88711cc206b402080a90d160a2c52882930a8e0c141d280d50c862c32005c4b70ad603ac1f781d30e661c9c7308e6d0eea21c469d803101760f0c20c8739035a010415c800b037e15ec1b9830f060a0ba43ae87e10e22162c06480ad074a03543218ada80170fbc1e1856b01d6074c7368775083221c41b287330e4e398469d80bb0e7206b402080a905ca0a2c52882930016038c18283a501aa190c31f863916ca2a140f4865f1f110356267832518e5002e0208b410c861d92004c09f0012048405a80d5018e28ba004c09f016a00244ff8581016a01040058e65059a1ddc3bd87270ee6398469d857f023a02ec0f2400b801601e632186e5098e22ac40b83a720ae00cc1538d351ba5002e00587770599002e1e181ad0e4e04447308c37140e28ec1f682e100161d2a004c09f000a02d407c80fd13fe197c03c81ad016a160400487770e4e30dc51c829107d603b452340098b0202d40718d0d028a287409a800900250a462ab87271a7602ec50e847d026a2fec0098543089d079661d84d8826b05ac09a41118e4e1dfc61b8a3a813f027c00284bb0ad603ac1f781d31cda1f1c36889d8813f00140758041097615ac1f781d31cda1dd43c1886f083204444e084b513c607941b9809f133d01e632186e50ce100d6051873c80170c341484005806a001403c800b058202f65578b7f017a1f1c3e48e6d0e4e13e424e8ae88583002c002833b0253078c33e80bd8ede2dd2005c079006a001400585c3017a03065bf812916d6078457840bd800a2abc005865f05b216dc03c80350ad6001406080bc83c71adc5b6412f93ee287c24e87270f921dbc5104129857e2e52060cb7f09d22daa05ec57f0f921c9c2dd4079800a273a01ac0b5144e00160058079006a03040f18005017a38ac1e940bd8a8e02f4094876f151104a63e784910efa2a44071815b150d02f624e87270f921dbc57f400595f2001455c81e109f22acc39980a3025d001657c83ef0ad60104170868b070e23fc45087750eee2c8c47081291cda1cc472f81d3017a00143d486fb09d9078e060803500f2002c160856b03c617b44ee41e38082078c4d0857f0a921f3c4dd877d02b61a02160c9a513621a2c3ba8e6d09f22752060c03500f202d406082c1016a183c4fa848d14090b0603c8035016a183c50140c1931a26544c780c10d7100d603c800b00820cec33b865f080e417401a80a3021236ac074804920a900d619d84fb016a060c2cb82c10ad600d41b183f70afe1dbc27587a51b222ad21fbc7c909221c9c24e8ada86c70cec2cb80b50582197c1fb87250e4e39b43bb8e5f0c162eca01ac56b00822ca401a857f0ede13ac58f403587de15ac02087c70f9239b43938e5f03a6127401a8a9c858328bc3e887c30edd03564cd86c71a7501e600580410b8619dc2c3850707de1a1405184490b6e415425684a50582132c03c86150c321a0c4c2869d0cf613cc60b811d06c6035415f8e6115b63a4c3f840d58da627a425a80d48da701044d18547137a15344e146858a0e1a143698ab7070e2e6a369c5250d4707845e0468595e61494583454d85c21a4a283c5c3016a141c4cd82bf148d141e05a86850a9a141c73284d90afd141e3e487cf0e4e1df469d80bb204227ac500850707351a164c6898f132e264c1f682e10ad231aa2c3c00b016a197c16c85870ad616dc2cb83f70e4a1c9c73687770f92397c2bf860b0da5194e59884e91641182e020852516962adc590904f1b6a29c22dbc0a308923df4252459783ca278a2c9c15d04b9161e2e1899b07ee1c9c3e485871cca15fc26c82bf1481141e3bf8a0e89b328cc2748a28891b1e7424e42cd8d162832090c0b513fd002e0058121170d07861fa80f109d216d2090c00b02560784090422d89f21dbc57441e18082078458c8c370e4a) (ReplayFast.packedGroup 6 0xf4400280e300ee3994514827d0caa20cc3068b6b164203ac1f78cad184e074a064c00501c603240df40e381c615ac0c8804d000a060c32a8af316d60fd41e181a9174a075459080590a3e11142ff814718ea3e2c3148683198633442878d631dc61fbc77741d5809a00140c881a9174a19545b58b9b03770f0c1fa856b09f203c4399877f195906a61f186e50dee2e6c2f68b96825b1f143bb40e3800a19540268005145200247a98f5d10ae069c3da830301ee07ac739839114e2392404a82ce809b001432a819101c600140d480771cca09f4419860d037e03ac026812d03a616d43998e6d09d21dd45bf8bc90af6194a096c3f307de2d22026c00504fa183407580771cca01340ab812d0f8e39b475b81d307de2dfc5c6870316e9038e00286550352001403b8a271cca28cc274857f0f9e1df43e38eb704fa20cc3068a1501d6038c50e804d0376055c22e85db145d06fe1f186450dca0c0401241a9800a19540d4852500b106a60d48af1037e289c0f08b7e837f00147a98f5d10ae069c33087b501ee07ac1c88a6905ba025412041a9835214943518b06835300140d481bf039f002450a41bf8a4a06ec002819105522f6451f8b5d055a204c7a98f5d0cc21a0c07b86bd03d506ee42b8a3e835300141f18645098e077c3728301046a1b5a096c12d0afd064600281910327151406e810e824b0f8c32284c70dca0b2436586710cea14e42e7865b0c32049400d87d90cf20ec436d412b842204aa0c8c0050322028c08780e103262762027d01d009d064e00281910146043c06780d9119a03ac32a841f13ba266c2d389ce809f2334051827d07aa0a947d28bf30326197433486670562013c395419387f209f467c878b0a26184425541878c8e038433189ef030d06464e980050322064c0508fdf13b1064e0c88005030e27620c8c0050caa13ac0c881a71336273c0c989dc834f3d4c7ae80fb02d201bc823419189d6001432a89cf13ba06444cd8193996617b40758747137106464cf8655139e00242cd8f5310ae0c0c25a89b92046271c0c7c3910dd1061e323831101da100407081571dde0754085810f09663eea095c2ef06d204aa0abc647062203b40708d52825f1ad41f7856b035e0efc6598e830afe0af43e487cf0df21ff43be8635060e21ba064c407019221cc11c87d50c52192c31880011d0d01e603c8bb2825b13ac37d412b87e60ad2094c3ef0825048629f89ce8223034c10541078c7e0c52080c18f0ab903e66548852804b1b9401240ed8a76326206ac2130429032606c8742817b15ac36f40b58b520dba056c54715b902a60c18708813f0c0c3834059860606ea020c303032100d625b8156805f060c0c3402b87e20d02005c3c31029002603b8018800b00ac0048005005e0d2c02c8041006a028c005856b119a043c0758dab015e051407481a10896057428781cf0e0a1a0c39980a90b4202b202cc02f00b200d60048ab7000a002456486eb0bd5002e0908009806a0024017800b0ad600141a580a300b2233408780eb015e02ec6d58dd7028a1c9460d81a080b32334023c0a30892129471684ac801700d42b580050012002c1c680a1208e011c64e400b80120014020800b00b2364404f83af00a5027e64c8b9680b3002c0028041164229c45d281f1013d002e01a8009000a15ac020800b016a03243e4857f09d202f437583af14ee016457f40c9879a1c9c3fe8dd7052e1b0205ec0410a4a2cea05ac005008202d4002891b150a07c43758d80816b29845a086ef1842369416f8546801300142c18008813f0f643778c7a80130014017834b013e0ff437583af190208a400480411e861f9c087409f800a00bc1a58344808f02ec0758dd70e4a39b40e7815d034d00d600280b500821bac7d083af142a27cc3e68035141900be0178ad1000a00bc015849f00822a6c56d8c63135100be002849f000a0104017804701462334087809f07060e340188f43166a02f453d4047800a00bc0208583008d03060509047193a07cc0d44047973e2cd40058a7b03e21c346bb402f805e0014020852b0a3e011c05188cd021e027c1b28383071a00c47a18b3b017a267c5328c39150902f60f88ce31ada08f46b7409f814607cc2434047808e2c82017c005016a01041ec8deb18421bbc7d08c7900fe027c59a802f14f5027e295805280ff028c23388cc80a72bcc53887b31641011e25489d2806b0b7c1b0403180e6087a017c1f11b0100ae48d80048013271c4cf87bb137100160048005008200ac0138604805700246604027814605047928487034205c41c88619095612b41928f7d0935002e19282050fce081c7c9834f08ed0026013800b001200140178abf0082064c2b580310ef61dcc2bf84eb0f2e00ac55b4031837e01040c980e310de2a9456a836506e6147c5278ad101421012017c005001640143cb402b8146050424381a106ca164a013c1210017002400280b5004e050401a802b00163c9405d802f00622f62017ca4114561efc401879b09ba28c2005c02b006a009c002804100160f042b3814100622d042fb802f16c900c61f78030801702d401a802b000a009c0a08f250176002c523403580122ecc01383c10012001405a80410ace28bc59485f7169e00be09a81411e4a05c411f808b034100ae0029005004f002401a80271766)))) (q (q (ReplayFast.packedGroup 6 0x30c56d40e38d8a0fd434781970e6605843708b19155e09ec1e380e31e02150c073840308fa1b6a073cb190d8a06bc0bd8b4905560e4c1778c0681c7148c5c340bf806a009c06f84e2806b009c01a8caa81532dac3718ba4806b07bc2224027893e10f401380350d1d009e24f80a90dc614945d280270a3e2f4a054c49f0152009c21e80690eda02fc3628b9500d205bc07881af095e159c37086b5170e13c41a180990ec21fec39d87a1039a19245a4865101aa100c36e85af0a72110c2168aae804f3b2c0558026817f10f4273816f0dc20064781844701a6046c42b8f530ca22abc2d7869f169203ac324827b078e332c66383f105de1dc43d340a9893e1812034c0690dc201e61f2805b0cbe1802034c0690dc624343708e950ace016c35380790d8a1a3c01780a90a46037c5a08bd307d211f45b240798dc240dc2a185390a82016c32f8079017e070405186f1119a043c33880fd0b4608fc14a86b302d637e205fc0690dc614c2034c6e1121a3a542b3805b0cbe40dc35385390a8601a437086c50d1e00bc05480df1632133433883e90bae18e41258b4880d31b8481b85430a72197c034807981be07bc07284e3099a3fa433840698dc240dc29c8e8100b6197c1b881c10a82101c74a806902824104013837b0a22035c39f845480d33a5466040418a4e00c40208eaf1bd601e202ac29912b50106004829912b600244b9805500d2002414c856700620efc03c80df0082253c203865f0a3e260c49883ef0bee259c0e482db05ae03ac10c82c319590106018805500d201e400480410a3e260c498897f0d260784170897701ce251203cc0310012147c21c898280d300c400485c319910156018801d001200c408084391991013e06f848100d2043a026c6eb085601ac7ae842f1e0603cc3a9865b1de50106004898a80630024017897b0062195424f8009008200bc071898b1b221a6c4ee4041923600c60048781001200bc4bd80410cbe0134018856b005e00244c58055128a013c2a44055801200bc020840700620fbc762804f0b71013603c804100120a64018802f009a01541e0893c80f300c4004829900820efc02ac3ef0ad6002417f82ab067603ac6564041801200bc4bd803100120a64017804100aa151a020c03100120104017898b0a0a013c0974041801200c40178041129a1b3c2f6897c808301340048299006200bc03c80410a8e24f408989508083002401880790ad600bc1df80410bee257a03cc15b19910106018856b077e17dc026802f0012010400f89470bda258202ac5ed12a9013600486f48083253c2e5892a806300240178931121a01040318041001200bc01882990caa1bac2178f5d1e0603cc1d682810cb63b7c6ea873f0419010600487170082002403c8156808303d40048299005e01044ad80ff005e00242cd865f06b6309402a81b5009a057410788e3127e248c4af8d9112d10106004802f008200c2026c96b128224946c88974808301040178009009a25ac4a08925091a25b2026c0bf077e17641f6802f091e247402681aa817f00bc4a4891f127612344a54041801200bc0ef8f5301d61414027802f091e17bc2bf80410f8e1f2475b87270ffa3a1408f819110321aa44b689751f161a1c05f896a83230fb40f2898a82af002466440f580121c5a071c02f128902ce0d684d480f3156c7ae81751ea615dc204870f01f60e7418f80b3086901ae07d87ad00d60432027c62b12f5013649384e712510106017892a8063027c00c892c8017028c0238108801300240268005009e013400280090146197c126803101ea055c002800904fa18340758407009a07540dd856b0322028c020800b07de32cc3ac807903a6139c252873301c62f22020c00500120134660800b87fe09f40518135001601020ddc005001201340278005001220cc002800900ee07545238a330322289c13e804d039e318c51c82bf145e1dbc0f2860d07d606ec50e41d5800a0494026403184fa183420380310c321d6425541bb801628e2020c10905aa0884037400b81fa028c09a87d508964152004c0050caa00240dd8041009a0014092800b16fe17b45ba84df1981002e02680050b12002402083f50322028c1e1800b06ca075453b8bc905c61a3446a41d5832201340518009000a01041fa800b06ca016427c85ed0e66147c3468bd309be2ee20ddc1910012013400281bb0a8e2cc427c85ed0e662ca409284df1682099c59a41bb83aa0644004804d000a04940dd8b7f172a17b46318b7509be2e1a0ddc191009a028c00483f5000a0494005836506e606ec53b86190a1209d20ddc1910012013400281bb09f217b43998bb90e4e137c61b8bd283ab2bfc5788191001201340028125161a1244631876f1606137c57c4009800a19540268191000a07541818059008200242b38a33144e1bfc2c489f305c635cc68684e703e507560ea8005039e0134051820b03c6289a105c3ed032201340518005024a078c5198a4703ca318c3b78a3903e7137c51741e587921f2462e87ce83c73d4c7ae810f01ee03640f541d5800a01345068f531eba215c07b80fb03d61c6c58380d903aa16420d4c0a3119a06a408741d5828a0146051844b090e12140288269072106a607580bb03a61ab42b940e388761f02064c64d0a7500560f58014809b064402680c9174a) (q (ReplayFast.packedGroup 6 0x2c00a8c21002a002c3708fc30a4e0054005821d000e002c00a86e10866224402d86a70be61acc33c805102f624ac498894500aa159c4b383c905de0fcc0b28c2f131639ac18483131acd01467d083ae803f0f5406480e10c8e0c44040888d0cea09b4212401580161954370800b003e149c00a401f8822027a00ac0151236002a00ac00b0dc20054640895b00161b8400a8c8112fe001c4958945085e24c44a784f90e661c9c61b8ab10ae6127405d897b023a1ff41e3898b13060994655401984f608c40f882df01da0d74078861d1a72135c7bc8de8802b005400c8931003e1ccc4ad81af12ce253c17783f31316251435a8c708033002c00386e101e63d7400c86a7085605741b2898b0d6a24ac4a2894f0166259a00ac00b0dc23e8403f8a610dc2002c7d080150cc201fc4f980ed000e01442b38a5b07ea06a4029407f8dc2002c7d080150cc203b400380510f720ef41fe82290152014c05188cd09c63dcc05d8627037a05943928b5505462b9a00ac0070dc2002c7d08015012e01fc029c52500a62ada054c9ff142a1ecc5064097840a003c08240519382271c4ee899f133626e4078812a802b1b840058fa107fa08a421580070af215dc0798f03006a3d4c7ae8c8f0e7e17e4779856301ee00540cc83490a1e012411b861b0a4a3674538402787ea1ad40d681d105f639aa00fc5bf12c213e44a3400b800e1b84005801f0532009c33683ef012e01440178d8d1c16170c03d873315361ebc59a405183960a64664815b05560e4c0bd87df12cd00ae2df8165035e0efc47b836705de00aa01ec6af006f054c338401f80161b84013801f112200dc49885c3005d007e00f80070016009c04f803702b615642e182ab059200bc3aa8945129e1c9c1f0403780163322013c00b0a4e1a3a00fc66d0017001c2b386e10016131c01e805107de025c01b815b0ab21a5416485c3004e0cec02d865f003e03ac353862903a61ccc3938d3b015218dc5988b290a662a6a054caa5018e2d3a013c55905921a540ad8567015215f405b8027016102de573852f151d009e25784f901e2052439b8aa515361c04013863681631564164869502b62d545648465166102a657c8b4f157e119459440378dc2001c005803d00a2025c1f7856701520cec81b80eb0a72074c16487330e4e34ec28f80370f2d02a63708007012e147c2228b03024a1e5c01b8d3b0e4a39b427c8bbc806f131c05d80c7175e1bdc321803706d6205a04bc09702b6156434a89c7059227044d4863711ee1a9c170805b1371014601e800b000e01442e18cc080a333040ad855916920b240f6403d801600f408085c31a1900f63708007001600f402880a9145e14946868a2902b6156434a8a1d059228541f589ff17ee0d9c4f982eb0c320b84339865f141902a63708007001600f4028889101e63c0c42b81df00323d4c7ae86a70ca20aec075815d0152147c3cb8b591606031c170829a81532be45a7845f157d01464cd885702020aec04b403d801600f4370800b1982156401a8a26807b0404513401f85e21472005c0070dc2007c090800b0dc61984362803d02de016c32f90370ce619c435385410b9a17cc31c81530b3219e45b285bf0c6e1ccc5a087271cc2147c08e8f750f1d00f60058007003e198436283ef02420f0c37186e1007a2d94201876d09f203c439987371cda1c9c3ab8775037a02ec0288adb0bc6191c1888675111a174c0f486da80a302d420182e104f60b1479d82cb06ca194410786dd05fa054c446403d8016001c00f86610d8a04841e186e3035a1b842df87331cda1c9c3ba81bd03ea02ec542902101d600f456d864d0a4a02a201ec5bf0e720b8401e857d1921002e0038121003e1b84028889100b6197c3628e890ce619c42e6863903d22d242df86050e661c9c32c80bb00163302028c01f00a2181426f89ec80a305bc003801f0cc21b140908aaf0eda13e439987270cb234fc05d811d0c0a30ec660401f8dc210f402886e3003e224402d865f0d8a1db435380b115b620cc5a0863700d22d92058c00702421b8429986290ce1007e003812100a20f0c371843d0dc205bc00f86c50d9a1b8427c84e701e21e5439987370a4a19443cc87010152176c051845b0ce210fc252401f8aee10240798857003e069c0ed86a716ca2a14075829e80a310f400381210dc23304028840700b6197c81b83290eda150429c80b1155e20cc13e83711faa051428640b18a6618bc5ca4051800e04840d6843d02de0144362876d0ace03c427c87370e762e5438087410a2a176a028ccc1000e1b8400c8577081203cc42b801f06062f740ec81db012605a407b844100de0514028860480d3079c3384035836615dc20480f31e06215c0ed85b10e7e02da00fc01f0031009e28b84e0803f0c0c29e4007893e1b8401385610e2620ec034861f000e056c34a9005005e24c44b9895b128a253c2328966800f009c370883b00d2001c04f802f006a32bc00f851f12ad007e00f883b005e0d1c34180b117fe02fa061c65b0ce502c628f8962800f009c37090070ac20d1c2ea868307ca01a40d890311d4e40bc058811d006a1a84003840319820db42a880bf862e30b42df4035804e1b8430f8d0c804f01a4370849f004e037c00e816f0d8a0fd401a80bf013e1a3c06481971cda1dd407186e31682) (ReplayFast.packedGroup 6 0x9b6002828e84cf00143124265800a30a212ec005105d09460028632849700143b34241800a216a11ec0050e8901860028060847300144a14237800a2a3211ac005161508b60028bb6844300145d44217800a2ed210ac00509dd084e0028b0e841b00145a6420b800a2d1a103c00516c508160028b8483e700145e841ed800a2b4a0f2c005177d078e0028bb083c300145c541df800a2f520edc00517ad07660028a2c83ab001450941cf800a28920e6c00512e107260028b92838700145b941bf800a2a620dec005164d06ee0028958836f001459c41b5800a2c5a0d5c005167d06a60028988834f00145514197800a2b620c8c00513f9063e0028ac6831b001455e4189800a2ab20c2c005159d05be002893682db001453e4167800a297a0adc00514b1055e0028a4c82ab00144f84145800a298a097c00514cd04b60028a82824f00144e64125800a26fa091c00514f10486002899c823f00145394117800a2f1a08ac00514e9044e0028af6820b00145824101800a2bba07ec005165d03d60028bc481db001452240e787863e045fa40e383ee0f6c748863d094503261ed838b18be0c74447861305f205e205fc00513cd01760138030806738142898e1c804f001402e82891fb602144f383e7000a02145ed8289004e290c4868857022e1984584835f0dc210845da4027800a2f540428bdb167a15bc05f8bb5004e2c2432f80330dc2016c33986710d4e17cc0a986370d5e2d82019c005178a2cf45ea80bf176a0a242308c6316c22f3c03c82bf150232645d181c705ca07c40194027800a0fbc5ed86b5035a0b8425e8b6108062f1427c80f1069a1ccc39b8365004e31c43ab82ec817f00141f781ad0c5e127418588650e4a09e4584860d1cda0612059cd911c562c3203bc07509f9017602e80051fb62f5202ec005017e02cc7ed89e715ae001402e8a4300ee215c0d38b0906be2d843da818f150101760028bdb07de0174584865f1fea03ac30187331cda1c9c3ba8c37047615ec5e7811d0dc240dc02d83710a8214e4286405d800a2f6c35a802b16c20324002840317b6017437086db0dba2f140f3865709f219d40f48733064e188a02ec00517b601745e240c9800a2f6c35a802b16c2150429c8bc509f21ccc73687270eea30dc24b823b0af62f3c05d811d0dc2001405a8bc501c62ed40648ba301460424286850b1ef23cd422584ab1dea199430c880881c7100c32380e108fa223436d40c98ade13e4257845d09ca03c476c40bf800a3f6c59e40b787de0f0c438825d025a1dd2059c0050aa60212058c005155a321c58b40a9800a17f204fc0051745026e0028b60810306dc0b6407f800a2a0203dc00515ad01e632f840704320e147c482fd05ae1ac4141809b042d01660028a4280ab001459e4053893e00c2020c005008101360028b08808316945514035800a2f3a018c005172100be0028b7c801300145ed4007874e0762002c007000a002414c4005800e010459d8005006200bc2e18031005e00140808007000a00c401a80530606060c0aa8055009a28e202ac00703121aaa029c053006101360938c4e806300140038009006201342e18982809b001c004851f130d00d600380311e82001601a802f009a007401a80550a5a0f2c0028375000e00bc0c18527147e32ac43787770ffa0c6c5e54005800e00140208b8c80ab00d40268055148e00740174055806a00145ca800718062f62026c03500a6001c02689e303123a2c51f83ed07d62c1c1ad8b5c80a700146534035806a261c026c007008100d60038008800b127c17386eb000e15e401a8005006201040268594800b001c62c8004806b001c01a8053000e1bac32f8655000a40dc2b2805b0d4e00c402086710c7e18e42cc8a3f130e0fa45ae4035806a001c029c041167500d60038041147e001c02089e3000e010400484ff0862261a019c45d1bd100961ca842a80330efc1b986ec802b3d0c7cb81c2800f00643708015000e00ca00cc01507fa045400a849f000e278c37080191f42009426987290ec61c94736802f00f215a401a8bd900a62d74217838100aa063427f40539dfe048c51f804d0a9d006600a8019000e1b84019c033006b405c02c4033800e2cea00cc019204e0052012c007130d006600a83af002a127c18180070dc200941ca80b5085e00cc29d89e3006a0f24029805500f213e43998727037a134c05d8019126901e60038bc080ab001c51f4053800e2b52019c007005e261a012c01507fa0c0c00386e1190208a401980ed004a15f46bb8d9b046629fa01ac007160d00ce00380150caa0c0c5838033012e29fc3d98ad48067005448d86550dc2320424f80070af203cc19180351eba3d4c12880f70e7e19e42d185631dd207ac103850f0092209c56a40258afa362a00ac0070dc20054371803317b22cec02c869507be16cc0124033802a001c370830300a6131c02a85c31156205c080807b1076190c1d3868320ae00cc05d8bcb147e2b544f18dd707461c945ae8e6d05fe13fa02ac02f06062ecc4c38055147e0fbc5e084c300f2278c03f8b07037e0cec56a80eb0f22127203fc14915aa04943898559055101e65e08079200e3a9c27f86290f6d015644881df01e6215c5838ad50d4e2d747ae82e102cd014e00a86e3000e2f6200ac0071719002e7b9819e800f))) (q (q (ReplayFast.packedGroup 6 0xc4043825100fe0df401640e780fa021441980ef121a02fc018808d10fe016448381de8197094403f407d811a04f40d4807d017e032c073800500aa134c3928e6d00b2382c0f284f90209039e0e681cf036a09f4269407d806210740d480cb1eba05740b98055017e134c0ca8727009a01f43bb82c502b201ea065c0cb0062072c03d80bf0352039c02680bf0852085c05f81a9058a1ddc07c8727092e02ec25c81dc81cf10740428197046a0b841f682eb01ce08b40c081f2839700c405f8085019621fc026808702770b8403d40cb8062013409e80cb0d6a021405f81ad0352016407a81df066604ec2b6831104a600d41358216819702fc1e181cb0352077c05e808702c20b8c0e4807f023a07f2048c091004d02be0508c9d208e2f8c057824908dd023e38d8501011d013e05c84c1009e032a117c6eb19e107fe2f484d703fd089e68c82a71a3901260248274842b085468582b11c61085615682bb1a1107fe15f8f15042900461c580a1208e327428182d1002202bc237411387de0fb40ec890d022507d6130826303ed06963178216833b0d3407a416588060bd419f40a39cda0a0204ac07f0062022e026809b03ea016462181de81130904018408780b2077c29b81a880df085c67f807a80bf017c03f406d847e3c9202fc05f06fe0e0c0188055004e15143f3816500f5017e05182b500be0e2432a80a300fe0674043850f00da022c037833901123dd42f8854103fd022e0518df680db0674287808b012a028c1138c0900da0fe42cf832908aa0694213406f8fce01bc3f3822f055a1e12117ce331c2a08cc6fe408780fe017c32a83890fce02142d6806d014608bc6ce406f854a1e1202fc39100be02140458095014601fc0cd819d07b60a3c037829d14de333c1458d9c80df066c03f80a30116017c14783db0062000c18c806f14de3c1c6fb80870136013417182111c120aa4703428f9066089a037c0950116017c037828f006105960f882e51add017e03f82c1072200c4161819b121a028c04d807b00b20b940ef816500be0a4c07a42c38336025405187d514de0ad60ef82b500690b06018807f00fa013404d82770e15033e03f80cf1add08562388214857f11c4231409f89ca027a15ec48b013d0aee24a809e857314a404f42b58a42027a158c483013d0abe23f809e855b11ec04f42ab88f2027a154c475013d0a9e239809e854b124c04f42979db60a5a040c385010107261f78e6a826302940e4405183061a9200bc131002d009e205802680330b8c00c40218dd60142006c00d0041090e118824284ef09dc11b82e302ad0a8e2a585c0853f13c412b427d8d5a09f2085c74907250116022817e80df01bc3ea810a853b01bc157429b865e1ef214cc4f50a210a5e7be8f7905a90a4e179809e852313e402640438086116406f810e83ef12ac0fb809e84f304dc0d44275894e11dc04fcfdb013d09c6138837906ee06d2138c12f06ea059a12ec56d0131095e35a84af1fce110a128c2e500f504ae03f809b009a016402a812b03bd080e244807e824f1904101869919a1036600180d8824b0f141e7818880e33d740388f5281ff03fc0da83c3024903fe1df83c9024d01060208212814f029c62340578716325402b80730eb503ee052814b0c320434339867501fe03ec01c860882ef101c0bb424f886213e202fc3551e9d008e12b8f9300be2fb41198022845f16b47a64121825a055c0908d91023d088e2fa904c8403184c31d405f80be383a056c211015907f61be8eb883ef07dc24a849308f6345a0fbc24f0932120c72c414f87b608040a741b186a240520c5c0f71ea504f60428008802f005c2ba8555052a04f4220871c804b3ab401240fd87de207c30140e3810a065a067c07b03e20152064c0f9035102ce07e81d501e202b2040c0e303ee032475c80cf0a32146a03cc08d010201e413c40819066023404080bf06ca0bd45f882d100fe361c02c807b05ca021400480b306b239b432f8d9b01ea02f441f8da081671b8405a865f01ea3b046d08d9909ae366a040c2230101023604681a8805b00b420182f50cbe08bc80782551b720eac032402d86b600b2046c18304a209741b2803106ea015404280090d6a02cc1ed81f7011a128c18880bf023a085c73081ad01ea12bc39281df068639b46c6803502760162059c18304a200c41ba805504ba0bd41b284030166197c1ad822f201e36e41d583b900c902ce1b2818304ba0944018837500aa01ec0d8818b00b202cc370802d81e63c0c016829c8167013405f807b010a0024018868b01661ddc0ee872704a500b62bb82f514ae185c0fe802d04e1062e018804d07da060c12e836504a20dd402a81b1017e021400480bd031506c6042800905ea060c0d8893307ba012c02c806505021ccc0ef87fd0a4600d40a687e3042e1a0c221406585ea197c10c822f0e3e0d4c16c80650bb9081e2a680f48393186413a40c79b22031c0e4820707d62592129c009017e094c01a42898ba2175c33a40b3842e00c405f80b300f503661ed83bb0f7a0d5c06c8288851f01fc02682e31cfa026a145ccb91e99082e080821104150a261d48afa85070f1420a4281809a13e407a427d820213e401740438942010c22b4005800a1f7213cc0050dcd04de002813684ef00143bc4085800a0212077c00501dd) (ReplayFast.packedGroup 6 0x3f44213402f811202fc04286e100f6031c10b40298ae202da00ac42f001605d4001400d81aa000a005c015005200d400583a707560f74017865f05ae0b6c337806f0ebd002e00a8043006a014400e803f0192407c09f800d019a01bc10483b505ee234c2138fd50016043201fc029005e197c33886e10cde101c194813d017e007400a804317fa00d402c80bd00a20494018803f0e4e1ff412d823b0d7e0ed41db811d0d063f5416b82db06620a6c0fd875e807f092c32f8bfd0e661ddc0e981d110e203ac13380890c1a0b641da825f04360caa017c0bf003a04f400a804317fa00d402c8051005e00fc00a804317fa04f4028801d006a01640188049011a028411d8497023a02ec0059020806b0054734800301aa0322014c01500a218a4000804300c60bd4734802900060eac31080d5006a24cc0328162806b007409e8063002a39a4001805101aa023401a4063802a03247a5806900a204f400e806f00c60162037c0c900860302034c0c900860304044404380862fa400a404386ca0054028813d003a010c02c80c90716018e03f80310097092c092807b05ca077c43b809a8087014409e8365002a007400180d506fa00d601881250196021a017c125012900a63ed83dd000500560ef80f5003a0164028807b019200a409e86bb04da00542268035035e15b42788257042d005600a80c90052010c09e86bb0d3e09b424f80a90096389a00ac13d0d7609b401480c9093e014400e81cf040a07840c4802f035e02f427882570386039422684c1090217ec00a402980c600a43758fa1019100a609e80030051018e064806311d20172031c05f00a204f435d801d04da1a7c03183fd0dd6320401080970452080a031c0030721010e02f849f021e018c1c881710085018e09e86bb04da014434f805f021e037c03480cd021a007430c806304ea132421d8607056d010e02f813d0d7609b4028869f021e037c021806880c701dc1118f788087043c06b810d03420a5403a804280bf028402f4051819219540c9805d003a01444198193027a195402e80bf00b20f4414087330e4e125c11d80bb023a163c04a405180a2195401840518816000c06e80c90a8a043a025c2e500fd0126026819d00f500fe0518724805302fc02a8031006a171404d401d819202142bb81b310ae3d747a98071011e05a407b8427003204642d8873f199a193c06d8007023608fc136814b08a201ba00ccf5301ee3d740b4842700e2004c04784230092043a003c01d000d005e0b781bb03e208e2003c03f003215d42aa80170fee106c06b80cd03d6001a00cc029010200fc486807d010a111c08d8c4d18a2012c0288d9f00c606940c6818f030a06fc11b81ed09e200642b6877d0131018e11681ab03e608d40ed84f100321df412e811680a302140eb826d1b45012e0b3811f022a048c096815702da15b4344829e807f00fc0258286807f00fc0778063073201446ca403f807e03740a88081921a09dc03e403f81de018c486803f005209c403e827708d100fe3fb85550aea1c7407b8f8f074e00fc123405180c6014200ac12f0312040416f81b5016235bc7c980151f361f9c7c8855b048a1a24102407d80c600c2014cca5096210b406e80d30a7200a46368111007e09ba03cc38b004d010e25281f70ba2010a034c10d00d201bc03a8077044611aa037c06f1cb634741558e5480df01bc72582af1a2501be15e822680d33d5c229810e808b040c022403784ee04040c482df025d000e05f802d006201a40428857006e0204062806f000601e407a8005078610643ba8e6d052101e60168857006200dc0348085018a01bc001807d01d9000e42b8085080602fc370804d00b202d401382f506fe0f6c07a84f90e661c9c730811d0bba000c03c8eec818b02fc10b804d00b201ec2148149022d02060188037010202be09d804c810300dc018806f009a0b8c03f407d80de00b40188037010a02fc013840305ea0dfc03e80031dda1ac403c400386fe100c04086b1044a0acc00140818806216403c8d7880fb0f6c1eb407983ce1abc17a840303d21c8432b82a280070f6c1bf82f502ca08ac00181b10b5609fc65f8143029e213a037c02d010201740164037806202140168857004e20cc03480bf00f201bc03c807d006200b442b802706fe20cc32f8069017e0f0c01b8e2507361ddc03d8727093a08840ec81e309b603f203cc07d006202140168857004e0b444198069017e01e401b812105ca038c0c681910c5a0b1a03ec085005a00c442b802705a20dfc4198069017e01f403c803704a2048203cc40d00f101f60428e1f00df01ec03c840f07de044c076862f073d01a6018802d00de02e401382f506fe2fc40a1806880df00b4018806f01c2178c32387e9062222342ef81e9004e0dfc04085c880df00c4016840300de1b8405a802706fe01f46bc8eed015e216203ec6e1007a195c1bf80b50d5e07a40a98107051219d47d684cf1832185c068813304ee109c10a403d816a00f477a406f805a215c0188085009a002402c820700f501a6062816b034500b603e890d005a023401b805901fe02fc01880ef10e21ddc393890709a606da01bc90d017e1b8405a805b0cbe1abc01b803100b20fbc073807f00d201ba073c585050a0804339402d80fa02fc0428833121a21fc04680e70dc2)) (q (ReplayFast.packedGroup 6 0x1b840048007093e3e8405f80ef001e01643f58004801f02fc00381bd0426075405981bf184600fa005c015001606a40078619026d003e009800d0dc2005400080090cbe004400580310352007c33a800f0066042401c8018801f00343708675000e002400880130cbe1e1c00787d3007604da005c011001600343708fa103de017200ac0110026197c00686e100120004003803107fa0094215805f021a03ac0954013800200c400686e107fa00547568012802b00343708673045e17cc33885cd001216c400d800b010a3e8421586550c36017c2d180470219004e00686e10856003437080090ce60e5430c8278801b000c00680090dd6001c133843680232fa4001400d8002003402980be801b002409e8001000e00c402c809b004219547a583f3009a01ec02a800d030e002437583fd00423d2c7d0842b0452017c011807e801b0a8410b40098006127c05f86eb190206a4734821d009a00541fa80051c160152002c1b7049e0792001c0310003102c00080050326000c0008005001202842058193193a010402b805c80130024370800700b203d4002840b011200040c980bf027a002c27d818300520c0c0134009827a0014463807f078a001c0454005800204f42058085000a0024008800b0cbe004c00680170dc20cb2006c0110462001420580010026197c00486290ce200bc2058001000a004c0064017881608c404483c5000e005c172818d0322063c25786c11006201c3cd877d10e202fc055904102820e4405d8487013e131200bc00704960a0a008c009000a000420580850cbe004c008832c8027002c0018135038a050403683ab1fa90046370800500120004042800d0242009c0038010801b001432f8407001600240009041038a05042ad80d707563f5414b860d05ae020c08184f5002600342854013890e07d410f400d88da39ec3374009800a0034000800b03de0022006c40b0002002c0f780030462022409e800700960162004c0090026003403f40138002002c0f78026801b002c05380a1038e003434881f70cd613dc100400d8716002c0a380a70142155c32f840701720cd4505832f1faa0b5c009825f053219bc7b2810e8013102c001865f080e002c000805b0ce6009c03f80790be61acc0a3867914160cbc1464005809a000409e800b000a001c02c86b500f6026c07a81df01e2010a002c40b0006003482081c5028203340b883a9006a0e147a18037019d0006042800900020f14205800b011a001c00284070cbe0074077802b0ab600b400b8139007a01ec3df88070efa0e6c43782e502aa3d142c2403d800e076448381e2802f0f14003824b082e1dd43bb8e6d0ffa005a016c55b1d8a1f5c190402b800a0004205808d000e02fc01682790496099c0bd86f31aba18a43038396803b00041e2840b00160234003801d017e00b40ee824b1e710076002804f00150016000840b011a0f1400380ef00b2001c00284170eea39b405e89070bce07940788104802f00743df800701de005c0ec883d0441007600e818e80030f14205808d000e016401e80010252028c3ba4001807a013437082e300fe000430980c2800306a40ef803d009a0b8c03f86e1000200ac02286748057001c02c81a91b1a1ccc3fe803d015e01341e286b5001618a40bc886d00aa1b0c0158683067a026a000c00700b206a40ef8d8d0e6a1da40b0840b009a0b8c03f80af0dc21a9c02886d50572186405285bd0c52079c0bc8001013619fc0fc8049041e042a028c1df035219cc022c619057100f60d4800700b21b841e2840b0016023432f903300b619cc2a085390aca021c0ef85f302c200f405f802d03921acc08e86790a1900f6370805b0cbe19cc2f986710b9a1a9c0ef90330a720954003805900160144022814d007a015431b809a80a309347fa87ed064201cc6964045810a01ec2d182e502ee1acc10c807e80830704048401d800e08e40c8883d034d00661398ebd03ed005e0d387bf0419005602c80079eba01c400e800702be005c0d48eb1011a102400a890d0f6a06cc0be808f05ee00640bf8d851b2a36a46d3813700ce07fc0528daf006e196c1ed8127114e1c8200cc0170352001c7588015072e0064019c0a5026d006600a8eb1072e3d741d6808f00e200740af818b076610242bb810f03ee2fbc21182691dbe331412c80d901d1005e2048577003a001c00a8f530032235c07b8093084e07dc73c8bef00c5001e0038015002e01ac00e86eb1eba03ec2158fa11e0603cc32d8ee9075a3bcc39f82591479005e00b80bf002a00747ae80711ea6111c07b83930352011418f4017802a243400381b900ba0e4c0d487b5026204da003c90d002e01040038033009a01fc1718030800f005c00380508083005c003804100a3195402e404180fe005c0778033002a0e3c1328007017e243402687b51c0a082c108823d066e084a019c01507f60e547504017800e019402e890d00ca00dc00a8265071e387c0288243002e0104019872300c221aa028c05102cd01064868037002a001c05f80b1008208f419b80ad02cd019600a83fb003a1bac78180f30cb610ac01280639ea603dc7ae81eb033606641694051802a04f400380bf07a206b435a890d02ae05140ad816f04f61cb2024c6190b7a0274535404387ea06bc25f8602807f0fcc2f24035833e) (ReplayFast.packedGroup 0 0xfdb000219540014001800200c400a800b0026197c008804d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25318 : (runProg 6 (evenMask 217) (s25318,get4 s25318 0) p25318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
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
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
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
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  intro h16 h44 h46 h60 h72 h80 h88 h103 h104 h107 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z5220,Z926,Z926⟩,⟨(R u93 Z1591 93),Z6066,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),Z7556,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z163 u8 8),Z4370,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1077 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1826 44),Z6430,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z352 u103 103),(R (R Z4661 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1304,(R Z5566 u107 107),Z1304,Z1304⟩,⟨(R u44 Z2152 44),Z6807,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3335⟩,⟨⟨(R Z564 u107 107),(R Z5036 u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1444,(R Z5730 u103 103),Z1444,Z1444⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R Z7410 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4096,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R Z5260 u103 103),Z979,Z979⟩,⟨Z1645,Z6170,Z1645,Z1645⟩,⟨(R u113 Z2714 113),(R Z7637 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z184 72),Z4434,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1120,(R Z5448 u107 107),Z1120,Z1120⟩,⟨Z1860,(R Z6502 u104 104),Z1860,Z1860⟩,(R Z2996 u124 124)⟩,⟨⟨Z466,Z4908,Z466,Z466⟩,⟨Z1345,(R (R Z5614 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u44 Z2244 44),(R (R Z6902 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3430⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5088,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1476 29),(R (R (R Z5776 u60 60) u107 107) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4198,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z5301 u107 107),Z997,Z997⟩,⟨Z1723,(R Z6262 u104 104),Z1723,Z1723⟩,⟨(R u120 Z2773 120),Z7688,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z264,(R Z4530 u107 107),Z264,Z264⟩,⟨Z1153,Z5479,Z1153,Z1153⟩,⟨Z1943,(R Z6606 u104 104),Z1943,Z1943⟩,(R Z3182 u46 46)⟩,⟨⟨Z498,Z4955,Z498,Z498⟩,⟨Z1381,(R (R Z5650 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u109 Z2318 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3491⟩,⟨⟨(R Z718 u80 80),(R (R Z5124 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5825 u60 60) u103 103) u107 107) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4306,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1023,(R (R Z5349 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1783,(R (R Z6334 u16 16) u80 80),Z1783,Z1783⟩,(R u127 Z2828 127)⟩,⟨⟨(R u72 Z289 72),(R Z4589 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1203,Z5525,Z1203,Z1203⟩,⟨Z1999,(R (R Z6764 u16 16) u80 80),Z1999,Z1999⟩,Z3264⟩,⟨⟨Z519,(R Z4994 u103 103),Z519,Z519⟩,⟨Z1409,(R (R Z5699 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2365 109),(R (R Z7306 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3555⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5175 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z5954,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),Z7498,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z932,(R Z5229 u107 107),Z932,Z932⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6086,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2651 u56 56),(R Z7569 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z167 u8 8),Z4384,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1095,(R Z5423 u103 103),Z1095,Z1095⟩,⟨Z1830,(R Z6450 u88 88),Z1830,Z1830⟩,Z2965⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R Z4682 u60 60) u107 107) u124 124),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1315,(R (R Z5578 u60 60) u124 124),Z1315,Z1315⟩,⟨(R Z2183 u108 108),(R Z6820 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3352⟩,⟨⟨(R u44 Z569 44),(R (R Z5048 u60 60) u124 124),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1451,Z5736,Z1451,Z1451⟩,⟨(R u49 Z2490 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4114,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,(R (R Z5274 u60 60) u124 124),Z984,Z984⟩,⟨(R (R Z1656 u80 80) u88 88),Z6194,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2734,(R Z7642 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z191,Z4463,Z191,Z191⟩,⟨Z1139,Z5457,Z1139,Z1139⟩,⟨(R Z1868 u108 108),(R Z6538 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨Z476,(R Z4913 u103 103),Z476,Z476⟩,⟨Z1351,(R (R Z5622 u60 60) u124 124),Z1351,Z1351⟩,⟨(R u44 Z2251 44),(R (R Z6945 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3454⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5099 u60 60) u124 124),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),(R Z5791 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4243 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,Z5313,Z1001,Z1001⟩,⟨Z1749,(R (R Z6294 u16 16) u80 80),Z1749,Z1749⟩,⟨Z2777,Z7735,Z2777,Z2777⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4542 u60 60) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1167,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1167,Z1167⟩,⟨Z1969,(R Z6618 u104 104),Z1969,Z1969⟩,(R Z3205 u125 125)⟩,⟨⟨Z502,Z4970,Z502,Z502⟩,⟨Z1385,(R (R Z5660 u60 60) u124 124),Z1385,Z1385⟩,⟨(R u109 Z2324 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3501⟩,⟨⟨Z722,(R Z5140 u103 103),Z722,Z722⟩,⟨(R u29 Z1506 29),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4330,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,(R (R Z5370 u60 60) u124 124),Z1030,Z1030⟩,⟨(R (R Z1813 u103 103) u107 107),Z6358,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u120 Z2871 120)⟩,⟨⟨Z298,Z4596,Z298,Z298⟩,⟨(R (R Z1224 u8 8) u56 56),Z5533,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2035,(R (R Z6782 u16 16) u80 80),Z2035,Z2035⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z539,Z5000,Z539,Z539⟩,⟨Z1415,(R Z5709 u103 103),Z1415,Z1415⟩,⟨(R u45 Z2384 45),(R Z7342 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5190 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R Z5982 u88 88),Z1553,Z1553⟩,⟨(R u49 Z2587 49),(R Z7503 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4062,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R Z5241 u107 107),Z941,Z941⟩,⟨Z1624,Z6118,Z1624,Z1624⟩,⟨(R u120 Z2660 120),Z7582,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z175,(R Z4392 u103 103),Z175,Z175⟩,⟨Z1105,Z5429,Z1105,Z1105⟩,⟨Z1834,(R (R Z6463 u88 88) u104 104),Z1834,Z1834⟩,Z2982⟩,⟨⟨(R u1 Z408 1),(R (R Z4698 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,(R (R Z5595 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2187,(R Z6828 u88 88),Z2187,Z2187⟩,Z3373⟩,⟨⟨(R u44 Z581 44),Z5062,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1461 u124 124),(R (R Z5744 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u49 Z2497 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4136,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R (R Z5286 u103 103) u107 107),Z989,Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6218,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2757 u56 56),(R (R Z7652 u88 88) u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4507,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),Z5462,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),Z6567,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u127 Z3043 127)⟩,⟨⟨Z486,(R (R Z4934 u60 60) u124 124),Z486,Z486⟩,⟨Z1357,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1357,Z1357⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z7071 u16 16) u80 80),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5106,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5802 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3718⟩⟩,⟨⟨⟨Z87,Z4262,Z87,Z87⟩,⟨Z1005,Z5330,Z1005,Z1005⟩,⟨Z1759,(R (R (R Z6303 u16 16) u80 80) u88 88),Z1759,Z1759⟩,⟨Z2787,(R Z7743 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z277 72),Z4547,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1190,(R (R Z5491 u60 60) u124 124),Z1190,Z1190⟩,⟨(R Z1974 u104 104),Z6654,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z3209 u125 125)⟩,⟨⟨Z506,Z4979,Z506,Z506⟩,⟨Z1400,(R (R Z5681 u103 103) u107 107),Z1400,Z1400⟩,⟨(R u109 Z2357 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3536⟩,⟨⟨(R Z747 u16 16),Z5146,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),Z5845,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2551 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4338 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1037 u88 88),(R (R Z5379 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩,⟨⟨Z320,Z4615,Z320,Z320⟩,⟨(R u29 Z1266 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3317⟩,⟨⟨Z546,Z5007,Z546,Z546⟩,⟨Z1421,(R Z5719 u107 107),Z1421,Z1421⟩,⟨(R u45 Z2397 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3596⟩,⟨⟨Z894,Z5203,Z894,Z894⟩,⟨(R u29 Z1564 29),Z6030,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2602 113),(R Z7510 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,(R Z5252 u107 107),Z967,Z967⟩,⟨(R Z1630 u16 16),(R Z6138 u104 104),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u120 Z2673 120),Z7631,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4411 u60 60) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1114,Z5438,Z1114,Z1114⟩,⟨(R u44 Z1838 44),(R Z6486 u88 88),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2992⟩,⟨⟨(R u65 Z447 65),(R (R Z4723 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,(R (R Z5605 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u44 Z2198 44),Z6853,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3412⟩,⟨⟨Z594,(R Z5067 u107 107),Z594,Z594⟩,⟨(R Z1465 u124 124),(R (R Z5762 u103 103) u107 107),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2502 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4179 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R (R Z5295 u60 60) u124 124),Z993,Z993⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6246 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2763 120),(R Z7675 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z244,Z4519,Z244,Z244⟩,⟨Z1148,(R Z5473 u103 103),Z1148,Z1148⟩,⟨Z1931,Z6582,Z1931,Z1931⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z492,(R (R Z4949 u60 60) u124 124),Z492,Z492⟩,⟨Z1362,(R Z5638 u107 107),Z1362,Z1362⟩,⟨(R u109 Z2313 109),(R Z7083 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3465⟩,⟨⟨Z671,(R (R Z5112 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1496 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4284 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,Z5335,Z1009,Z1009⟩,⟨Z1763,(R (R Z6314 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u120 Z2817 120),(R Z7770 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4578 u60 60) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1197 u88 88),Z5501,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1984,Z6690,Z1984,Z1984⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z510,Z4986,Z510,Z510⟩,⟨Z1404,(R (R Z5690 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u109 Z2361 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3542⟩,⟨⟨(R Z773 u80 80),(R (R Z5162 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1530 93),(R (R (R Z5860 u60 60) u107 107) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),Z7490,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4357 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,Z5398,Z1042,Z1042⟩,⟨Z1822,Z6410,Z1822,Z1822⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z329 72),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1287 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u107 107),Z6795,(R Z2133 u107 107),(R Z2133 u107 107)⟩,Z3323⟩,⟨⟨(R Z560 u107 107),(R Z5023 u107 107),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨Z1430,(R Z5725 u103 103),Z1430,Z1430⟩,⟨Z2435,(R (R Z7405 u16 16) u80 80),Z2435,Z2435⟩,Z3616⟩,⟨⟨Z921,(R Z5214 u103 103),Z921,Z921⟩,⟨(R u93 Z1581 93),Z6050,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2612 113),Z7516,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z927,Z5226,Z927,Z927⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6070 u104 104),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2617 113),Z7565,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z164 u8 8),Z4374,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1082 93),Z5410,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1827 44),Z6434,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2946⟩,⟨⟨(R u72 Z380 72),(R (R Z4662 u60 60) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1307,(R (R Z5569 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2156,Z6815,Z2156,Z2156⟩,Z3337⟩,⟨⟨Z565,(R (R Z5039 u60 60) u124 124),Z565,Z565⟩,⟨Z1445,(R Z5732 u107 107),Z1445,Z1445⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4110 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R Z5262 u107 107),Z980,Z980⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6174 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2719 113),(R Z7638 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z185 72),(R (R Z4458 u60 60) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1128,Z5449,Z1128,Z1128⟩,⟨(R (R Z1865 u104 104) u108 108),Z6510,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2997⟩,⟨⟨Z471,Z4909,Z471,Z471⟩,⟨Z1347,(R Z5617 u103 103),Z1347,Z1347⟩,⟨(R u44 Z2246 44),(R (R Z6932 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3433⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5089,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1477 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4210,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R (R Z5304 u60 60) u124 124),Z998,Z998⟩,⟨Z1735,Z6270,Z1735,Z1735⟩,⟨(R u120 Z2774 120),(R Z7689 u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z265,(R Z4531 u107 107),Z265,Z265⟩,⟨Z1154,(R Z5481 u103 103),Z1154,Z1154⟩,⟨(R Z1945 u46 46),(R Z6610 u104 104),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z3183 u46 46)⟩,⟨⟨Z499,Z4961,Z499,Z499⟩,⟨Z1382,Z5656,Z1382,Z1382⟩,⟨(R u109 Z2319 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩,⟨⟨(R Z719 u80 80),Z5125,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5826 u103 103) u107 107),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2528 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4314,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1024,Z5358,Z1024,Z1024⟩,⟨Z1788,(R (R Z6342 u16 16) u80 80),Z1788,Z1788⟩,(R u127 Z2831 127)⟩,⟨⟨Z290,(R Z4590 u103 103),Z290,Z290⟩,⟨Z1206,(R Z5526 u107 107),Z1206,Z1206⟩,⟨Z2001,(R (R Z6779 u16 16) u80 80),Z2001,Z2001⟩,Z3280⟩,⟨⟨Z522,Z4995,Z522,Z522⟩,⟨Z1412,Z5700,Z1412,Z1412⟩,⟨Z2381,(R Z7308 u88 88),Z2381,Z2381⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5180 u60 60) u107 107) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2577 49),Z7500,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4050,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z933,Z5230,Z933,Z933⟩,⟨Z1606,Z6106,Z1606,Z1606⟩,⟨(R Z2652 u60 60),(R Z7572 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z172 72),Z4386,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1098,Z5424,Z1098,Z1098⟩,⟨Z1831,(R Z6454 u88 88),Z1831,Z1831⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R Z4683 u60 60) u107 107) u124 124),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1316,Z5579,Z1316,Z1316⟩,⟨(R Z2184 u108 108),(R (R Z6821 u88 88) u104 104),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3353⟩,⟨⟨(R u44 Z575 44),(R (R Z5054 u60 60) u124 124),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1453,(R Z5738 u107 107),Z1453,Z1453⟩,⟨(R u49 Z2491 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4126,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,(R Z5279 u107 107),Z985,Z985⟩,⟨(R (R Z1657 u80 80) u88 88),Z6198,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2742,(R Z7643 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u1 Z195 1),Z4470,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R Z5458 u107 107),Z1140,Z1140⟩,⟨(R (R Z1869 u104 104) u108 108),Z6546,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨Z477,(R (R Z4918 u60 60) u124 124),Z477,Z477⟩,⟨Z1354,Z5623,Z1354,Z1354⟩,⟨(R u44 Z2253 44),(R (R Z7038 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3455⟩,⟨⟨Z618,Z5100,Z618,Z618⟩,⟨(R u93 Z1486 93),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4254,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,(R Z5319 u103 103),Z1002,Z1002⟩,⟨Z1753,(R (R Z6298 u16 16) u80 80),Z1753,Z1753⟩,⟨Z2778,Z7738,Z2778,Z2778⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4543 u60 60) u124 124),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1169,(R Z5486 u103 103),Z1169,Z1169⟩,⟨(R Z1971 u104 104),(R Z6619 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z3206 u125 125)⟩,⟨⟨Z503,(R Z4971 u103 103),Z503,Z503⟩,⟨Z1394,(R (R Z5669 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u109 Z2326 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3506⟩,⟨⟨Z724,(R Z5142 u107 107),Z724,Z724⟩,⟨(R u29 Z1507 29),(R (R (R Z5840 u60 60) u107 107) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4332,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z5373,Z1031,Z1031⟩,⟨(R Z1814 u103 103),Z6362,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 Z2877 120)⟩,⟨⟨Z300,(R (R Z4610 u60 60) u124 124),Z300,Z300⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5534 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2041,(R (R Z6783 u16 16) u80 80),Z2041,Z2041⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z541,Z5003,Z541,Z541⟩,⟨Z1416,(R (R Z5714 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u45 Z2386 45),(R Z7345 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5193,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z5990,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2588 49),(R Z7506 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z959,Z5242,Z959,Z959⟩,⟨(R Z1627 u16 16),(R Z6122 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u120 Z2661 120),(R Z7589 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z176,Z4395,Z176,Z176⟩,⟨Z1107,Z5432,Z1107,Z1107⟩,⟨(R u44 Z1835 44),(R Z6470 u88 88),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2989⟩,⟨⟨(R u1 Z420 1),(R (R Z4699 u60 60) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1323,Z5599,Z1323,Z1323⟩,⟨(R Z2188 u108 108),Z6845,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3375⟩,⟨⟨(R u44 Z585 44),Z5063,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1462 u124 124),Z5745,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2498 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4146,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,(R (R (R Z5289 u60 60) u103 103) u124 124),Z990,Z990⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6234 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2758 u56 56),(R Z7654 u88 88),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4514,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z5464,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),(R Z6570 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z3049 u107 107) u124 124)⟩,⟨⟨Z488,Z4942,Z488,Z488⟩,⟨Z1358,Z5633,Z1358,Z1358⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z7072 u16 16) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5107 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R (R (R Z5804 u60 60) u107 107) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3719⟩⟩,⟨⟨⟨Z88,Z4276,Z88,Z88⟩,⟨Z1006,Z5331,Z1006,Z1006⟩,⟨Z1760,(R (R Z6306 u16 16) u80 80),Z1760,Z1760⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z7744 u104 104),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨Z281,Z4556,Z281,Z281⟩,⟨Z1193,(R Z5494 u107 107),Z1193,Z1193⟩,⟨Z1975,Z6658,Z1975,Z1975⟩,(R u127 Z3242 127)⟩,⟨⟨Z507,Z4982,Z507,Z507⟩,⟨Z1401,(R Z5682 u103 103),Z1401,Z1401⟩,⟨(R u109 Z2358 109),(R Z7203 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3538⟩,⟨⟨(R Z748 u16 16),(R (R Z5154 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),(R (R Z7482 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4340 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1038 u88 88),Z5385,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1819,Z6383,Z1819,Z1819⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,⟨⟨(R Z323 u8 8),(R Z4623 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1278,(R (R Z5548 u60 60) u124 124),Z1278,Z1278⟩,⟨(R u109 Z2115 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3318⟩,⟨⟨Z550,(R (R Z5009 u60 60) u124 124),Z550,Z550⟩,⟨Z1424,Z5720,Z1424,Z1424⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7401 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3613⟩,⟨⟨Z906,(R (R Z5205 u60 60) u124 124),Z906,Z906⟩,⟨(R u29 Z1565 29),Z6034,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2603 113),(R Z7511 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z968,Z5253,Z968,Z968⟩,⟨(R Z1631 u16 16),Z6146,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2678 u124 124),(R Z7633 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z181,Z4414,Z181,Z181⟩,⟨Z1116,(R (R Z5440 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1847,(R Z6490 u88 88),Z1847,Z1847⟩,(R Z2993 u124 124)⟩,⟨⟨Z455,(R (R Z4724 u60 60) u124 124),Z455,Z455⟩,⟨Z1336,Z5606,Z1336,Z1336⟩,⟨Z2209,(R Z6857 u104 104),Z2209,Z2209⟩,Z3417⟩,⟨⟨Z599,(R (R Z5070 u60 60) u124 124),Z599,Z599⟩,⟨(R u29 Z1468 29),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2504 49),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4180 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z994,Z5296,Z994,Z994⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6251,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 Z2764 120),(R Z7677 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z247,(R Z4522 u103 103),Z247,Z247⟩,⟨Z1149,Z5474,Z1149,Z1149⟩,⟨Z1936,Z6586,Z1936,Z1936⟩,Z3158⟩,⟨⟨Z495,Z4952,Z495,Z495⟩,⟨Z1363,(R (R (R Z5640 u60 60) u107 107) u124 124),Z1363,Z1363⟩,⟨(R u109 Z2314 109),Z7084,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3467⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5113,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5818 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2522,(R (R Z7449 u16 16) u80 80),Z2522,Z2522⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4292 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1017,(R (R Z5337 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1765,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1765,Z1765⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z7773 u104 104),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4579 u60 60) u124 124),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1198 u88 88),(R (R Z5506 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1987,Z6694,Z1987,Z1987⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z511,(R (R Z4988 u60 60) u124 124),Z511,Z511⟩,⟨Z1406,(R Z5693 u107 107),Z1406,Z1406⟩,⟨(R u109 Z2362 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3545⟩,⟨⟨(R Z774 u80 80),(R (R Z5166 u103 103) u107 107),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2556 113),Z7492,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4358 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1823 44),Z6414,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u72 Z331 72),(R Z4643 u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1292 93),(R Z5559 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6803,Z2136,Z2136⟩,Z3325⟩,⟨⟨(R Z561 u107 107),(R (R Z5026 u60 60) u124 124),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨Z1440,(R (R Z5726 u103 103) u107 107),Z1440,Z1440⟩,⟨(R u44 Z2441 44),(R (R Z7406 u16 16) u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3618⟩,⟨⟨Z923,(R Z5216 u107 107),Z923,Z923⟩,⟨(R u93 Z1582 93),(R Z6054 u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2613 113),Z7522,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z930,(R Z5227 u103 103),Z930,Z930⟩,⟨(R u93 Z1593 93),Z6078,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,(R Z7567 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z165,Z4378,Z165,Z165⟩,⟨(R u93 Z1083 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z6438,Z1828,Z1828⟩,Z2952⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z4663 u60 60) u124 124),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1310,(R Z5572 u107 107),Z1310,Z1310⟩,⟨(R Z2161 u46 46),Z6817,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3339⟩,⟨⟨Z567,(R Z5042 u107 107),Z567,Z567⟩,⟨Z1447,Z5733,Z1447,Z1447⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R Z7412 u16 16) u80 80),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4111 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,Z5263,Z982,Z982⟩,⟨(R Z1654 u88 88),Z6182,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2720 113),(R Z7639 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4459 u60 60) u124 124),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1131,(R (R Z5451 u60 60) u124 124),Z1131,Z1131⟩,⟨(R (R Z1866 u104 104) u108 108),Z6518,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z2998 u124 124)⟩,⟨⟨Z472,Z4910,Z472,Z472⟩,⟨Z1348,Z5618,Z1348,Z1348⟩,⟨(R u44 Z2247 44),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3451⟩,⟨⟨(R Z615 u108 108),Z5093,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1483 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4231 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z5305,Z999,Z999⟩,⟨Z1736,Z6278,Z1736,Z1736⟩,⟨(R u120 Z2775 120),(R Z7697 u104 104),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z266,Z4534,Z266,Z266⟩,⟨Z1155,(R (R Z5482 u103 103) u107 107),Z1155,Z1155⟩,⟨(R Z1948 u46 46),(R Z6614 u104 104),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3195⟩,⟨⟨Z500,(R (R Z4963 u60 60) u124 124),Z500,Z500⟩,⟨Z1383,(R Z5657 u107 107),Z1383,Z1383⟩,⟨(R u109 Z2321 109),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3496⟩,⟨⟨(R Z720 u80 80),(R Z5132 u107 107),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4316,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1025,(R (R Z5360 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1789,Z6350,Z1789,Z1789⟩,(R u120 Z2867 120)⟩,⟨⟨Z291,Z4594,Z291,Z291⟩,⟨Z1212,Z5527,Z1212,Z1212⟩,⟨Z2031,(R (R Z6780 u16 16) u80 80),Z2031,Z2031⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨Z531,Z4997,Z531,Z531⟩,⟨Z1413,(R (R Z5705 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2382,(R Z7334 u88 88),Z2382,Z2382⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5181 u107 107),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1536 93),Z5974,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2578 49),(R Z7501 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z5232 u60 60) u124 124),Z934,Z934⟩,⟨Z1611,(R (R Z6110 u16 16) u80 80),Z1611,Z1611⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7575 u88 88),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z173 72),Z4388,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1099,Z5426,Z1099,Z1099⟩,⟨(R u44 Z1832 44),(R Z6458 u88 88),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2978⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R Z4684 u60 60) u107 107) u124 124),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1317,(R (R Z5584 u60 60) u124 124),Z1317,Z1317⟩,⟨(R Z2185 u108 108),(R Z6823 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3357⟩,⟨⟨Z579,Z5058,Z579,Z579⟩,⟨Z1456,(R (R (R Z5740 u60 60) u107 107) u124 124),Z1456,Z1456⟩,⟨(R u49 Z2493 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4130,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,Z5280,Z986,Z986⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6202 u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2751,(R (R Z7644 u88 88) u104 104),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4502 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1141,Z5459,Z1141,Z1141⟩,⟨(R (R Z1870 u104 104) u108 108),Z6550,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z478,Z4924,Z478,Z478⟩,⟨Z1355,(R (R Z5626 u103 103) u107 107),Z1355,Z1355⟩,⟨(R u44 Z2255 44),(R (R Z7068 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3456⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5102,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),Z5797,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4256,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,Z5322,Z1003,Z1003⟩,⟨Z1755,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1755,Z1755⟩,⟨Z2780,Z7740,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4544 u60 60) u124 124),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1170,(R Z5488 u107 107),Z1170,Z1170⟩,⟨(R Z1972 u104 104),(R Z6622 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z3207 u125 125)⟩,⟨⟨Z504,(R Z4973 u107 107),Z504,Z504⟩,⟨Z1395,Z5675,Z1395,Z1395⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7198 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3528⟩,⟨⟨(R Z745 u16 16),Z5143,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5841 u107 107),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4334,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,(R Z5374 u103 103),Z1035,Z1035⟩,⟨(R Z1815 u107 107),Z6366,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨Z314,(R (R Z4611 u60 60) u124 124),Z314,Z314⟩,⟨Z1254,Z5535,Z1254,Z1254⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z6784 u16 16) u80 80),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R u120 Z3304 120)⟩,⟨⟨Z543,(R Z5004 u103 103),Z543,Z543⟩,⟨Z1418,(R Z5717 u103 103),Z1418,Z1418⟩,⟨(R u45 Z2393 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5194,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5998 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2589 49),(R Z7508 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R (R Z5244 u60 60) u124 124),Z960,Z960⟩,⟨Z1628,Z6130,Z1628,Z1628⟩,⟨(R u120 Z2666 120),Z7599,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4409 u60 60) u124 124),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1108,Z5434,Z1108,Z1108⟩,⟨(R u44 Z1836 44),(R Z6474 u88 88),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2990⟩,⟨⟨(R u65 Z434 65),(R (R Z4700 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R Z5602 u107 107),Z1327,Z1327⟩,⟨(R u44 Z2191 44),(R Z6848 u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3384⟩,⟨⟨(R Z586 u16 16),Z5064,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1463 u124 124),(R (R Z5750 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2500 49),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4154,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,(R Z5290 u103 103),Z991,Z991⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6238,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2760 u56 56),(R Z7656 u88 88),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4515,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),(R Z5465 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1920 u103 103),(R Z6571 u104 104),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z489,(R Z4946 u107 107),Z489,Z489⟩,⟨Z1359,(R (R Z5635 u60 60) u124 124),Z1359,Z1359⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z7077 u16 16) u80 80),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5109 u107 107),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4280,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1007,(R Z5332 u103 103),Z1007,Z1007⟩,⟨Z1761,(R (R Z6309 u16 16) u80 80),Z1761,Z1761⟩,⟨(R Z2810 u56 56),(R Z7745 u104 104),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z282,(R Z4558 u103 103),Z282,Z282⟩,⟨(R Z1195 u88 88),(R (R (R Z5496 u60 60) u107 107) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1976 u104 104),Z6666,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u127 Z3255 127)⟩,⟨⟨Z508,(R Z4983 u103 103),Z508,Z508⟩,⟨Z1402,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1402,Z1402⟩,⟨(R u109 Z2359 109),(R Z7237 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3539⟩,⟨⟨(R Z771 u80 80),(R Z5157 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z5854 u60 60) u107 107) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),(R (R Z7487 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4342,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u88 88),(R Z5392 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z1820 44),Z6386,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩,⟨⟨(R Z325 u8 8),(R (R Z4627 u103 103) u107 107),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1281 93),Z5552,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3319⟩,⟨⟨Z555,Z5010,Z555,Z555⟩,⟨Z1425,(R (R Z5722 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u109 Z2412 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3614⟩,⟨⟨Z907,Z5208,Z907,Z907⟩,⟨(R u29 Z1567 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),Z7512,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R Z5255 u60 60) u124 124),Z969,Z969⟩,⟨(R Z1632 u16 16),Z6150,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2682 49),(R Z7634 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z182,Z4422,Z182,Z182⟩,⟨Z1117,Z5441,Z1117,Z1117⟩,⟨Z1848,Z6494,Z1848,Z1848⟩,(R Z2994 u124 124)⟩,⟨⟨Z459,Z4906,Z459,Z459⟩,⟨Z1342,Z5608,Z1342,Z1342⟩,⟨Z2215,(R Z6860 u104 104),Z2215,Z2215⟩,Z3424⟩,⟨⟨Z605,Z5083,Z605,Z605⟩,⟨(R u29 Z1473 29),(R Z5766 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4192,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,(R Z5298 u107 107),Z995,Z995⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6254,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2771 120),(R Z7686 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z255,Z4526,Z255,Z255⟩,⟨Z1151,Z5476,Z1151,Z1151⟩,⟨Z1937,Z6590,Z1937,Z1937⟩,Z3169⟩,⟨⟨Z496,Z4953,Z496,Z496⟩,⟨Z1369,(R (R Z5644 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2315 109),Z7086,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3488⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5119 u103 103),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1500,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2523 49),(R (R Z7452 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4302 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,Z5343,Z1018,Z1018⟩,⟨Z1770,(R (R Z6326 u16 16) u80 80),Z1770,Z1770⟩,⟨(R u120 Z2820 120),(R Z7775 u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4580 u60 60) u124 124),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1199 u88 88),Z5516,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,Z6707,Z1996,Z1996⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z512,Z4989,Z512,Z512⟩,⟨Z1407,(R (R (R Z5695 u60 60) u107 107) u124 124),Z1407,Z1407⟩,⟨(R u109 Z2363 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3546⟩,⟨⟨Z776,(R (R (R Z5169 u60 60) u103 103) u124 124),Z776,Z776⟩,⟨(R u93 Z1532 93),Z5899,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2557 113),Z7495,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R (R Z4359 u60 60) u124 124),Z141,Z141⟩,⟨(R u93 Z1070 93),(R Z5403 u107 107),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R Z6418 u104 104),Z1824,Z1824⟩,(R u113 Z2933 113)⟩,⟨⟨(R u72 Z332 72),(R Z4652 u107 107),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1293 93),(R (R Z5560 u103 103) u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2150 44),Z6805,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3328⟩,⟨⟨(R Z562 u107 107),(R (R Z5030 u103 103) u107 107),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨Z1441,(R Z5727 u103 103),Z1441,Z1441⟩,⟨(R u44 Z2452 44),(R (R Z7408 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3619⟩,⟨⟨Z924,Z5217,Z924,Z924⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6058,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2614 113),Z7533,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z931,Z5228,Z931,Z931⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6082,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7568 u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z166 u8 8),Z4382,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1091,Z5419,Z1091,Z1091⟩,⟨(R u44 Z1829 44),Z6442,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2953⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R Z4676 u107 107),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1311,(R (R (R Z5574 u60 60) u107 107) u124 124),Z1311,Z1311⟩,⟨Z2182,(R Z6818 u88 88),Z2182,Z2182⟩,Z3351⟩,⟨⟨Z568,(R (R (R Z5044 u60 60) u107 107) u124 124),Z568,Z568⟩,⟨Z1450,(R (R Z5735 u60 60) u124 124),Z1450,Z1450⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R Z7413 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3637⟩⟩,⟨⟨⟨Z35,(R (R Z4112 u60 60) u124 124),Z35,Z35⟩,⟨Z983,(R (R Z5265 u60 60) u124 124),Z983,Z983⟩,⟨(R Z1655 u80 80),(R Z6186 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2731 u125 125),(R Z7640 u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z187,Z4462,Z187,Z187⟩,⟨Z1138,(R Z5456 u103 103),Z1138,Z1138⟩,⟨(R Z1867 u104 104),Z6534,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2999⟩,⟨⟨Z475,Z4912,Z475,Z475⟩,⟨Z1349,Z5620,Z1349,Z1349⟩,⟨(R u44 Z2249 44),(R (R Z6941 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3452⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5096 u107 107),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),(R Z5789 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4242 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,(R (R Z5310 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1737,Z6282,Z1737,Z1737⟩,⟨(R u120 Z2776 120),(R Z7733 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z267,Z4536,Z267,Z267⟩,⟨Z1158,(R Z5483 u103 103),Z1158,Z1158⟩,⟨(R Z1949 u46 46),(R Z6617 u104 104),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3203⟩,⟨⟨Z501,Z4967,Z501,Z501⟩,⟨Z1384,Z5658,Z1384,Z1384⟩,⟨(R u109 Z2322 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3498⟩,⟨⟨(R Z721 u80 80),(R (R Z5135 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5830 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),(R (R Z7460 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4318,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1029,Z5368,Z1029,Z1029⟩,⟨(R (R Z1812 u103 103) u107 107),(R Z6354 u88 88),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,(R u120 Z2868 120)⟩,⟨⟨Z293,Z4595,Z293,Z293⟩,⟨(R Z1223 u56 56),(R (R Z5529 u60 60) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2032,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2032,Z2032⟩,(R u127 Z3294 127)⟩,⟨⟨Z536,(R (R Z4999 u60 60) u124 124),Z536,Z536⟩,⟨Z1414,Z5708,Z1414,Z1414⟩,⟨(R u45 Z2383 45),(R Z7340 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5184 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1552,Z5978,Z1552,Z1552⟩,⟨(R u49 Z2579 49),(R Z7502 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4060,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z5233,Z936,Z936⟩,⟨Z1613,Z6114,Z1613,Z1613⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7577 u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4390 u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1101,(R (R Z5428 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u44 Z1833 44),(R (R Z6462 u88 88) u104 104),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2979⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R Z4687 u107 107),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1321,Z5593,Z1321,Z1321⟩,⟨(R Z2186 u108 108),(R Z6826 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3359⟩,⟨⟨(R u44 Z580 44),Z5059,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1460,(R Z5741 u107 107),Z1460,Z1460⟩,⟨(R u49 Z2496 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4134,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,(R (R Z5282 u60 60) u124 124),Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6210,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2754,(R Z7651 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4503 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),(R (R Z5461 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1873 45),Z6554,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u127 Z3038 127)⟩,⟨⟨Z483,Z4932,Z483,Z483⟩,⟨Z1356,(R Z5627 u103 103),Z1356,Z1356⟩,⟨(R u44 Z2260 44),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3458⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5103,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5799 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4258,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,(R (R Z5324 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1756,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1756,Z1756⟩,⟨Z2785,(R Z7742 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z276 72),Z4546,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1172,Z5489,Z1172,Z1172⟩,⟨(R Z1973 u104 104),(R Z6626 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z3208 u125 125)⟩,⟨⟨Z505,(R (R Z4976 u60 60) u124 124),Z505,Z505⟩,⟨Z1396,(R (R Z5677 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2356 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3531⟩,⟨⟨(R Z746 u16 16),(R (R Z5145 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5844 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4336,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1036 u88 88),(R Z5376 u107 107),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6378,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨Z317,Z4613,Z317,Z317⟩,⟨(R u29 Z1255 29),Z5537,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,(R u120 Z3305 120)⟩,⟨⟨Z544,(R Z5006 u107 107),Z544,Z544⟩,⟨Z1419,Z5718,Z1419,Z1419⟩,⟨(R u45 Z2395 45),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3595⟩,⟨⟨Z883,Z5198,Z883,Z883⟩,⟨(R u29 Z1556 29),Z6010,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),(R Z7509 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4074,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z962,Z5247,Z962,Z962⟩,⟨(R Z1629 u16 16),Z6134,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u120 Z2667 120),Z7622,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4410 u60 60) u124 124),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1111,(R Z5435 u103 103),Z1111,Z1111⟩,⟨Z1837,(R Z6478 u88 88),Z1837,Z1837⟩,Z2991⟩,⟨⟨(R u65 Z446 65),(R (R Z4722 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5603,Z1330,Z1330⟩,⟨(R u44 Z2197 44),Z6850,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3385⟩,⟨⟨Z593,(R Z5065 u103 103),Z593,Z593⟩,⟨(R Z1464 u124 124),(R (R Z5758 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2501 49),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4178 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z5293,Z992,Z992⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6242,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2762 120),(R Z7659 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4518,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),(R (R Z5470 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,Z6578,Z1924,Z1924⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z491,Z4947,Z491,Z491⟩,⟨Z1360,Z5636,Z1360,Z1360⟩,⟨(R (R u45 Z2312 45) u46 46),Z7082,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5110,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5809,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4282 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1008,(R Z5334 u107 107),Z1008,Z1008⟩,⟨Z1762,(R (R Z6310 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z7747 u104 104),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4560 u103 103),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1196 u88 88),(R (R Z5500 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1983,Z6674,Z1983,Z1983⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z509,Z4984,Z509,Z509⟩,⟨Z1403,(R Z5687 u107 107),Z1403,Z1403⟩,⟨(R u109 Z2360 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3540⟩,⟨⟨(R Z772 u80 80),(R Z5159 u107 107),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5855 u107 107),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2554 113),(R Z7489 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4352,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z5394 u60 60) u103 103) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1821,(R Z6402 u88 88),Z1821,Z1821⟩,(R u49 Z2895 49)⟩,⟨⟨(R u72 Z328 72),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1286 93),Z5554,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),(R Z6794 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3320⟩,⟨⟨Z559,(R (R Z5018 u60 60) u124 124),Z559,Z559⟩,⟨Z1427,Z5723,Z1427,Z1427⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3615⟩,⟨⟨Z920,Z5211,Z920,Z920⟩,⟨(R u93 Z1580 93),Z6046,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2605 113),Z7513,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4094,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z5259,Z970,Z970⟩,⟨Z1639,Z6154,Z1639,Z1639⟩,⟨(R u113 Z2708 113),(R (R Z7635 u88 88) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z183,Z4426,Z183,Z183⟩,⟨Z1119,Z5447,Z1119,Z1119⟩,⟨Z1854,Z6498,Z1854,Z1854⟩,(R Z2995 u124 124)⟩,⟨⟨Z465,Z4907,Z465,Z465⟩,⟨Z1344,(R Z5609 u103 103),Z1344,Z1344⟩,⟨(R u44 Z2243 44),Z6873,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3427⟩,⟨⟨(R Z612 u80 80),(R (R Z5085 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R (R (R Z5300 u60 60) u107 107) u124 124),Z996,Z996⟩,⟨Z1712,Z6258,Z1712,Z1712⟩,⟨(R u120 Z2772 120),(R Z7687 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z256,Z4527,Z256,Z256⟩,⟨Z1152,(R (R Z5478 u60 60) u124 124),Z1152,Z1152⟩,⟨Z1940,Z6594,Z1940,Z1940⟩,(R Z3181 u46 46)⟩,⟨⟨Z497,Z4954,Z497,Z497⟩,⟨Z1380,Z5645,Z1380,Z1380⟩,⟨(R u109 Z2317 109),(R Z7107 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3489⟩,⟨⟨(R Z696 u46 46),Z5122,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u29 Z1501 29),(R (R Z5823 u103 103) u107 107),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4303 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1019,Z5347,Z1019,Z1019⟩,⟨Z1782,(R (R Z6330 u16 16) u80 80),Z1782,Z1782⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨(R u72 Z288 72),Z4583,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1202,(R (R Z5518 u60 60) u124 124),Z1202,Z1202⟩,⟨Z1998,(R (R Z6749 u16 16) u80 80),Z1998,Z1998⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z518,Z4993,Z518,Z518⟩,⟨Z1408,(R Z5696 u107 107),Z1408,Z1408⟩,⟨(R u109 Z2364 109),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5173,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),Z5935,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),Z7497,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3800⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4360 u60 60) u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1076 93),(R (R (R Z5405 u60 60) u107 107) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,Z6426,Z1825,Z1825⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 Z334 72),Z4656,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1299 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2151 44),(R Z6806 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3333⟩,⟨⟨(R Z563 u107 107),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z563 u107 107),(R Z563 u107 107)⟩,⟨Z1442,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1442,Z1442⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z7409 u16 16) u80 80),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3620⟩,⟨⟨Z925,(R (R Z5219 u60 60) u124 124),Z925,Z925⟩,⟨(R u93 Z1590 93),Z6062,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2615 113),Z7534,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25318 ok25318)
