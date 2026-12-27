import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s21023 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 83571205832728) (lf 286739) (lf 286739)) (node (lf 57727112224777) (lf 8322121800) (lf 57727112224777) (lf 57727112224777)) (lf 1728715) (lf 3293515)) (node (node (lf 79790579942186610048679940) (lf 7084306415907579953182) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 93091568025198314593337364) (lf 9445705818034183798792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15369543845) (lf 13087244304)) (node (node (lf 117108257235091) (lf 864783492532666408) (lf 117108257235091) (lf 117108257235091)) (node (lf 8657575993) (lf 129754720993336) (lf 8657575993) (lf 8657575993)) (lf 16577896691) (lf 1597536)) (node (node (lf 10478164998020038606868) (lf 95665833738286) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1744981) (lf 9445705852119044259910) (lf 1744981) (lf 1744981)) (lf 3244301) (lf 1144013269854748688))) (node (node (node (lf 1089541) (lf 711654511353249820) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468516) (lf 139646433230924) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 6510338079) (lf 3342691)) (node (node (lf 111060205011083) (lf 7895990176750040891422) (lf 111060205011083) (lf 111060205011083)) (node (lf 101717107859607) (lf 140746884644876) (lf 101717107859607) (lf 101717107859607)) (lf 16577781959) (lf 819744752982736926)) (node (node (lf 7822230218758660702340) (lf 7822203208151649861676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97926681115943859833552900) (lf 129756868477016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2023543) (lf 83567984181264)) (node (node (lf 417827) (lf 105565196386356) (lf 417827) (lf 417827)) (lf 8117540287063797563540) (lf 3359007) (lf 14227767312))) (node (node (node (lf 10000375941) (lf 783712105391308828) (lf 10000375941) (lf 10000375941)) (node (lf 15839109260) (lf 17180917787) (lf 15839109260) (lf 15839109260)) (lf 876647) (lf 3211639)) (node (node (lf 94568470126724) (lf 86869740683294) (lf 94568470126724) (lf 94568470126724)) (node (lf 101717107974297) (lf 9445705821332718682126) (lf 101717107974297) (lf 101717107974297)) (lf 1941613) (lf 13087653934)) (node (node (lf 118208171532423) (lf 11543347244) (lf 118208171532423) (lf 118208171532423)) (node (lf 40136939708425) (lf 135256305746036) (lf 40136939708425) (lf 40136939708425)) (lf 2089087) (lf 810734797835190288)) (node (node (lf 125906229502117) (lf 9371810780636921724982) (lf 125906229502117) (lf 125906229502117)) (lf 135804250415255) (lf 3309863) (lf 86871619387416))) (node (node (node (lf 4764917767) (lf 85768350040092) (lf 4764917767) (lf 4764917767)) (node (lf 3154452497) (lf 140746616209416) (lf 3154452497) (lf 3154452497)) (lf 7047258181) (lf 3408255)) (node (node (lf 1140957193) (lf 7084324435803647606824) (lf 1140957193) (lf 1140957193)) (node (lf 4094074909) (lf 118758262374436) (lf 4094074909) (lf 4094074909)) (lf 1958123) (lf 589891)) (node (node (lf 101715094462601) (lf 100067235512366) (lf 101715094462601) (lf 101715094462601)) (node (lf 1663119) (lf 8560262118987189125158) (lf 1663119) (lf 1663119)) (lf 3219847) (lf 819749693805658128)) (node (node (lf 1384489) (lf 954868679756578880) (lf 1384489) (lf 1384489)) (lf 53332287234073) (lf 3408193) (lf 95667712540696)))) (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 786504) (lf 57728185999369) (lf 57728185999369)) (lf 6510321741) (lf 3277145)) (node (node (lf 92919001325703) (lf 756691607138664478) (lf 92919001325703) (lf 92919001325703)) (node (lf 101167217803412) (lf 7969633027961332547596) (lf 101167217803412) (lf 101167217803412)) (lf 7986864231) (lf 819738698689306648)) (node (node (lf 86321931657349) (lf 11274879016) (lf 86321931657349) (lf 86321931657349)) (node (lf 565315) (lf 140749837434936) (lf 565315) (lf 565315)) (lf 68727329415221) (lf 17046683683)) (node (node (lf 14765236372) (lf 963865984212058158) (lf 14765236372) (lf 14765236372)) (node (lf 102762974726248130400632852) (lf 9445840985396633059444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3457297) (lf 1144014369366392848))) (node (node (node (lf 4630585349) (lf 9371702679952213475356) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 117661971955796) (lf 3154485291) (lf 3154485291)) (lf 1827031) (lf 3260777)) (node (node (lf 24740957921293) (lf 810734799177547806) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 101164599672846) (lf 1515577) (lf 1515577)) (lf 1908841) (lf 13087522846)) (node (node (lf 47830836371475) (lf 9371756731943835041836) (lf 47830836371475) (lf 47830836371475)) (node (lf 1026937276495052932) (lf 140751984918616) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13798700558169410289718) (lf 1143997876691730448)) (node (node (lf 55528894275589) (lf 98964368588852) (lf 55528894275589) (lf 55528894275589)) (lf 9003002018649834291348) (lf 3490079) (lf 786448))) (node (node (node (lf 13221666949) (lf 810733703155580956) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 7969633025762309292040) (lf 7449468971) (lf 7449468971)) (lf 1990885) (lf 3449251)) (node (node (lf 25840603766799) (lf 86869740716062) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973658265) (lf 127553281785876) (lf 101716973658265) (lf 101716973658265)) (lf 68726792233005) (lf 12080930868)) (node (node (lf 13745439023113) (lf 9371900847131911159852) (lf 13745439023113) (lf 13745439023113)) (node (lf 57730333745221) (lf 8560036937906308562980) (lf 57730333745221) (lf 57730333745221)) (lf 17249067255) (lf 86866519113744)) (node (node (lf 88858040197222780681601030) (lf 100063880249398) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8191327264458147414166) (lf 3178801) (lf 92369177608216))) (node (node (node (lf 11208302727) (lf 954848891231698972) (lf 11208302727) (lf 11208302727)) (node (lf 4362444817) (lf 9002758780282980319240) (lf 4362444817) (lf 4362444817)) (lf 7315693605) (lf 89620801110032)) (node (node (lf 115458788458643) (lf 7084333443002902364200) (lf 115458788458643) (lf 115458788458643)) (node (lf 8389107741) (lf 101166210285606) (lf 8389107741) (lf 8389107741)) (lf 1958063) (lf 1335372)) (node (node (lf 119307280490633) (lf 864786791067549742) (lf 119307280490633) (lf 119307280490633)) (node (lf 1826959) (lf 7969876246530466807864) (lf 1826959) (lf 1826959)) (lf 3350935) (lf 94566321848336)) (node (node (lf 57727112241189) (lf 1144019866924712000) (lf 57727112241189) (lf 57727112241189)) (lf 119311374647448) (lf 3195205) (lf 98966247473176)))) (node (node (node (node (lf 1204359) (lf 139648178307096) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 14227767372) (lf 101716168335497) (lf 101716168335497)) (lf 6241820701) (lf 3408225)) (node (node (lf 92368171745412) (lf 774706002158518302) (lf 92368171745412) (lf 92368171745412)) (node (lf 1098979476296204436) (lf 101164465455116) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 6912794663) (lf 13087473688)) (node (node (lf 117108257235077) (lf 92365419806760) (lf 117108257235077) (lf 117108257235077)) (node (lf 1614019) (lf 134153572876356) (lf 1614019) (lf 1614019)) (lf 134706483601589) (lf 139648916504700)) (node (node (lf 1288046537603203086) (lf 11677728814) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 134705007239381) (lf 3326231) (lf 1144019866924613648))) (node (node (node (lf 2483200005) (lf 774704906136551452) (lf 2483200005) (lf 2483200005)) (node (lf 7315234853) (lf 14362083414) (lf 7315234853) (lf 7315234853)) (lf 1826975) (lf 3309933)) (node (node (lf 42334217805837) (lf 9371756724247253647390) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953558569) (lf 127552879132686) (lf 35737953558569) (lf 35737953558569)) (lf 1621353597059530792) (lf 783720904101576748)) (node (node (lf 84023517546404981246148614) (lf 819749696624312364) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 98531217821732469624815622) (lf 135255500439656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1144050111280365750) (lf 819740897712504848)) (node (node (lf 88255274414891845003001860) (lf 117659824472116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 48934106488855) (lf 3227941) (lf 6420169582758764707864))) (node (node (node (lf 1006706695) (lf 819740902410338332) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810447) (lf 91268592222216) (lf 61026049810447) (lf 61026049810447)) (lf 1892547) (lf 3391869)) (node (node (lf 11745222795) (lf 117658348077086) (lf 11745222795) (lf 11745222795)) (node (lf 864792845495894168) (lf 107762206408726) (lf 864792845495894168) (lf 864792845495894168)) (lf 15906676909) (lf 13087719478)) (node (node (lf 31337759285257) (lf 11543740460) (lf 31337759285257) (lf 31337759285257)) (node (lf 12101460469257547055112) (lf 8560118002699601379364) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 70927023841345) (lf 1144001175226662928)) (node (node (lf 96218610196615) (lf 12214599734) (lf 96218610196615) (lf 96218610196615)) (lf 9076798001593970114710) (lf 3408183) (lf 774702705234247704))) (node (node (node (lf 13355835527) (lf 9371909845535072895004) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 7305793433487435923464) (lf 3691421747) (lf 3691421747)) (lf 16443580645) (lf 100059182293008)) (node (node (lf 46731190542357) (lf 95668786282536) (lf 46731190542357) (lf 46731190542357)) (node (lf 2089153) (lf 130853024677926) (lf 2089153) (lf 2089153)) (lf 1958121) (lf 139648916504652)) (node (node (lf 972861642219094152) (lf 105564793733166) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16040648847) (lf 9445777902016500924472) (lf 16040648847) (lf 16040648847)) (lf 3514795) (lf 954858784151683088)) (node (node (lf 31338833174537) (lf 963875881695756352) (lf 31338833174537) (lf 31338833174537)) (lf 761939) (lf 3342661) (lf 100065759117336)))) (node (node (node (node (lf 1335435) (lf 6715326497336932417564) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 14362001484) (lf 128105521160357) (lf 128105521160357)) (lf 14832803997) (lf 3539297)) (node (node (lf 1138699) (lf 9371720695450234617886) (lf 1138699) (lf 1138699)) (node (lf 65424633258007) (lf 127552744914956) (lf 65424633258007) (lf 65424633258007)) (lf 15638257831) (lf 10469269532)) (node (node (lf 117110136348821) (lf 11275305000) (lf 117110136348821) (lf 117110136348821)) (node (lf 46734412161093) (lf 127556637229126) (lf 46734412161093) (lf 46734412161093)) (lf 134706416484532) (lf 774702701744422928)) (node (node (lf 122056462221454) (lf 100067638165556) (lf 122056462221454) (lf 122056462221454)) (lf 134704738771093) (lf 3440925) (lf 116553870311440))) (node (node (node (lf 9463472261) (lf 7084333436405832597532) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1144031961553010774) (lf 130303739076749) (lf 130303739076749)) (lf 1585337444088922204) (lf 3309935)) (node (node (lf 95118293049477) (lf 105563719991326) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737953443865) (lf 135249460641806) (lf 35737953443865) (lf 35737953443865)) (lf 128108541542568) (lf 13087637548)) (node (node (lf 118208171548823) (lf 9371810775139363586092) (lf 118208171548823) (lf 118208171548823)) (node (lf 127008023044231) (lf 140753327095916) (lf 127008023044231) (lf 127008023044231)) (lf 1040507) (lf 1144000075715018768)) (node (node (lf 125905692598437) (lf 864791189114060854) (lf 125905692598437) (lf 125905692598437)) (lf 119311441748167) (lf 3162407) (lf 6420178589958019465240))) (node (node (node (lf 1543626759) (lf 9371810766343270563868) (lf 1543626759) (lf 1543626759)) (node (lf 3154485289) (lf 118756383326216) (lf 3154485289) (lf 3154485289)) (lf 1990819) (lf 3506557)) (node (node (lf 783713206178758790) (lf 10604216350) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362575917) (lf 135249997512726) (lf 4362575917) (lf 4362575917)) (lf 1648386740300103782) (lf 12885450816)) (node (node (lf 10330573028832560971784) (lf 810743598760230958) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 59928551661581) (lf 9003056033251550101540) (lf 59928551661581) (lf 59928551661581)) (lf 17249059008) (lf 92363808899088)) (node (node (lf 8486322024707362447522) (lf 105558217130048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 53332287348761) (lf 3359035) (lf 7084333434206809341976))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 7969885227341442498568) (lf 31339638464533) (lf 31339638464533)) (lf 15906676933) (lf 1335312)) (node (node (lf 83417800140907063963435012) (lf 819747497601056808) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433759) (lf 107764488110136) (lf 1433759) (lf 1433759)) (lf 2105581) (lf 14228676692)) (node (node (lf 237595) (lf 95665833705518) (lf 237595) (lf 237595)) (node (lf 16309199059) (lf 9445624786226239815748) (lf 16309199059) (lf 16309199059)) (lf 3227913) (lf 95665833492496)) (node (node (lf 2751766537) (lf 12885917760) (lf 2751766537) (lf 2751766537)) (lf 1827037) (lf 3260743) (lf 105563317338136))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1143997876692156440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 14227767368) (lf 3825541129) (lf 3825541129)) (lf 122060556353738) (lf 3457357)) (node (node (lf 79791760533807327459983364) (lf 7895963155152276619294) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716973625493) (lf 9003056017858387312648) (lf 101716973625493) (lf 101716973625493)) (lf 7449944167) (lf 139648916504592)) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (node (lf 1441222253865304120) (lf 130854232637496) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 16443662547) (lf 1335420)) (node (node (lf 10478164998020038606860) (lf 116559910174766) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 64327403610181) (lf 8781713147352444665944) (lf 64327403610181) (lf 64327403610181)) (lf 3293453) (lf 864791188308672528))) (node (node (node (lf 872488965) (lf 9371657643955939688476) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 1015884) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8523604055) (lf 3178857)) (node (node (lf 1155085) (lf 95668115193886) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 81373390077966) (lf 135802102669479) (lf 135802102669479)) (lf 16577781927) (lf 89620801486878)) (node (node (lf 1237015) (lf 783720899605282860) (lf 1237015) (lf 1237015)) (node (lf 125358554259650) (lf 130856380121176) (lf 125358554259650) (lf 125358554259650)) (lf 69826975260759) (lf 954846689523597328)) (node (node (lf 1351843) (lf 864790092823658548) (lf 1351843) (lf 1351843)) (lf 9003002018649834406036) (lf 3408159) (lf 116556554731536))) (node (node (node (lf 11074117765) (lf 9371729701549977747484) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 76974940848136) (lf 1433647) (lf 1433647)) (lf 942183) (lf 3252619)) (node (node (lf 1171471) (lf 1144001175227007006) (lf 1171471) (lf 1171471)) (node (lf 101717107875993) (lf 90169885884436) (lf 101717107875993) (lf 101717107875993)) (lf 68726792478797) (lf 107214061666350)) (node (node (lf 6715326495144419672198) (lf 1144008871808434220) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 57730333745223) (lf 140753863966836) (lf 57730333745223) (lf 57730333745223)) (lf 14093889002893577470046) (lf 819741997224149008)) (node (node (lf 8412490009117514285188) (lf 12214403126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 118211661586583) (lf 3326247) (lf 9371657641756916432920))) (node (node (node (lf 4765048839) (lf 10469605404) (lf 4765048839) (lf 4765048839)) (node (lf 4362461201) (lf 9002749773083725561864) (lf 4362461201) (lf 4362461201)) (lf 7047258149) (lf 3506559)) (node (node (lf 1224988445433233416) (lf 94569274638376) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8389107765) (lf 127554355527716) (lf 8389107765) (lf 8389107765)) (lf 1958119) (lf 1597512)) (node (node (lf 119307280507017) (lf 819750798014988334) (lf 119307280507017) (lf 119307280507017)) (node (lf 1827015) (lf 9445705834526858215462) (lf 1827015) (lf 1827015)) (lf 3260675) (lf 954857684640038928)) (node (node (lf 2751782949) (lf 105559559340096) (lf 2751782949) (lf 2751782949)) (lf 12691760790363645214744) (lf 3506497) (lf 783709906368053272)))) (node (node (node (node (lf 1335429) (lf 9371909843336049639448) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 1015880) (lf 101716168335525) (lf 101716168335525)) (lf 8389402717) (lf 3391835)) (node (node (lf 92919001325701) (lf 9371702681051725103134) (lf 92919001325701) (lf 92919001325701)) (node (lf 134152768102564) (lf 81373255860236) (lf 134152768102564) (lf 134152768102564)) (lf 7449927751) (lf 107212585041944)) (node (node (lf 99516339658901) (lf 92367298822184) (lf 99516339658901) (lf 99516339658901)) (node (lf 581699) (lf 108864805060676) (lf 581699) (lf 581699)) (lf 68727329300533) (lf 17046986878)) (node (node (lf 14765236364) (lf 117659421818926) (lf 14765236364) (lf 14765236364)) (lf 134704738771155) (lf 3178773) (lf 105557948629008))) (node (node (node (lf 1409392645) (lf 6420241642551826022428) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 14227865684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 17114587351) (lf 3309929)) (node (node (lf 42333143965709) (lf 810734799445983262) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558581) (lf 107761669537806) (lf 35737953558581) (lf 35737953558581)) (lf 1621353597059760168) (lf 89620801880094)) (node (node (lf 47830836371463) (lf 7084369473998944649260) (lf 47830836371463) (lf 47830836371463)) (node (lf 1026937276495052932) (lf 129757942218856) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140204310421719) (lf 711654505045000208)) (node (node (lf 88253503491431971867082756) (lf 1144013269854912564) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1761367) (lf 3522847) (lf 1015824))) (node (node (node (lf 13221798021) (lf 9371756723147742019612) (lf 13221798021) (lf 13221798021)) (node (lf 3154436111) (lf 81372987424776) (lf 3154436111) (lf 3154436111)) (lf 1876163) (lf 3187075)) (node (node (lf 25840603750411) (lf 1144001175227039774) (lf 25840603750411) (lf 25840603750411)) (node (lf 106115288604825) (lf 135249863294996) (lf 106115288604825) (lf 106115288604825)) (lf 13429788191944845590572) (lf 13087703092)) (node (node (lf 31337759301653) (lf 117659287601196) (lf 31337759301653) (lf 31337759301653)) (node (lf 48933166948361) (lf 9002758795676143108132) (lf 48933166948361) (lf 48933166948361)) (lf 1153061708850118878) (lf 954849988058529808)) (node (node (lf 88859811120685952419553314) (lf 963870382258569270) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 9076798002144061571222) (lf 3211569) (lf 6420241640352802766872))) (node (node (node (lf 13355786375) (lf 9371900838335818137628) (lf 13355786375) (lf 13355786375)) (node (lf 4362412049) (lf 9445480638052814864392) (lf 4362412049) (lf 4362412049)) (lf 7852564549) (lf 94560953065488)) (node (node (lf 1220629) (lf 783718698971414568) (lf 1220629) (lf 1220629)) (node (lf 1581239) (lf 107763280150566) (lf 1581239) (lf 1581239)) (lf 16040960233) (lf 622659)) (node (node (lf 119309428007061) (lf 7822284274044454305838) (lf 119309428007061) (lf 119309428007061)) (node (lf 1958031) (lf 8560262128882793775160) (lf 1958031) (lf 1958031)) (lf 3391749) (lf 1144008871808172048)) (node (node (lf 3825541159) (lf 116561118134336) (lf 3825541159) (lf 3825541159)) (lf 14564376728) (lf 3227973) (lf 9371756720948718764056)))) (node (node (node (node (lf 1335431) (lf 6198817663272125448220) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 116556554731596) (lf 128105521160359) (lf 128105521160359)) (lf 8389369933) (lf 3473761)) (node (node (lf 756688309476966532) (lf 774706002426953758) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1499191) (lf 107761535320076) (lf 1499191) (lf 1499191)) (lf 16040927463) (lf 1144003925751349272)) (node (node (lf 117110136316053) (lf 9371909852132142661672) (lf 117110136316053) (lf 117110136316053)) (node (lf 1630403) (lf 135253084520516) (lf 1630403) (lf 1630403)) (lf 134705544077493) (lf 139651063988348)) (node (node (lf 10551960965571011592206) (lf 11677958190) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 121510599237781) (lf 3490073) (lf 116553870278672))) (node (node (node (lf 4630683653) (lf 9371720694350722990108) (lf 4630683653) (lf 4630683653)) (node (lf 7315234829) (lf 1144031961552781398) (lf 7315234829) (lf 7315234829)) (lf 12987084341976450695256) (lf 3211631)) (node (node (lf 80999653353768227677749252) (lf 819742000042917918) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737953558553) (lf 129751902421006) (lf 35737953558553) (lf 35737953558553)) (lf 1621353596925313064) (lf 878300894926897196)) (node (node (lf 87421443301523) (lf 100067101294636) (lf 87421443301523) (lf 87421443301523)) (node (lf 12027736550504384708614) (lf 140753058660456) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1144050111280234678) (lf 954848888546885648)) (node (node (lf 88255274414894044026257412) (lf 12080382004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 65426915254295) (lf 3260709) (lf 85772107743256))) (node (node (node (lf 1543577607) (lf 864776895194464284) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 101164197019656) (lf 61026049777679) (lf 61026049777679)) (lf 1892515) (lf 3416479)) (node (node (lf 10671480967) (lf 9371909846634584522782) (lf 10671480967) (lf 10671480967)) (node (lf 864792845361676440) (lf 108861718052886) (lf 864792845361676440) (lf 864792845361676440)) (lf 1957999) (lf 105558217064483)) (node (node (lf 48929945329673) (lf 139649520484396) (lf 48929945329673) (lf 48929945329673)) (node (lf 12175328511995280900106) (lf 9445561718239270469668) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 70927023611969) (lf 774711497837576208)) (node (node (lf 127005338443943) (lf 12214829110) (lf 127005338443943) (lf 127005338443943)) (lf 1777753) (lf 3424567) (lf 94568200896536))) (node (node (node (lf 11208417415) (lf 10469769244) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 7969876220142187741192) (lf 1482805) (lf 1482805)) (lf 15638241477) (lf 105564055535632)) (node (node (lf 46732801155093) (lf 783718702461075496) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499311) (lf 134151559610406) (lf 1499311) (lf 1499311)) (lf 2105583) (lf 139646433067075)) (node (node (lf 972878684850667668) (lf 864786794288775214) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1071978770662473870) (lf 9445831945212029468728) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3547567) (lf 963865983540641808)) (node (node (lf 57728185999399) (lf 9371909865326282195008) (lf 57728185999399) (lf 57728185999399)) (lf 778323) (lf 3162439) (lf 819738703387082776)))) (node (node (node (node (lf 1597579) (lf 7822131141761518780444) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 117656066375756) (lf 128104447385737) (lf 128104447385737)) (lf 14832795804) (lf 3195235)) (node (node (lf 1006739467) (lf 6715398556030482104350) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 129751768203276) (lf 65424633159703) (lf 65424633159703)) (lf 16577847527) (lf 10940022812)) (node (node (lf 117110136283269) (lf 139649252048936) (lf 117110136283269) (lf 117110136283269)) (node (lf 55530505150469) (lf 135253218738246) (lf 55530505150469) (lf 55530505150469)) (lf 1103514964915290292) (lf 810731499300257808)) (node (node (lf 303139) (lf 9371765743541136310324) (lf 303139) (lf 303139)) (lf 121510330671253) (lf 3473693) (lf 622608))) (node (node (node (lf 10000343173) (lf 7822203199355556839452) (lf 10000343173) (lf 10000343173)) (node (lf 11611177100) (lf 1015904) (lf 11611177100) (lf 11611177100)) (lf 1585337444088922200) (lf 3342703)) (node (node (lf 85771370446980) (lf 9371810767442782191646) (lf 85771370446980) (lf 85771370446980)) (node (lf 11511025036863824265240) (lf 140747018862606) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7449976939) (lf 864786796906020910)) (node (node (lf 118207768879239) (lf 94563100852268) (lf 118207768879239) (lf 118207768879239)) (node (lf 1035945575395639430) (lf 134156391448686) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 70926889558125) (lf 756691601501437968)) (node (node (lf 99517145063557) (lf 864791190456238134) (lf 99517145063557) (lf 99517145063557)) (lf 122610110881991) (lf 3211559) (lf 6641539518842936737816))) (node (node (node (lf 2617368583) (lf 10469572636) (lf 2617368583) (lf 2617368583)) (node (lf 4362461229) (lf 127552476479496) (lf 4362461229) (lf 4362461229)) (lf 8929278100447367282850) (lf 3539325)) (node (node (lf 9346855575561) (lf 139648580960286) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362575901) (lf 140747555733526) (lf 4362575901) (lf 4362575901)) (lf 1648378493627318318) (lf 13087801408)) (node (node (lf 84122774184073) (lf 9371756733043346669614) (lf 84122774184073) (lf 84122774184073)) (node (lf 12249052438445024641036) (lf 7969822193439333613606) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3162371) (lf 954855485616750608)) (node (node (lf 8486285992611741450374) (lf 12885491776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 48934106505241) (lf 3391803) (lf 783709903146827800))) (node (node (node (lf 40133315338247) (lf 1144000075715805212) (lf 40133315338247) (lf 40133315338247)) (node (lf 64325255864357) (lf 8560181037701221892104) (lf 64325255864357) (lf 64325255864357)) (lf 15906676901) (lf 548880)) (node (node (lf 83418980840614172431630340) (lf 100066832859176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2089135) (lf 108863999754296) (lf 2089135) (lf 2089135)) (lf 2105577) (lf 14362894422)) (node (node (lf 253979) (lf 1144009971320029230) (lf 253979) (lf 253979)) (node (lf 14295916691) (lf 8560262135479863541828) (lf 14295916691) (lf 14295916691)) (lf 3293449) (lf 1144009971319816208)) (node (node (lf 7046766629) (lf 139650862661696) (lf 7046766629) (lf 7046766629)) (lf 1810643) (lf 3293511) (lf 864774699660869656))))) (node (node (node (node (node (lf 1106053) (lf 116558433779736) (lf 1106053) (lf 1106053)) (node (lf 7046897705) (lf 1144030862041055304) (lf 7046897705) (lf 7046897705)) (lf 1810525) (lf 3424597)) (node (node (lf 79791760605864921497911300) (lf 756691605259616286) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702591025317) (lf 9445777875628221857800) (lf 134702591025317) (lf 134702591025317)) (lf 7047274567) (lf 139646432993296)) (node (node (lf 117108525670547) (lf 864783495753891880) (lf 117108525670547) (lf 117108525670547)) (node (lf 17248559289) (lf 134152767569976) (lf 17248559289) (lf 17248559289)) (lf 135256306770130) (lf 1015875)) (node (node (lf 10537304204) (lf 954858786836348974) (lf 10537304204) (lf 10537304204)) (node (lf 48933972254741) (lf 9445795934007196483672) (lf 48933972254741) (lf 48933972254741)) (lf 3211535) (lf 12214255632))) (node (node (node (lf 1409359877) (lf 756690505747988508) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468488) (lf 17046683724) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6376054815) (lf 3211625)) (node (node (lf 15944059559947) (lf 783713204902936606) (lf 15944059559947) (lf 15944059559947)) (node (lf 135801968320663) (lf 90169483231246) (lf 135801968320663) (lf 135801968320663)) (lf 15503777959) (lf 10940039198)) (node (node (lf 30238650343447) (lf 95669054717996) (lf 30238650343447) (lf 30238650343447)) (node (lf 116561454579844) (lf 134154915053656) (lf 116561454579844) (lf 116561454579844)) (lf 69826975162455) (lf 10200743952)) (node (node (lf 1368227) (lf 9371810779537410097204) (lf 1368227) (lf 1368227)) (lf 9002984002601856041108) (lf 3440927) (lf 1144030862041055248))) (node (node (node (lf 13221601413) (lf 810733701276532764) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 7969624018563054534664) (lf 3154468903) (lf 3154468903)) (lf 106994141370981130044981282) (lf 3309943)) (node (node (lf 17043571204107) (lf 954849988058906654) (lf 17043571204107) (lf 17043571204107)) (node (lf 106115288703145) (lf 101165002326036) (lf 106115288703145) (lf 106115288703145)) (lf 68726792478765) (lf 107214464090164)) (node (node (lf 7896026202252887867526) (lf 116559775957036) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 48933166964745) (lf 140753998184566) (lf 48933166964745) (lf 48933166964745)) (lf 14093889002893577404510) (lf 864777994168942608)) (node (node (lf 8412526037914533249156) (lf 100062001201206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 135804116164759) (lf 3195179) (lf 6420223625954293252120))) (node (node (node (lf 9597689991) (lf 85770229088284) (lf 9597689991) (lf 9597689991)) (node (lf 4362444841) (lf 9445471630853560107016) (lf 4362444841) (lf 4362444841)) (lf 7852630117) (lf 3539327)) (node (node (lf 1543675923) (lf 774711503206318120) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 135250937036836) (lf 4094009373) (lf 4094009373)) (lf 16040911023) (lf 10939531340)) (node (node (lf 119309428007063) (lf 9371765740242601426990) (lf 119309428007063) (lf 119309428007063)) (node (lf 1958087) (lf 9003056034351061729318) (lf 1958087) (lf 1958087)) (lf 3293443) (lf 94564442800144)) (node (node (lf 31338833174565) (lf 12885524544) (lf 31338833174565) (lf 31338833174565)) (lf 119311441764505) (lf 3522881) (lf 9371729699350954491928)))) (node (node (node (node (lf 1597573) (lf 10201333784) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 17046683720) (lf 92919941079177) (lf 92919941079177)) (lf 6510321693) (lf 3318163)) (node (node (lf 756688309476966532) (lf 6420241643651337650206) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 134152768102548) (lf 90169349013516) (lf 134152768102548) (lf 134152768102548)) (lf 7449927719) (lf 10200834072)) (node (node (lf 117108525703317) (lf 1144006672785145896) (lf 117108525703317) (lf 117108525703317)) (node (lf 614467) (lf 118760409858116) (lf 614467) (lf 614467)) (lf 68727329169461) (lf 17046683715)) (node (node (lf 120956816359564) (lf 963865986091106350) (lf 120956816359564) (lf 120956816359564)) (lf 119311307530389) (lf 3277077) (lf 105559559241744))) (node (node (node (lf 2483134469) (lf 7084324429206577840156) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 14228095060) (lf 1417261) (lf 1417261)) (lf 14967038111) (lf 3342697)) (node (node (lf 42334217707533) (lf 98966650126366) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772813353) (lf 108861181181966) (lf 31339772813353) (lf 31339772813353)) (lf 13282128667113555558440) (lf 1144021518340046878)) (node (node (lf 47832447049751) (lf 819749695013699628) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630279) (lf 130857453863016) (lf 1630279) (lf 1630279)) (lf 140204310323415) (lf 774704900767711248)) (node (node (lf 88255274414894044227608610) (lf 12080218164) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 65426915254355) (lf 3178789) (lf 17046683664))) (node (node (node (lf 7231862348606289805445) (lf 819740900531290140) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 82472499068936) (lf 7449468967) (lf 7449468967)) (lf 1876131) (lf 3219847)) (node (node (lf 9961448974183116652550) (lf 116558836432926) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 864792845495992488) (lf 140747421515796) (lf 864792845495992488) (lf 864792845495992488)) (lf 13429720636300764741676) (lf 98966986260532)) (node (node (lf 31337759301641) (lf 11543511084) (lf 31337759301641) (lf 31337759301641)) (node (lf 57729259970569) (lf 9445480653445977653284) (lf 57729259970569) (lf 57729259970569)) (lf 2105473) (lf 10603446288)) (node (node (lf 88859811084653856798556166) (lf 117659958689846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9076770979996205891734) (lf 3244337) (lf 6641602569237720039448))) (node (node (node (lf 10134610055) (lf 963856088607408156) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474180087848) (lf 7969822176946659196936) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 7852564517) (lf 94568939094032)) (node (node (lf 29139004465171) (lf 783718699239850024) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581231) (lf 118758396592166) (lf 1581231) (lf 1581231)) (lf 17248936173) (lf 1597516)) (node (node (lf 119309428007049) (lf 7896071250339426730030) (lf 119309428007049) (lf 119309428007049)) (node (lf 13624729743) (lf 8707836081472738623544) (lf 13624729743) (lf 13624729743)) (lf 3416479) (lf 819750793317302288)) (node (node (lf 2751782921) (lf 954868682440998976) (lf 2751782921) (lf 2751782921)) (lf 14564360344) (lf 3260741) (lf 819738700165857304)))) (node (node (node (node (lf 1597575) (lf 6346391615862070296604) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 1144030862041055308) (lf 128104447402121) (lf 128104447402121)) (lf 6241755165) (lf 3490145)) (node (node (lf 92369178402950) (lf 94568603549726) (lf 92369178402950) (lf 92369178402950)) (node (lf 31339772698647) (lf 108861046964236) (lf 31339772698647) (lf 31339772698647)) (lf 16577798375) (lf 878297595318222876)) (node (node (lf 99516339626117) (lf 11275075624) (lf 99516339626117) (lf 99516339626117)) (node (lf 1663171) (lf 140750642741316) (lf 1663171) (lf 1663171)) (lf 134706416615636) (lf 702645106632753168)) (node (node (lf 1288081172555055126) (lf 139649654702126) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 134704738771141) (lf 3375389) (lf 589840))) (node (node (node (lf 4630814725) (lf 6641611578635998052380) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 14362312790) (lf 59926403915789) (lf 59926403915789)) (lf 1585320401457348696) (lf 3244399)) (node (node (lf 81000834017446539126980612) (lf 100066161770526) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737953542185) (lf 130851414065166) (lf 35737953542185) (lf 35737953542185)) (lf 15638257833) (lf 11543085091)) (node (node (lf 118207768879251) (lf 864785692898099244) (lf 118207768879251) (lf 118207768879251)) (node (lf 15503909063) (lf 134156257230956) (lf 15503909063) (lf 15503909063)) (lf 1144050110474928310) (lf 10469212176)) (node (node (lf 99517413531813) (lf 12080611380) (lf 99517413531813) (lf 99517413531813)) (lf 65426780905495) (lf 3309861) (lf 9371648634557661675544))) (node (node (node (lf 2617319431) (lf 105563585773596) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 107761266884616) (lf 131403384938639) (lf 131403384938639)) (lf 1925315) (lf 3441021)) (node (node (lf 11745222791) (lf 10603986974) (lf 11745222791) (lf 11745222791)) (node (lf 11585104750432842235930) (lf 127553416003606) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 69826438324271) (lf 105564055797824)) (node (node (lf 48932092846101) (lf 810743595539005486) (lf 48932092846101) (lf 48932092846101)) (node (lf 1925323) (lf 8707836070477622345764) (lf 1925323) (lf 1925323)) (lf 70926889394241) (lf 783718697226534928)) (node (node (lf 127004935774343) (lf 139650191573046) (lf 127004935774343) (lf 127004935774343)) (lf 53332287348821) (lf 3178809) (lf 774702707113295896))) (node (node (node (lf 13355901063) (lf 1144000075715575836) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579221) (lf 8560172030501967134728) (lf 31339638579221) (lf 31339638579221)) (lf 15638241445) (lf 13087014928)) (node (node (lf 29139004465157) (lf 9371729708147047514152) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499295) (lf 135251071254566) (lf 1499295) (lf 1499295)) (lf 17248919785) (lf 14227767331)) (node (node (lf 972878684850667656) (lf 9371810776238875213870) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 5839167571) (lf 7969885260326791331908) (lf 5839167571) (lf 5839167571)) (lf 3178761) (lf 95663954444304)) (node (node (lf 57727112241161) (lf 12885688384) (lf 57727112241161) (lf 57727112241161)) (lf 778315) (lf 3211591) (lf 864774696439644184)))) (node (node (node (node (lf 1597587) (lf 711654509474201628) (lf 1597587) (lf 1597587)) (node (lf 128105521160329) (lf 1144031961552699468) (lf 128105521160329) (lf 128105521160329)) (lf 6510338135) (lf 3228003)) (node (node (lf 9597722763) (lf 7084333437505344225310) (lf 9597722763) (lf 9597722763)) (node (lf 11437233557518980268054) (lf 130851279847436) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040911047) (lf 10469531676)) (node (node (lf 6641530511650192507012) (lf 7084333445201925619756) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97926681079912863791333380) (lf 140750776959046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1103514964915290292) (lf 819738698689216528)) (node (node (lf 319523) (lf 864790089602433076) (lf 319523) (lf 319523)) (lf 134704470204565) (lf 3490077) (lf 8322121744))) (node (node (node (lf 11074084997) (lf 7895990175650529263644) (lf 11074084997) (lf 11074084997)) (node (lf 15839109284) (lf 17046683744) (lf 15839109284) (lf 15839109284)) (lf 1585337444088905816) (lf 3482023)) (node (node (lf 94567463469188) (lf 954849988058873886) (lf 94567463469188) (lf 94567463469188)) (node (lf 106115288719541) (lf 9445480641351349747726) (lf 106115288719541) (lf 106115288719541)) (lf 7449960523) (lf 954858784151683107)) (node (node (lf 118209782161559) (lf 11543314476) (lf 118209782161559) (lf 118209782161559)) (node (lf 48933166964805) (lf 135255903092846) (lf 48933166964805) (lf 48933166964805)) (lf 114852675792889672658288700) (lf 774706000279355408)) (node (node (lf 125906229469349) (lf 105565330604086) (lf 125906229469349) (lf 125906229469349)) (lf 135804250415303) (lf 3227943) (lf 711652309108768792))) (node (node (node (lf 4764852231) (lf 85770229055516) (lf 4764852231) (lf 4764852231)) (node (lf 3154485265) (lf 134149546344456) (lf 3154485265) (lf 3154485265)) (lf 7315726437) (lf 3359103)) (node (node (lf 1140973581) (lf 1144001175227432990) (lf 1140973581) (lf 1140973581)) (node (lf 8389140541) (lf 91270471270436) (lf 8389140541) (lf 8389140541)) (lf 1648386740300103726) (lf 107215269625920)) (node (node (lf 101715094462613) (lf 7084369475098456277038) (lf 101715094462613) (lf 101715094462613)) (node (lf 1663175) (lf 8560118003799113007142) (lf 1663175) (lf 1663175)) (lf 3187075) (lf 11274616848)) (node (node (lf 8486322021408760414342) (lf 105561438355520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 53332287332425) (lf 3350935) (lf 7822203197156533583896))) (node (node (node (lf 40133852274697) (lf 6346436652957855711262) (lf 40133852274697) (lf 40133852274697)) (node (lf 64325255864341) (lf 9445624753240890982408) (lf 64325255864341) (lf 64325255864341)) (lf 16443547845) (lf 1597456)) (node (node (lf 86321931657363) (lf 9371765736944066543656) (lf 86321931657363) (lf 86321931657363)) (node (lf 2089119) (lf 118759604551736) (lf 2089119) (lf 2089119)) (lf 140753462198504) (lf 1335392)) (node (node (lf 1286173) (lf 954858784151928878) (lf 1286173) (lf 1286173)) (node (lf 16309215443) (lf 9445705851019532632132) (lf 16309215443) (lf 16309215443)) (lf 3326217) (lf 12080021520)) (node (node (lf 31338833158153) (lf 1144019866925105216) (lf 31338833158153) (lf 31338833158153)) (lf 1810635) (lf 3342663) (lf 10201137176))))) (node (node (node (node (node (lf 1138821) (lf 954846692208443416) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 14362001480) (lf 7046766601) (lf 7046766601)) (lf 6510321749) (lf 3424599)) (node (node (lf 79791760605869319544422404) (lf 92369580261406) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 134702322458773) (lf 78074720927756) (lf 134702322458773) (lf 134702322458773)) (lf 7047274535) (lf 734173610880778264)) (node (node (lf 117110136283283) (lf 963862685005971496) (lf 117110136283283) (lf 117110136283283)) (node (lf 17181450424) (lf 135252279214136) (lf 17181450424) (lf 17181450424)) (lf 2007157) (lf 1597564)) (node (node (lf 120956816359564) (lf 9371900848231422787630) (lf 120956816359564) (lf 120956816359564)) (node (lf 64327135043605) (lf 9445804941206451241048) (lf 64327135043605) (lf 64327135043605)) (lf 3244303) (lf 100063880069136))) (node (node (node (lf 2483101701) (lf 92369446043676) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962452104) (lf 139646433460300) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 8523603999) (lf 3228009)) (node (node (lf 42333143932939) (lf 9371729702649489375262) (lf 42333143932939) (lf 42333143932939)) (node (lf 1107986675685179542) (lf 91268994875406) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 9076870068535266164902) (lf 10603749406)) (node (node (lf 47830836387863) (lf 98967589650476) (lf 47830836387863) (lf 47830836387863)) (node (lf 125357547602052) (lf 135254426697816) (lf 125357547602052) (lf 125357547602052)) (lf 69826975031351) (lf 83571205406736)) (node (node (lf 1351717) (lf 12080185396) (lf 1351717) (lf 1351717)) (lf 9003002017000365523092) (lf 3473695) (lf 14362001424))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (node (lf 3154468879) (lf 78074452492296) (lf 3154468879) (lf 3154468879)) (lf 1892581) (lf 3342711)) (node (node (lf 17043571204103) (lf 10603823134) (lf 17043571204103) (lf 17043571204103)) (node (lf 106115288703129) (lf 107762072190996) (lf 106115288703129) (lf 106115288703129)) (lf 68726792429645) (lf 12080021539)) (node (node (lf 1253401) (lf 954857687324721196) (lf 1253401) (lf 1253401)) (node (lf 57729259986953) (lf 6789149506826970382372) (lf 57729259986953) (lf 57729259986953)) (lf 14093884496544902529118) (lf 86866250678288)) (node (node (lf 1368103) (lf 12214435894) (lf 1368103) (lf 1368103)) (lf 9076798002144061571270) (lf 3457325) (lf 756688306724732952))) (node (node (node (lf 10134560903) (lf 116558702215196) (lf 10134560903) (lf 10134560903)) (node (lf 3020234769) (lf 7969741112153366380552) (lf 3020234769) (lf 3020234769)) (lf 7315693637) (lf 107212852920336)) (node (node (lf 10134659219) (lf 6715398561528040243240) (lf 10134659219) (lf 10134659219)) (node (lf 8389107757) (lf 140748495257636) (lf 8389107757) (lf 8389107757)) (lf 2089199) (lf 13087014988)) (node (node (lf 101715094446217) (lf 864786790799114286) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630351) (lf 9445777892120896274470) (lf 1630351) (lf 1630351)) (lf 3326211) (lf 11543085072)) (node (node (lf 22542605918217) (lf 105561438388288) (lf 22542605918217) (lf 22542605918217)) (lf 14564376788) (lf 3547567) (lf 810731500642664472)))) (node (node (node (node (lf 1138823) (lf 10201563160) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 139646433460296) (lf 128104447402149) (lf 128104447402149)) (lf 8389369941) (lf 3375457)) (node (node (lf 83572078723204) (lf 7084324430306089467934) (lf 83572078723204) (lf 83572078723204)) (node (lf 134152566636692) (lf 91268860657676) (lf 134152566636692) (lf 134152566636692)) (lf 7986798663) (lf 10201096216)) (node (node (lf 99516071190661) (lf 963862685006004264) (lf 99516071190661) (lf 99516071190661)) (node (lf 680003) (lf 127556503011396) (lf 680003) (lf 680003)) (lf 13724904574675183108148) (lf 17047249022)) (node (node (lf 1302559) (lf 9371909855430677545006) (lf 1302559) (lf 1302559)) (lf 117112149942421) (lf 3277079) (lf 12885426192))) (node (node (node (lf 4630618117) (lf 94568469331996) (lf 4630618117) (lf 4630618117)) (node (lf 3020201997) (lf 139652204838996) (lf 3020201997) (lf 3020201997)) (lf 2089183) (lf 3244397)) (node (node (lf 42333143932933) (lf 810734802667208734) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339772813337) (lf 118756785979406) (lf 31339772813337) (lf 31339772813337)) (lf 13282128667113555558440) (lf 92369916493864)) (node (node (lf 84023517438318590189256710) (lf 7822239236948668891180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12027736542807803314182) (lf 134155988795496) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1144050111280365782) (lf 783712100156669968)) (node (node (lf 88255274378863047984037892) (lf 963869282746941492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 65426915254343) (lf 3195173) (lf 139646433460240))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (node (lf 7449468943) (lf 90169080578056) (lf 7449468943) (lf 7449468943)) (lf 1990887) (lf 3375485)) (node (node (lf 10671480971) (lf 9371900839435329765406) (lf 10671480971) (lf 10671480971)) (node (lf 864792845495992472) (lf 101165136543766) (lf 864792845495992472) (lf 864792845495992472)) (lf 15906726061) (lf 12215148598)) (node (node (lf 48929945346057) (lf 1144008871808598060) (lf 48929945346057) (lf 48929945346057)) (node (lf 57730333745161) (lf 7969822192339821985828) (lf 57730333745161) (lf 57730333745161)) (lf 70927023841377) (lf 86869740339216)) (node (node (lf 88859811120682653817520134) (lf 9371909859828724056118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9076798002144061472918) (lf 3424565) (lf 7084324427007554584600))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (node (lf 1369119578441187344) (lf 9445561702846107680776) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 6778560549) (lf 95668450738192)) (node (node (lf 29139004497941) (lf 7895990182247599030312) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581215) (lf 127554489745446) (lf 1581215) (lf 1581215)) (lf 1958125) (lf 13087244364)) (node (node (lf 828746454143238280) (lf 864786792409727022) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14966907023) (lf 8781623057767711047736) (lf 14966907023) (lf 14966907023)) (lf 3449251) (lf 95662343831568)) (node (node (lf 7046766631) (lf 117660629778496) (lf 7046766631) (lf 7046766631)) (lf 778333) (lf 3293509) (lf 7896026202248525037592)))) (node (node (node (node (lf 1204363) (lf 6641539521041959993372) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 117654187327564) (lf 101716168319113) (lf 101716168319113)) (lf 8389369885) (lf 3514795)) (node (node (lf 92369178402948) (lf 774706005648179230) (lf 92369178402948) (lf 92369178402948)) (node (lf 65424767508503) (lf 118756651761676) (lf 65424767508503) (lf 65424767508503)) (lf 15638257863) (lf 954870333855924252)) (node (node (lf 117108525670533) (lf 1144006672785342504) (lf 117108525670533) (lf 117108525670533)) (node (lf 1728707) (lf 118760544075846) (lf 1728707) (lf 1728707)) (lf 134706416615604) (lf 711652306021711888)) (node (node (lf 1288081172555055118) (lf 1144009971320455214) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 119311307415701) (lf 3391773) (lf 139646433034256))) (node (node (node (lf 78582687194285503361908741) (lf 6715398554930970476572) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 90673421238057828838834188) (lf 139652339056726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12987084341976450695256) (lf 3285391)) (node (node (lf 95118293049483) (lf 864777996316704798) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737953542169) (lf 134149948997646) (lf 35737953542169) (lf 35737953542169)) (lf 15638241449) (lf 11544059948)) (node (node (lf 87421443301511) (lf 105564659515436) (lf 87421443301511) (lf 87421443301511)) (node (lf 14430036103) (lf 135255768875116) (lf 14430036103) (lf 14430036103)) (lf 1024123) (lf 85770228695056)) (node (node (lf 95119098552453) (lf 139650057355316) (lf 95119098552453) (lf 95119098552453)) (lf 103367511432038939215151126) (lf 3326245) (lf 6346391613663047041048))) (node (node (node (lf 4764803079) (lf 864776898684125212) (lf 4764803079) (lf 4764803079)) (node (lf 130853629116558) (lf 108860778528776) (lf 130853629116558) (lf 130853629116558)) (lf 1990851) (lf 3473789)) (node (node (lf 11745353871) (lf 1144001175227203614) (lf 11745353871) (lf 11745353871)) (node (lf 4362575925) (lf 134150485868566) (lf 4362575925) (lf 4362575925)) (lf 69826438291503) (lf 12886237248)) (node (node (lf 48932092846089) (lf 98967723868206) (lf 48932092846089) (lf 48932092846089)) (node (lf 1663115) (lf 8781623046772594769956) (lf 1663115) (lf 1663115)) (lf 17249067201) (lf 819747494782369808)) (node (node (lf 6715398561535624495238) (lf 1144014369366966326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 53332287348809) (lf 3211577) (lf 9371720692151699734552))) (node (node (node (lf 13356032135) (lf 10469998620) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864371) (lf 9445615746041636225032) (lf 64325255864371) (lf 64325255864371)) (lf 16443613413) (lf 286736)) (node (node (lf 46732801187861) (lf 7896026211044618059816) (lf 46732801187861) (lf 46732801187861)) (node (lf 2089143) (lf 140748629475366) (lf 2089143) (lf 2089143)) (lf 1941737) (lf 14227767363)) (node (node (lf 972878684850651272) (lf 11677532206) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 14430150867) (lf 8560181070686570725444) (lf 14430150867) (lf 14430150867)) (lf 3211529) (lf 11677319184)) (node (node (lf 3825541157) (lf 1144019866924875840) (lf 3825541157) (lf 3825541157)) (lf 104576584825608356753915930) (lf 3227975) (lf 7896071238244798824472)))) (node (node (node (node (lf 7158066364012550996100) (lf 86871887822876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828755251310133384) (lf 786508) (lf 828755251310133384) (lf 828755251310133384)) (lf 8523620447) (lf 3309923)) (node (node (lf 13624254603) (lf 783713201681711134) (lf 13624254603) (lf 13624254603)) (node (lf 11437512781245968695318) (lf 135249326424076) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 16040911015) (lf 13087506460)) (node (node (lf 7822122132367603810436) (lf 783720897994670124) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97926681115941660810297348) (lf 127557845188696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 134705476960436) (lf 864774695634010128)) (node (node (lf 352291) (lf 864790090944610356) (lf 352291) (lf 352291)) (lf 9003002018649834406084) (lf 3522845) (lf 139646433067024))) (node (node (node (lf 13221568645) (lf 95667980976156) (lf 13221568645) (lf 13221568645)) (node (lf 129753983254668) (lf 17046683772) (lf 129753983254668) (lf 129753983254668)) (lf 843877) (lf 3277173)) (node (node (lf 94568470126730) (lf 10603790366) (lf 94568470126730) (lf 94568470126730)) (node (lf 101717107974313) (lf 7969822180245194080270) (lf 101717107974313) (lf 101717107974313)) (lf 130857723322570) (lf 11678277678)) (node (node (lf 118208171532435) (lf 94566322077740) (lf 118208171532435) (lf 118208171532435)) (node (lf 57729259987013) (lf 140753461313646) (lf 57729259987013) (lf 57729259987013)) (lf 114852675792889672121417788) (lf 783713199668314128)) (node (node (lf 99517413499013) (lf 864791192335286326) (lf 99517413499013) (lf 99517413499013)) (lf 119311441649815) (lf 3260711) (lf 711652310450946072))) (node (node (node (lf 2617434119) (lf 1144000075715379228) (lf 2617434119) (lf 2617434119)) (node (lf 4362461225) (lf 135249057988616) (lf 4362461225) (lf 4362461225)) (lf 7852597349) (lf 3383707)) (node (node (lf 1140973577) (lf 6420241649148895789096) (lf 1140973577) (lf 1140973577)) (node (lf 4094074925) (lf 101166076067876) (lf 4094074925) (lf 4094074925)) (lf 1648386740300070958) (lf 1144021520621748288)) (node (node (lf 119307280507029) (lf 819750796135940142) (lf 119307280507029) (lf 119307280507029)) (node (lf 1958091) (lf 9445561719338782097446) (lf 1958091) (lf 1958091)) (lf 3195139) (lf 92367298560016)) (node (node (lf 8486322024707295297670) (lf 1144019866924679232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53332287332377) (lf 3375425) (lf 7895990173451506008088))) (node (node (node (lf 40134926016521) (lf 6420223629252828135454) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987297813) (lf 8560262102494514708488) (lf 64324987297813) (lf 64324987297813)) (lf 16443547813) (lf 10939760656)) (node (node (lf 99516071190675) (lf 864783492264230952) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581121) (lf 127555697705016) (lf 1581121) (lf 1581121)) (lf 7986913395) (lf 786499)) (node (node (lf 10478164980977407000588) (lf 11677564974) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14430134419) (lf 8560262136579375169606) (lf 14430134419) (lf 14430134419)) (lf 3195149) (lf 98964368424976)) (node (node (lf 57728185999397) (lf 622664) (lf 57728185999397) (lf 57728185999397)) (lf 1827027) (lf 3457353) (lf 10201169944))))))
set_option maxRecDepth 524288 in
private def p21023 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfda16ac65305a900de329803684571934115457f8c9a15fa2adc64b0ab5111631084448ad7187c22245638c3a11121fbc60b07ed0d4e300835285ab176c16a422b8b8a08aa01bc56b006d000e2b180028ab7156c00145658aca000a2b3c567000530c602e8c30982705b46094c2b80c630aa60ec31318392fce0d28bf2835f11a40d74bf980c62fe22eac1ff0ba91586188856083b706940ed41d9834a07620e2c1a30389070e0d181c283af06940eb432586220c9219dc31306752e861748ba0864f0c44193432386220c8a152c07305492f660398bd88bd701dc2f54bcf86222f3a5e6c133003d073e243819d179a073a627c03f062611f41934c4d84c625da5f5c1ef17d5312e23c8c32986f09cc09045c38bba170a5f6c1f3186d2fae0ce824d17d903060f980c0979b2fac25742a5834a0a945e641df834a077a624c40107a10a8e0d282a3094607621c7c39b071d311e0ce825303990c7e184831e988b117c2574c43833a073a61bc19d090e30da324c073034a0a943244c3d804a054c0434c27833a309a04fc09f0805300e230848309592f7607080848c8f117c60446438afa300c256464182ce30f22dbc0750b6d0e361c6840286df0dbc201461b89b61114319864d0c35164620f8bdc8a5308cc3b3413187ba2012000c489097614a432086470c9a177430d8591088a000409846358c8618d2266c23308ce0d642664c418b7209ba2dfc29b076a16fc615465f8922018c0ce824d0cbd30fe0b48c3d8076024a32fc4bb039a136c2e185dd0c750ca623983970651176632f85d905a930ee14a8c2a987305a45eac03b011d172603185c918552ef60d28bbc8c6f056c04943a9834a2f521d2c3a507f60ea22e4c6370b85061e20c81868b7317242dc43cf8922018c1e74c2d893208546164c37852a073a61ac401078d30ce1888045064d191614b85fb0c8a14a2266c4bb099916de24b85b69863122c1974c2f8c9a186c22246458c1a19120eec1a503b930b623984b886530c441944bef8b2e168a2f4cbef0bd10ca602483289857067424881ce97b312645ec46378bba17f45fc45f98bf2170a060c29504fa030431b43cf879e170a614c4af17ca188a613c24d03993096184846b07060c7a1e7c5dd0bfa0cba1e6c3cd07fe0f3a611c3e518430ddc1e5465188fa0e543284b9d86222e72316c29b0c6d17e62ee862d0955163e2c785f88af718342bd4c1f82c6019c0494c1d894201ac19d4c1b807214d260cc471097117560cd85d48c6f067431b4c17828a002404745bd8b7a161e3218586982b002400281428c6f121c02f81ce8b7f04c42df858f8c6e163a609c21d012930460bd8539083e150c5c78194977b01dc5de4c0f827210b41e54c0d821a10641d14c0b885e139c2a54ae39816303457181fd15fd3036100820915bd302e52d8a5303fe293a28fcb4315ce09fc56645198a3e112428c45c78c7a171a604c485095d0e3e1c78402980f140428b4c05819e007a0efc2f505f2077a601c5dd0c5915762438063095e157431141af833600b411a81ae9803027406c4bfd8852100a29ac09d017914ce299844f0a6904160828bfc97ff0694324c4a303bd174e32485d297fb10640c445f3813a02ea1bcc3790a0915762ae85f3065d2fee009845a97f31244197c30b065d2fde1858063066118fe31b863e97eb2e642ba4bf38422127c03481da97e302142d7c5af17df19342bb45cd8c8617325f6c4ad039a2fae5cc86228b93192c2e446058c921812328c311007e0ca22b6c6510ada184421b4be985b60c0a18ec30906392f9e2d68be58c9617ca56ecadd15de078c5714add83f607bc56e4be3833606ba5f0c067011d140e28184028bab09e423180310361030615d85b90c96175205fc0bf000e03025efc17b024a06522b7c2e7099214fa1dbc6150c2e178a04bc3b70ade169204ac097000a02522b0c0490649157e00185610abd2f7621c854517b719743074bd9834a0a8410981dc97af118c0d745b7862616da5eac49903b92f4e189849706752e3602481208baf18242eb40ad971a218c056882e86570c4419543c397a212ba1b1c35d06c60f0c2014bd18c1218925e7c48100960c9a2f7c60d0bdd182632685ae8b6f0efc19d45698ad216da303c6370c11168630385a08b5706dc00f45738b5610e42b98618978f2f1c2d04bcd894607725e5c1a503bd2f260738142978f197c3074bc5822e041400f41118202044400f4b8b88322e2a5e1cbb9087117ae0d284a503bd16062f586430b012f0640882cb123517b607d85ed0b1b18dc2c6462f8c8618ba5dfc64d0bd12ef625281dc9777165c3084bb9972a1842303c65f0c9d15be2b786068b9f17bc30685b48b33173c3248598976f111c2984bb58ae219625d9c0a30982090224dc49b0a612e8629b8ba0974b2e941814bb18bc2165e3298596975f06d411d4bad85ba0b6449f4bab81d6141c1d14ba985ba0b6c42e4ba782f2105c0c04ba5972a17825d1c10b03112e8620b853c973f044c0bb4b9d88fa0ca25cdc5ad1733192c2dc45e58ae617925cbc0e7003d2e5632986509727177c5c8c65f0b412e3e33185a98c2e16a232ec65f0cb9167632e865f0bbd15c62b8859c971b2e344a080ab0ecd2e3605480b10f352e2e0868188887b05e420682db030110ee0bd842103290fbe21e83ef0875) (q (ReplayFast.packedGroup 6 0x150c0ca852102460f2a69cc409087102c620a80b09a6f2f3c625823a996306240c5809d1789045e08b818c99430ba420b8597172a06046588ba081e3103c07882e90301108e2118ca09a6b109c5c8865d052f065414b85429a4f10546934d338aa6107c21b4d31824a10ea04bc41d081a10da015c0970329000e04d802b000534be2128127032934b621b8bdb97b6150a695c3b7087134a620b81829a4f02ac0c14c3b80aa30ea61bcbbf0c1230da18fc03508de0c7a692c06701ce056c0a24d2391e2098c4814d21877a14ca0e7c295039d347e23083490bfd3476047809102da088230ac0630c29346e01a846f17c52fee00a8bfa8c2b124430a4c6d88de31b268cc0df0109314e2f48c3c97eb11b413f8c52892f086424b419d83da092c0a68295192e2fd40ce4d1786820cba68ac0390121344e213819698eb105c174853e98832e4c18145cb80ee31d2137cc870b9609ba07dc24d1882309a001c00301f5344623c8d0f807e0c9a681cd03191d3436164821e9a172e6c6134c8580ae3212684c0630bfd321e0fd8c869a0f07c40ab80869a0b17ec1994c7788e631da681c5af010134060298149010102d604d80dd016933fe1ca828e99fb0cfc604464380ae11741038347090a190a2c0c3590b01172e30485ca99f717ec31c4ce38842338a67cc24f01ba09ba67bc31306e533d63048625095502c6058818299e70f743ca4ca7881a329a0a0c13f0282007a678c41f0a7205e420683f699df0f341e8837707d9146e22784470a3533b62068cda99d710b409c819899d3103466d8bbb086d339e2068cdb19cb2eec21c4ce3832e33865e3843699ab0f9466a4cdf8cba2e44666819709a633760618372989310a46248372982314840918c1099b70b9405481829177107c21088ba99b310a419b837299af04340c34321881215b419049c3934e0aac4e14cd5821a0e82669c03d0965128e25181d8850314341404cd181fa333e1bf80e88cab01bc0eb438987121952666c4270a89332e1ab80a09993042c0c24cb181d632c2663c2a100e62f222e8c2d50ba20a72302c41306410e263028388899f1344267845a998b0b8c286853c998706d41444cc188f20caa65fc47d064d32f624f81d8997719742a2437b86f603a223dc241047611ec0e24cb9859602240ba4cb782160a3265ac1b5051532ce1bb83c89963141c1464caf82260a32656c089044d32ae19b813b0799327610b8c9c9953150c5c78196994f03bc0c04ca582320622651c38b080532862938542993f0d6c2ed859a993b00f404945a78b12169a64dc46f18dd30960fb8c249933137413d82ba992f014406f8080984b00d426e85cf18492e5e0368b96839b12440e64bf198de03845f84c95804e03845f88c86968f0e1c5a3425580de0952257c487095d324e012834b18b9324602181c2991f09e40d54c8d83f211b413f80810b5e06c22ebc0470bad30de2378c369917083c0e24c89808a0c92643c46318dd32062408c80990b12141a3802708c6190a1e1c46309060f0c6374c83877e180a640c04b0655190e321808498ff0d741dd83b90805314e62981b098fb0e5c2b0439d88e630ca1b7c0490739077610781dc86db0db41b74c27891a309a2ebc21908ea137e14181c489bb09ec2eb444189ba110426f45d788da06c215dc5d70575314e62980fa98f712340e64c7988ea12e263bc499097131d625281da98e701a40494c7182c62f822dec05b0b7931be016822f17c531b601982790361307e01e821b183d16f604d80dd0b7931ae23f81c498d30fe41e54c6788ea125e24b84b898cb04d40744c63843601a40ee4c6188ea070a5fec37717f9317e01a846f18ba09e42f88569036131761c2831e98b707ec1a4846f17c6173c18f41dd8932077417981da98b312040e24c578902070a62ac5d508c60f0a629c58d0b65314623184ae8c3b121c30e4c37806a0c7c0d88381186d30ee24381f50399305e3d387a917db0f543d0460b893e2f2a12ac2550c150e361c9838c97d710dc1fb861097af0f643d34bd3849e136a2c0c467013600bc11980b50b020c725cec05f17d92d465f28bf89693121419784611851041e08380e8968f11ac18f465384960732326c03f0c9711cc19345bd849616f2323c5f90399125624a84b88b930a542e4460d842a12ce0348090896318345a881ef168d10fe259843f09610e761ce8b9c8c7b01ac5e9443188620662310c61d08c200cc3128bbf063d187e02d824b090e073230ec4610959127624e833a8c2f017430b46158c2a2fe230bcbf90922092c30a45bd819a16f40e646158bfa170c0e6460d840a07ac5a4460b893e076a001c58d0005180e252833a8c0301b460b45ff890e2faa2dfc0630b7d179e1a186468adf018c61d433183362f5a190c5370add06060bc8180832305ec0c8419782f6065a0d6c19b035906ce0cd81b28357066c0d541b1833606c20c1c179030505fe0bc817e83930c24190419582f606520c9c17b032506760ce81c886170c2c19841cd833a07320e5c19d0395151e29c85468a8714e42a1453d8a6e14f2199c30b066514fe29b853e8a8b14e42a2459f8bce167a2eec6170c29164e30b85928acf17742b3457d8bba15f21a9c60d06a5159630685648bf718342fd45838c1a160a2edc63d0c05171631e85fe8b1318f42c443f78ca6) (ReplayFast.packedGroup 6 0x2f8a6eac4190315372600c8dc908b5374e0328d7f011d36666e58d989ac306dc6b04dd188320e826e7c0b9021206126e6c2cf1611372e00b801101b137265fd801b01b1371e06a82569aaf075c6ab807302dd045e20c80b9022d37162148d3a9b870b7429f429d88322ff2122c245053904de6028137003d0a7e2d285d3053d0b7e11482df05a90a7e13882af053d370616583068033006400980d89b7f0d9c57d4dbd898208fa2ccc04102390a0617084110b320a02648c9f519222742332c6650a8936e60708aa0916722cc4e84009802e002405d4db7802e02ea6d9c411176a3312332c2e90cc935560db808b044d199633086650ace35526d1c1a3034a08826cfc0390175324615589b2974f1404298451b8a02146c298456785d22e9a07ac0ed01ea159a5d3c597172a2e9c13e8ba0850303dc140441185c2104407b8180922f0ba448b4c6b888e145a62cc59703012f860258c58972700ec008811c9377010c635494f8032002c05d4931862e0c441cf48d78086010414448b793a228f4459c527146122166cf85de903b06ec44247d1884e065230ac33f0c290a5e6d182f9052d070e0e1803d05110a5e51d8da305e60a5a3dfc10b1922332214bc297103a1f444a64297852e0b1440e8db28dcf30545f04297852e0bec6d14297852e36e437388b311ae22dc3df8551056636ea373cdb9103a1b9c498826913751b9e14b8db9103a1f443734935979206223e8c26913e91b9e49a86e70fa236dc4a782dd171f0c0c5c98b8e9b7715645844db985da368a14bcda305da0a5a535c1f314d536de49a8551129d36d626980c304ad36ce48a8267129935362648d4c83870a2423f81c29b63074c12b4299884e34fc14c81949b5f0ff41ab8d5e9b5b01940474dab812a29826d4ca3b147a15444fa4d658a022edc28a46e79aca24d2281c28d08fe140c28a46e58dca1b9c00f4c9188fe32441444da789e60dca23fc28908fe0a326d0c52107a125be1ab83729247248c6d0896e9b4b088411380691795368e4c8881d04ba25326d0c26304ba24d26cfc65d1a7d366603681428b2b16545c88d809ae735cc6cc8a529adf02dc6b7801e97632ec4181402b884a00aa218cc01000a17ca09bc13708610a5e14b89f486570cac6408045047536260df8d5c903b20746c482ed13e9367605b80a09b370ba46934d99840e07b45ae4d97980a10c26cac2e9174d362640e89f51b2a0b146c44d959b1206d411e84f9060d364e085816e9ac7133c6b1845a9b23045405c81849b1f0fe41fe83729b1336244c84d8d8a2a0a2a6c5cc010481362613089149b0f00e4047408d80ca35fc0464d8580ca02446bfc00701b120962128423025a20926b9cd7303e607c452d4d7395de08245284d6796be29ac0fe8b4c9abb00e411d4bff844e08840348bfe8c1701a4305481d903a28ea430c4d11a8520766bb8861036a08f426082f305ba0a5c6b3881d0aa20c0c2f08b951aba14fa6b0c0b904750a7e092829e831b10640c642a3854632f42f581d70caa352e0398c489767128c2f581d700e60f3240ec81d1aed2ebe1598302971f109c5ef4a2185ba14f2488c4290c0523e60da823e8ad315a431d4885821e0a2214bc297147521d616d8d26852f0a5c164886184d62452426c06500da05c214bc2971ac120965c78194852f35dc14b8551103b0bec51e429790ea35dc135829705e6042c66182dd11f2244420982f9110a35fc29e8507196d0a5e17982dd052e06d45d7823d01461304430853f0c9e196432d85710bca34a442683031a6a0be440e429785ba209447c8d73122e0c0c33085a305f222142138296922f2e542cb84171a522ecc29f48759aee21d408582fb04d6330c48b487585ba361443a84171a96130429f8a210cb215c46934d8585f635da6c1c405174536062138d589aff193c32d8d351aa92f3609b8bcc86f70194048413382660dea602c0d3180935f60da8507051535ee0da82209af3313c1d04c0d87ca0ddc6064d7784c626426bac4170a7d35ce65085e09ae32e5429f49c5882e0ba44e281809adf088403482269adb069c1444d538192354a4e2cbb5174121364268d27138935ae60080050a6935a628a828c9acf2744159880c98af0a4462b83a499ef0c5467b45938b26178a6b2c93105661f42430c413082e21826b1c355097d353617384171a9a2ed429f4d5f8312357c0c5492384c609a44914d6184d225326afc041017935762098a1e9ab701bc1114d598192065a6abc06903ad063608c818c996310646584d558bca0c0a6a9c425032d354609684250329353e0da828e9a9b105c66d4d4b84d609a448b894f1a9306d411e4d47837a0882270c4e109c6116a6a2c1b5044d350e0e0823c97e307e45f84c8d806232322c8c5390b21067602a819c9a0f01546834c9583f6325262dc03518b52d2619f8b489a8311f41914d1780ae345a66ac37719a934060128d008b0303742c04ca9884e32a2647c031191d0f0e0fd83c2990b08046424c5d80663172329c05b0ca508ae0cf822a86a70c341a940c182960302058c2e5016134fe21385429a530ba46944cc780d634520e6c063039933162078cc4968f00cc5a34ca582ba331a645c4191949320e23a8c8a80eb01d4641461f83de187a69ec48b049e12ec26d4c578096315a301c0770c0534ee5c8865d084e))) (q (ReplayFast.packedGroup 6 0x89c0b18c390116380a30ac42f06e60d5c64081bb036a02ec313863b0f1e078470b80dd041a2a5454c8a93151e2bc430a463b9bbe098c70b87c5041a095a313cab115662ab45558a87067e08cc1ac893a8ad3155c19784f909f6382448e81e105fa139c2a082730c76189c546823d0aae380450984f909ce15042a680bf1c16381c21084390c222e546ef826904c603742b44a8d8a82139c27c84fb1c12155c197854d05fa18ec139891d03c2189c7008a13036a386c7038ddf08422f0a31dc557065e13e427d8e09123a0784273854104e618ec6f08e0104d2098c70d8aa501ba15a411e80be8ad32a3454e8a9b08d215a2552cab1156a2a9423185698ad2110270dc4e709f213ec2ab832f1c120bf448e8e01190206d405f8e0b1c0e385c06e80c7041a2a3c54e8a991a3e2a4a31dc4e70a822abc5918b1f049e110431d85c30c3e2bb4252c077094a0bdc17d8bca923b10bc273841b04e624741f38c7f06e60d5c70c8d239a4608f270cc2fb0ea521f643e8ddf1c2f037c06e8a429a4706fc05d8240923b139c2a08e17123a0bec6914cd384d209ac471491d8c4e2c7c570891d040e334c52c4e1789ce383412b891d1a4737846918e00923b095c5578b1f15da2bc40f7891d11d1383617b8bbc9c1313e42ab854d01860bf47068d4905f63822313cb1716422c8c58f8ae1091612ec64084d9161a18d419f8627180538362ab82fd0186284c2a68e0d07a60bec6864e0d89ce0bf41b380c309f613e42a082731c1a2b8411e8e0a95c32c5c5908b2315c22c7c2458469097608c40fd84d90ad315a40d64e0d865e139c17e8367018613ec27c8c811c1a30a47058d17837e17cc1204c29962e29645908b23163e2c3424583471a2e11741038c2885b30b6c16c82dd10613856035803d0121384e5e381949c23108467081949c1b00f41bd4e0381d2007a6fdc10f01fe30123e4c7c907c224226f6c049051d223e706888e91c337b44f7487d91c221f46fd4dff87be0f845014dfb99c6380a43ecce304d621f2197cc8b065d37de2058409119123be135826311de354447348df885e0ddc5fe835d079122762058409144522065e7828507491cee205840913cd0cbe21784e70e76284c17b82fd0aae1534197810b19922e8c1fe837309f60bec2f5889d12d2331c46f88811af705dc0b783bf07cd237e4b48e0111be10e4210845891030fbc686888115e225c24b4c2c91af5237e4408d7b12d1220630c85e505520b24440489d89ce0bdc39d832f05f60bf42ab854d113a37847058e011c0e03243e2489d885e2e8c1fe837314260bec2f58df711be223c2108af1113937de70687c519c62bc6127824b15e11f6612b87538ea61f626f0ccf30f4132d66ff8bad884210e24b4c91d04c6097c3ae491d9a461dda440c30305ba24741318880923b1ddc13588f2913b24744b9832112d1223e4478dfb1139237e6718df68f8b378c3bb475391be1d4a197c2f705fa155c2a6832f123e2eb417d84f909f637843e281b51b4a32d46fac44f088e14523e2c91f0f8a0f8469187948f8b1f1467987229bc33524168444d834611325d6cd8d0842284c21c86190bca2eb417d8de0975b37d45d68302865f139c39d82f70a82384417d8d9109f213ec1f6832516422c7c5918aaf161a12ec24184d90c7618e42e185fb0c3e2bb42f58b1700ba0cfc1974e11885e139c39d82f70a8236bc1b983ed09f213ec5918b21163e2abc25d845d0906136431d86350b86189c30f8aed177a0784255473b85fa1cec1e98e110216332442682fb1801384639d8a1301860bf42a68d5b9be2363239dca131c220bf42ab854d1ab6332417d80c318020194037873b1a19356e17d8a131c22030c17e85570a9a13e427d8dd31a1a362c0da8d5a9b1b1f041ef88cc9a1b338c22c488184be1d7a39fc8d107aa233239dc1b51a19116639d845904c609ac43f473b8e7e1d1412f873a88b322741308880889b11642268d8c9c230bec06182fd0aae1534704493f9c2224fa5d6c2dd175a38461f087d49c13284c7048e0f99c638346fbcdf711393836706888d04c61cf2706c25b04d21cfa705c5570a9a284c704ce011be2381e44a826919e61d2a702c73b10fb09a443e4dfd9bfa2202701c73d04ca1cea321cb1714b22a5c5908b1f004603843214e0193d60f744ed4dff918e241644a860511b1240615888b491c337fc4708901120a220421083209bff338c6fec88f04ce1d126fdc25d0e89247e3fc83df13d51f2e48f83e10f9537e6302874e9bef338c3a2825d111d1d8e67987629427102c2048407142537d616c83029be7108420e88d09be310842b981969bdb0f544f54d7f9bda14026b4c0051afd202620083728eaf0ae415987568a0320241eb87fc88ff0a34280847f1ad11f16131826b0f8937be2ee83ee9bdb0f641ef8a2891bf09a4131826b11bd37866f082b31266258412e87849bc337843924deb85b20b743b44d2384d6348a6f4c7771bcf096c3b3435187c201f41a84de584c6378e13489249bc3098c13487ca9bbf1eac3cd86050ecd37761ec89ee9bb7155c6ecc9370f1e257612e89708ea71ddc12d825f0ea51f663c7890304ce098448e471f8f9e1f6412e871e8f0725743c1825d125536f619a83d09aeb0ba42cb8b951a5235d40518dbc85bf09c416f4cd5883233526ebc0870b5e) (q (ReplayFast.packedGroup 6 0x1cf23bdc0b10edb165c30883ee8e93338c3a4476399c61caa337ca130cdd1d6e431860510ed03c606b80c30016153427d8559058e0bac17782ed0caa1efc3ad8d7301e11d6e5098d730e670fbc671861111123284409471f8812101c3cc466f8b2e167c308865b1969140e6ef876319e6196439987990ae202c223ec8151a2620ca08fcce30fb103c6471882701e209744798d4d11d903c6679875a81af03c400584f909f6035c11381bb06c20d9c1b4855908fa106c17782ed023e140a23ec559044e06ec29a822500de0fb4175818b030a0bbc1fd8bc908f918ee6fc873c88fb0f243374323979e0c8c2b0847d052112fe25f8203040a29fa25fca6d040e2daa078c00b01ae0b142ac40d78016153425f842909f213ec1b38361142618ec05f83ed0c861f242b4826104ce24fc3e580d71b1a108421c860f0c22337c2cb83a30fae03c44a4463b942618ea324c1ed040e2d8231dc01308520fb40618c290f9215a413082670f96035c0688d8d1abe064c1fd8123079115a667986b10f25155e13082670f9512fe1f6850109f213ec1b384bf0a020fb4614801380260c922a4c00b0ab112fe05f8642894b102c20389ec88a7149c4f743a590b227a40558790874721ac1ef87b4823f372c08f43938ed61dec12d8790865f0bac17685ea83a7012c6f64115918e23646cd881e820f28dc1ea8a2e809b107c6964013822a01140c2400b809a10bc27383a519ee0e4c2b4800b0592044c045808900260dcc20083fd06ae13ec6d1801f020e058c1d083a30a260c9a009c393009a002c044808b0ad2044c164842f09ce155c19783a505fa219467b854d002613ec252825712d2074c143c8690519074e0b9888f024606f6210811b9c2610e2009c11308020ff41ab8a8f07ca058c229833a801710bc273832f07260e940268cf70ad20bf427d81d306e610041fe835506ae13e46cf88f90016023c009806900ce095c08d83eb07a214b429581bd08b60aa46a3411b8a8209cc1438ae111be1402005c42f0016046c01f83a1074e0fac289851105ee116c60a852d07a1074e1c9804d065e13ec03582f7011e00f401c84f911f20bec17e85eb04420aa40dec55710ca15344478421087218642f2887d1bb50136197842f09ce0e944328cf7072615a42ab854d09f6013416481130c76089411381bb037a06d45e784a506e610041fe835506ae0e841d383d30a22116c0e981d505fa1db4447404d89f20e4c6a482fb065e10bc27383a5017e15a41c984fb09f212fc1b985490802155c17e88650a9a01343db822705520afc32483d307de183c30c8b910bca223c210887d0e3e2f7c3c1487d85b20c0a324c6430a0232cc32483c68f6f139c217837306ae0d541fe840105fa33dc0de828707a60fac447876d00e607545fd852b07a11db60d2801f020e048c708454987fa1004112822305070a0c3b6404d8a9201341e3866f8a02190a25fc42f09ce33dc1ae84a5044a19bc11183eb034606f41428377077a0cd428284bf08b5013608d81bb19fe01323a3c1831a520b9449f43a5874a0e4c2ab854d09f20f4c17e83ef0c1e2e446a482fb0186281c447463b834618ea1d2c393065e13e41d28d49017d0e96197886509f2030c1c985690aae153447c87470592044c5cf817300f2048c17e819311b222e43db8a210a0e0e945e782908f6f195c32c85890ae21edc3ecc7670e5602c43a447b784d2038c44980ab10291d1e2a684e70aae0cbc2b4839309f213ec1b388f910ca030c217854104e60bf43ec80d50e8e2b8432181bb011d1d1e28083770792048c0c988b90f6e1ac43a34193884215cc0c947b79be209a43db83e111211f66061842f0a9a0bdc7078d990ee732cc280466f8cde088a358c3e10e49013608d81bb009919be44082248cdb1ac4337825b0cd91ac613482630d611db65e7877288a7114c083801e873f10846708192872715a4197855709ce10bc2a682fd120213e427d83930eda1f641b983571b3e0bec1cf47d9812a05b4089835d1c2a2a323b6c095022610bc273876d06e610041fe83a30742144c687476d89ce331c7068e15047e1f621c9c865123a0e4c3b64773850a0e9a3b6c4e7085e0dcc1ab83d307de18445ca88651a4602fc43e439387a60fbc3078b9109ce383412b839307ca0bdc686845915e21db406f88ef14a2296c0f788e88edb1db46a8877287270fac17b8c7f05a20e441c9828c923b10bc2738aa506e610041fe8287123a044c1d183a10a2630cc11f8e18923b10bc1b9840107fa0a1c2a0827315362472143cbcf050d2a962738e0d04ae2a945cf8881047a1d4a552c4e704ae1d4c1168a9b1ae61f245578b2314b22bb454ec05101be03ea54dc2f705a122061418880951f35e41d14a8d90d20a42432c40b081a10244324a078842065a4b3c73d04ca37f249dc40b08121e72480c557065e0bf427c82fb1201140628083d907c2281a48ecae30f922b82480c431073f09043a9428787420a1c1cf48ff97ae1c92434c39119451e2e3c5886891d7262c3d3826313dd1e2e3c5826b04c2259a3c5c78b04be1dba434c75911d6098c47f47c58816103420388688c77069410f462788f20c8a30ac8b91202221a2b4c32f0aae139c217854d09f213ec20d8e0919ee24742b483d307da0f9c1f782c918fe18446d18373172a10041ab8615195a) (ReplayFast.packedGroup 6 0x112c22884b909ee078410e821b042a13c459c8b0915ce2bdc59f8467006a018c68588f2923b0c4427d8b1485070a0c05849018bb6366a47cc19f03420b52362c597172a34a41ac8c748bb702ac64f435b8bb60d6a33ac675052e1b121c3c597172a36541c38ba087070e0c1c289c48faf0e1c0e4464188d21f5a2f4c0690c81020606d80808763014c013814d03fa021a18ec0550f6e17a4233831c875f0ebc56983b316350ebe1d883af15b1163e23488f2825f04bc2c7833291e708c40fb8be291df05b4049431d805e0c72476c29307563492474c057004a054404344df808e137a472c5f90c3d237e4e189da863b0d6418e445d88ba12aa300c3bf02c6180246bc49103c6194c5cd8d1a912708c45f1489180d200f41068090911f154c2a1488988c233f2440c493093e088a419c061076a0cca416c60306ba2ff2415c553102734cc236c3b7060506ce018846d036520260a580e5006603e23ebc23103f2375a142c285137518de033803b0c6d1f263e487d714f9143e1b58b868887110c28741e59ace07c40f28a648faf2de41a58b808f931f24540834116f91f2619e834514ed16e6031824d184e09b62dc826c8f6f008c0f68bdc8f3b12445fb477b99f634f23b9c03503651dbe20f87b68b9f173c0e44759824a38423aac2c1195d1d4620687348e930edc1f74389998a14341c4413385c20602080c10102651cce1708ca68c9303446654557884e337a288c44b0971045616d81148a03107c46d44bf883e1dcc21b447d8fa60f644a543a385ce14f21bcc2dd1ae10da6058881e822b2ec40c140ff81fe0452191c41f0842107446940ad89e602b215ec0c919c50a1e20f84210ea10a0e5da8604815b002c05685588237144428240d795e21dda056c4f90016035c05683d3050e0af408d83ed191615341f786110b2e0c8c0c683eb085233dc1418d21066a08f414281c106f2358a141c3771b1e0a0c11e4287823602b41e980d70a9a13e41f683eb191610a41f786110b2e0c8c120847d06ae0e34143411b82360b1c2a44323817e14a4191411b8016046c2ac43238ece1cd4058879a823713ec19182251a8a02b41e980d70a9a0cbc6c78ba3017e0fbc294811b0c210c8e2a482ed05d613ec056876f01ae002c2a6832307ce0e8c20d8c7f097e35cc3ae83690a5112fe6ab84a302be31221d1cba3021635ec6c743698852106c23e8c7f12dd046e08d873486470f4c645811307ca21946ab8d730eba221c1f7861106460324399432391ea20fc650898d104a258a08dc7490ecd02b6279855706462e7c0bb810b0f8a05d409180ad09f635143b780d70a9a0da427c841b02360904214836312de11f21b4c4bf07450c8e2ab80ad0a9213ec6a282ed05d6035c27c823d179e0c8c3e48501176635ca191c22d06d20c8c5de8c2886d329645578b2315da192454e432394b22abc5918b1f05e6093c10380df0ea90a9621483c8815b0a940568177021602fc5cf832309f613e406b85291bc20da21ffc3ff10111d263bd8ca10f39046e39f8df302351d1e2108ce48cdf184421c45299c2e291c0708a86854b0a943b780d70016153464584f9017e219429485010d62190c2148377083e10e430786111a761d22294cb21152e096429442a589e61dbc005854d054a363421086b10c8619bc3e280bf0872183c5c88e171a2519be05682a509f6035c6bf8429001636bc1b9855905da0bac2f582251055190e40883e114190a9606b84fb015a0c8c25f82a5044a13e40058833065e1562152cb1f14b22abc586834d01be1d6212cc7d71492038454440ad89e6152416380ad19160b1415e80d709f213ec05f888104b22ef4321850108520ddc65982a5078d096612b8add04b20e8e52c8813155d02b6279876f01ae002c2a6882d09f213ec2ac82c7142620cc3378d8d1afe1ac4210842908720dcc30784011b5e34ec0568747074520ce6148643002602fa416c0d7001613ec2ac82c7057a0b145de882b84ae096452c8aaf0c92204e06f875c83a7074c192478394e61e0c53f46498c9229fc0f78a668faf037406f8a448f6f2f6c21c47739976183a3afc8e504d21d7a2c0cc3506e50da65868a97155e2c7c52c8b21069a16020c6c1a30479047e68b823c81af13cc06b811f09f2063464587b6831b047c27c80d70ede322c2188240823f1dbc2ab80d700160da427c84fb06ce0d842ac82ed0ab2030c2a68d6b031a0bac3eb828d10d22e7c6cc8773023d1f5e089838d1b321dcc321411f87de183c3088b910b2e2e5408f476f85de152223ec8d70175047e432847d023e336c67188948d631ac43ca455780160c142ac42598f92155c358876704b21dba06bc54901ae030c2a68a1309f213ec1b382ef1026356c3eb4813858e0bb41208d8b086201b46c947d787da0bb46b4832518511f2e2b98d128f7f107c21c47b781a2090411e804301751ed618b845708a21e6629883d08f270b6c0c147638ec62dec1a08b7e8f070cfc53c4763868e0d345ba475b8812101c4be45039bfa381413589668377015c5a4411586fe3192078c0f1105a098c41540f184d2097441c40d781ae03c416480c3001615342ac82ef09f6089c0dd853519921d6c1e981750246140c509866f032604523adca130a060fbc67186110e93165c08a447d8eb611f2281ca130a061d8c3a4877b19c6)))) (q (q (ReplayFast.packedGroup 6 0xec61b445197a21752225c91b110e209447d438785662e3a18bca0f10be26ac6d98a04862701a410a8c3e86230d3c484426f890a314200dc0dd0035043616d840d0e8e060a00ec00d048208f404e85aa803707ec117826e802b005452d81ed15dd005610381ef14a10036380800d002a0f4c00d40158622112c08684510a42007400a88d70e1e1c042a9838706260c5c37c84071c22048c36e8ba28623112c2288521003a005446b870f0e02154c18883130d16338c70880c302463122228c01508a20e1a086c015070e0434228c3e500350436290810d0e1e1c0446b86d10df21b2c20382d7055620aa086c015070e0c4c18b813d0f69005600a86a9021a1bec225870107ae1b8a225c70f0e02235c00a8697111e198c2ee855307dd043637d86ed0e021b8c1eb867d11ae1c3c380855307de183c5c88d8105e61b0200ec6a9002b1c04340801d002a1ab435c401d821a0bf438082f90896235c00a86ad0cce098c00e444b870e0bf432f8701002a1ab41c384510896115c29785590a2a2d145a186ed0ec60b0465b410d99160e1c22584570a2e04321c3c015070e1b9438043878e020e1c34f869107a6167c34a86ee8b3f1a441e985ed0dde04642cf4691802a1b6c361867d0d221c1c2058d330c32098c2f286c10a1e0bcc368438782fa0e1a479c40d1a660edc5f448d7802a1b6a449c2d711250d165c8865d08760d144474893856e0c0a419cce3049e12fa359c2d70605115657a8b3d04a62ae200ac2ef08a2115417684570896372400a82eb17960c443598af10d811ace00a845105da0bac5e58311154e1acc55a47c98a9e18123dac42907a111ae2358ae6896312c40fb81fb03c62d72340c00d0e010e1e1c386b88ccf1a04333476d82da05841e647638e0e1b2c28686f88e2715b429f46ef8d220f7c37c46ed8da21c3c29386fa86230c4438046e5801a1ab236fc5530b211b761fc83d0874f0b1c1834311870e003426986ed0e1e10242c8410d86220c5c08683a68d8b1db439946c3801a1c3a356c6ad0e26155436f46ad8aa6153c36e423385ca08cc0c14697883e10843564695883224c200ec695003a1b0a345c40d080e1a5a340c01d0d0110be1ec86751a5d0c562aa8a20801b1a2c371800d07a610bc17e86a9084219d43548313062a065c2738cdc8d731a7c00e87068d17102c20486ee8ceb2f1c21a465f862610b409c82f50f6917b622584570a2d172616283068b3f0c4418b8dd0874f10641d345118682296a287c2dd175d0a460da829089730a3c0b5828a88d729840f38af6868b048c29083cc860318445ca8cc48183107c447401b8dc60036235800d0e020f84348400d88d6003419e80c10622006c38083dd0df219f45c5869f1b3e1bb40558a92801b0c0427b800d068a0bb433e86c104ba1ae21a2c23d0602030410d834486030c0425c400d801a1b6a180c46b0692143a006c46b0a220d0c180800d062213ec587451186220c041898b0a860300342a6846b067a0d2418988f3163100360608015001a0c04048450f86262c62180c46b01820c4c180821d0a220cf4287451186260c44587834316150c06180846b06260c4458e833d16290c06235831306022bec188833d15f111a623488928a1f0d2458c44b986260c44585446b8a2212e40f080c1062211ac2e4821b042a08742878b6916b62db45a7865b0bda018c2d68abf1732309c345450f897203042e4821b08d614440f0859f0a1e2d54278865f16ad143e288859f00c619d425c846b03c20c443628b7d170a196c2f685ad15822e64613850e8d8b12e406085c9043611ac3628231047a1ae2362c3010b3e172423586db09e20bb45c186b3849a1b022cfc675018212e42e4821516c60c0410e859e8d170dac5b7467589f6172232dc2311a3517b611888d688d711ac27b8b1e8b932c7c235c511062211aa2cfc3070db51176241845c8a230c4c58b44b986262c5c228844b09720c4458f846b867e2c321a2c4510a210726247883281830c4418980c1039213ec3e483870e0107263b18345069e0d2c5bb40c188d613ec0e483130622030419e834314e911ae380831306221f241c3c7070aaa153c36d82f10e1d072618983110f050306538834914f500be2e48b06803b1b8c1898015001a0c44479802f16162c3c1a38a5501220c44017831316161b8c4798b0f068600741f786110b2e36541a38a55161a07245ca8c751742141c1c3816d15f2058c56880c115d609f4075820d1aea0a4411986b2870f0054006808e803b19d4017831106262c2c37188f3161e0d0c586834714aa05f4139801d158e03bc1c3868b02da2be200ec01d001a05a408e438784e6112c22b831104fa145c58841c9805e0c441898b0b0dc623cc5878343161a0d1c52a8015001a34a42cb859f0c22196c61c808f07de2e84563816d0cea09f457c402f8dc623cc00a86c506820cf419f8b1f14b6247457f802f014634a461c85970b3e2b24308865b07de2e8413e8674805f1b8c362833f11e60cf458f834114b6247457f8b33003a0054006801b153200bc49f8c3918e2023c5648ad5028e03940e4861107de1b920e4c3870ace17b45ca8387174211ac0e4493f86b213e4595491d802a00340b6808e8d8b1b8c18988f316320d2438083ef0c221b1437648f3862623cc27d8b1c91e724741a084fb14c2) (q (ReplayFast.packedGroup 6 0xc400d8243049e2cf40598b3708d21824312807514be037c0664075959600c40118b3117e6182c583829302aa2c6c03a8c4f15b22d040a58c9882ab118c24284aa80eb2c1c0118b31159601d40aa8b26819b008c5988bcf15ca07ec565803108d216d42bd806315ea02046808c85069e2b6458d8075164d02ce5e78ae500c62bd40118b31159600c400d824f167a127c12181fb08f2312c54f80dd190e16d42bd8327000a00fc0ed8bcb14be089c68082a115b1026e59e802586ca2c6a00dc1fb00362a7c6258025166e2c6c23486090c4a0d94025c45d1679009624281fb08c6312c59b8cf508d1008e56583291572078c58d802315ea018c24840238c9a297c06f802500a2192c025804515ca2a7c0fc822f0136008c06682430b96084c5838157191e16bc64b4023813600942c285870afe18242bc80b3035603bc01141e395960e7454f868715ea2f3c0f18ae48d0f018c2ddcbcf15c912b64778b0686530ca4248cae50097012c32543299596018c57a839d06ce2a7c58d81e3845e00c46168a5f03f2038402b8c7704262c1c681815782ae054459383291595069e0ad8aca81f708c459b406381f6297c0318b130c9a2cc4243846303c61a1c4728ab880c7018c3438ab880c700d40318b1b01f6297c03581e3034e071c02d8491153e00e41b28b3d184e16ec3048469166e13dc5988d1d1a3e2c9a248c05b00c62c6c0f18491193503ee07d8b13004e018c58d84ad0b791a562ff845681f701540318b1b03c603ec5988695184e187c59e837115711a5601385bb0c12321c2348693953e312c59b468780c617d61b38b1a8b7b0d9c55c44ad8496018c58d81e30b7a11a459b84ad09ee2cc2256c1e3090e0d3461d8b99095916f602a84918b5a2e64613845681f7018c58d83671572078c1ce8a9f01f6115e1b28b3c81f712342de406383c6018c22b802f0922297c1a08b13073a2a7c11780e109e203ec59e449188ae124403181e30d0e2c4c01a86930b7618242fa4693984e194c59e836b15711a1e3268456835f0dac59e402f88ae018c0f1868714be00bc5898d11073a2cdc54f81af0b5a2e64613831f89e22cf2017c4570d0e297c19681e3005e0c7c583821d02c20252343c02708ae078c5a885ad0beb11a42aec4f7166d115e5988457166212440f181a7038e0d1c19f834314be2c4c593855d007e347464380650b5a2ae45cc86528abb2cc40d381c7153e115c1a3833f0686297c5898b27007234743728c8908320e5c0c444ad88c6188c256445788c6078c2ae43e98c3e2ae218fc457159631b462f85ad0b6a2c9c5f285ef0f3a0c7c1d5838102c60fa222bc49100c6115c2dd85f5188623b43ce402f9636078c017821d18262c9c1e683af120d00be56c81e3005d1a0e56584570c49054e0a9814f1596003456c4681807a31ca33fc821198a206a334c73317761b02332c41f0cc9073e02f81ce8bdb00cc3eb45e980aa1eda2efc0550d2913b610885e888e311bc3b9427f88e2301a0d9c27f036511b605c85ec839f07cc0e7444d89c21a021bcc02d17e1004e645801283ef0b2440e418d8816246208cc46d086d006635b811903ee063435f81a505de00641bc84ed111d0de657b824b157507de08c86d70d7e098c33c411982320bb436b41198d6e06940fb83790bbe1a6c0c684c105f61c0c334864f1722197408c86930e1e0be4343411985520adc0d186c9089a046414445df82fa19fa1bcc18d05f6130417982f906f2177c16e870286f31a1c35586a30d42143c20983790bc107de0fb86b68cff068c4a7823a83ef07dc33f82dd05ae1abc36682c90ec519fe0c684c105f61a9417985df05521d8c36745df834a0c0c2ef85e10de21c445ca84131b8519a66e184130dd107de13582fb0cfe1a0c16e81f705f219a20fbc1a50346177c15481eb03ee063425884f51699177e2ef830291af344c1278ccc911f2bc455a824d154d18b602f8c27167a18b459646a585f21a9242fc0ad052d20ae1708d268d9f1b3c15586c88e170f5c04b46fb8df61c2a3b1c1a30ec5177e2ef8b910cba1c3a3b1c28902261132389c22f18b50c5620583148e1f344c6da8ccc8dfb107c2a2469187be1a42377c6ef0df9160638185810df9092632e85d904921512383c2ed0d7e1adc12e86788e03093c1268abc8b03153c385436386c61602140c27105010aee0ad808e82ab09e42ea815505751aee12e86ba81b7036c53046fb8aa21c0a37cc6d70ddf155438146ed8a5a152a10fc08b036e087a372c00f000a02ea371cc4103290a36160828c8dbb105405581148db7049c1ec8e108da3023c52946cb87b210da361c41d0d21116e296852b08b51b061ec80968d7310846ac46ad883e101c2a7856d8ada3312354c55311251a7e2a9804c8b2702dc324415982b2164c181454b8856152a34bc597172a36545d5853c8d2b07b4613400d813a0104006408180a23462011c05100460202348c407086d000e6ca80031a511a2e2108e13086900360068b968d0300346b1467d801a37ea09bc00d026d199e0068bcc8cbf00346cb44e1801a13822f6c00d1add16ae0068c048b3f003465844cf801a133a0a0c00d0281044600681108a5f00345e2445b801a116a00fc00d003d110e22f84431889145e6298c928a2b0e5c5c6440f8816107c3894389881e0e2222bc0e702b6) (ReplayFast.packedGroup 6 0x6c30e8b12801b003457a802500a2124c59e802314be009c6338b1b007a00b41bd8ab909ee30c43bd8b3680a3009c63c402d804e008c52f801b16260144593833d163600b470a8ae4804f008c52f800d004e2bd2028c00d15ea0144583802d15ca07ac006802314be00f41bd84f108aa2bd45838c1f15b20a54153825711cd01460118c1314bd008e0068af500362c4c0118b0700a20d0458d806315ca11d424b4051801a2bd40f6801b1626003457a805101062b2c03a80550a2e119c040408380462c1c0068af50bae0092040c4eb166d01d60068af503da2cf40288023160e003457a8055005a2b942eb8acb187a15d45cc85de80a3003457a802500a22b640118b07001a2bd402a801b162600a42eb8219159605240f680870aee15d45df8b99168e177c5a08b3d050a13ac54f831d166d01460068af500a2177c18f4051964e16dc58d800d079e2bd2011c00d15ea015400d8b13005207c402880230b8215ec2fd8d07010e2c9c0a68ad90b6e01d2028c01b162600a40068af506820d2c58d8b270b6e0d9c56c819d1571008e0118b1b001a2bd40f8805500a20d9402b40518bea008e0168ae50346003457a81f100aa006c58980290ade07346158ad904860a4c01185fd0afa014404380851596051c02380e7010216ac6cc408181be2ae2011c00d004501d65fc8b1a80af2bd459e845518f500b60ab800d80362c4c01681e1042a083c1098a5f15ca2c1c014800d06820d2c58d8b270b6e0d9c56c8ab9029a024c64b400d80ea2b2c00d8b13005a083c572846f042a297c1098b0703c206940418b1b00ae0de454f800d0aee1824059400d80362c4c014808107620032059c01b162600b41078ae5042a297c0148213160e163c2ae4083805a085452f820f15ca020c049c5770c1202ca041c01b162600b410a8a5f0052078403bc0810b7901d600d8b13005a085452f802904262c1c1078ae503c2054403b85b50af6325c55c85f500a30d04474402d81062b94028809300ea297c00d8b13005a2b2c01980df15720d9c58d834100ae19042ae408380a201d452f80df157201bc0ee407783fa31b2028c09300ea297c00d8b13005a2b2c01980b51572014403b85f10afa325c04181f906822b946338b1a80ef01d452f80b515720144049802d1596126400d8b1318322d045a38c8d06822b9458d807703b902d6049807514be006c589802d159600cc037836716360d0402b84f7166e19040ee8ae4812701d452f802d159605440a48b0717b22b6203ac02d159612646318ae500ea2a7c0498ab909ee2cdc11a801b16260d6401980b50b0616d460c81b31681024e03a8a9f00362c4c6318ae508de12640168acb04aa2cf427b8b3706b2133431885ef183217b45a0407580d23452016c0cd14be00b41d58603163601d457285d703ba2c1c037820301262ae2066c02d07560c4c31e8b270c6e0eba016c02d0bae2b9403a84ed14bd02ce00d8b1309ee2cdc0fc865a80eb006c589846f093213dc59b84f109f62cf45a284bb03f208c432d85b10c5e132c29d8c19168100b603a8ab9005a297c58380b30b962c6c101809281672c1c10180931636026e1798bbc8127006c5898341005202042ba8be518620c7a03ac02d14be2c1c00d8b1300de09540ee8b3d04062b941b384f716362cdc1a080570916196c5f3830a805b00ec3064027843600960318ae48037006c0128b3108e60124193400d95b2003455c4025803601241b78b4108be01d4059802d14be2f3c572802709ba1824312809319822cdc22e8b3d01363024012409b868e0092049cbcf15ca02cc00d836f168201d40168a5f004e137430486250b6618fc13d8381072e110c1a78b26805b033400d804900d200b45728481190208340e28113012500b60aa8b27019a02cc03a801b06de2d0422f809b073600b430486250bce20b458d402d80360dbc5a0827b09ba06b40168a9f189603ea04dc01b06de2d04059827b00ea117c0248cc1166e026c11881ac8137006c0248cc1166e0554593836f168201d430486250bce117404d40cd803631f457a801b016601d40248b27019a0d3c1a18a5f163601ac6888365166e2cf422e862317322e7415d8ad8819b02cc254801b06de2bd45a0807508be01240e78ad9019a297c03382ba819b0aa44848079044902ce03a801b06de2d0422f8b07019a2b940d18c8101660e041cb821704162c9c52f8af5069e015425785ff0c4618a43158b3d1732181c2bd861f0bd22ae454f8371001a054c1d783e2819b2c1c00d806315ea31f4066821114be009c0a5801b164e051456c8053029e32543208692828b069402480e7194a057403982a1028a007c216856106ae0e3a0a5c0cd0296055e0318af48297006c1088a5f069e052a066c0cd14be01d40aa8311164d055663e801a829731f459340cd8036059c04a40758036078403a8b0701662b9410081e914be13b457a40b38902137a03ac1e10036012410481ff03e6297c5728af50d02120464081130389012e0f082050959008e5fc8af4803716ec00d8ab900462cc4565803103f6012c03a86250c12321c1988a9f045a011429a407594be2cc40fd85f5068e09ba025cb3103f601d430486251a22012c0aa8b1a80972cdc5988371009501d60fd8c8706622a7c1168c1a80372f3c572806315ea008c59881fb1596))) (q (ReplayFast.packedGroup 6 0x81609f844483ff04fc2b241fb827e157a071cd130b4e038a0edc1db03f60be40ff87a683f707ec4f7420386ae36720fdc2ef03b507ce2a78a3683cb093c07141db9462076c0f982fb03f628d40ed81e5064607cc46882031016102c21c860f0c321794179815d1a6a1fba101ca3503b607cc46881e503f60c8c101840b0872183c5c882f31a62273a101c2dd070e0bcc4e641fb83b627ba0fcc13f05ce102c21c85910c1e184432e8b951a7e0e8c29f84ff09121194262861a83e728d446887a703e607e40fd81ff84c6262a0fdc40b12da03246ee8ce283f315544f741f38fee098c3ef41ef821a07ae06e8df083cb153c2aa89f283b728c417681da83c7245c30841db83c61e9c46881db0f4e23444c68d811722183c0ec80cd1435078e1788a3683b7076c3078b911b02262a0edc145143107662a78a3483a336445d18cc90216024e1fd80b7012603a404c41cf8b46169416a85d30489073614f8bde839714e40bd8b910cba0a642ec41a7855235f20b3c60f1a7104fe0d386d9027e059c33d41a78e0a072c17886850de604fc37f840d034d072e37f841f039604fc206830f061a33c433741cb8e0a072c37f854f05e21c320e5c6ff0db2155438241c786ee37120d9c37d0a0904fe37f813f0d3906b619b82a4827f04fc0d981ac837710842058555087106ce0d98b8b0ded06ce09f83dd0dc1044628682ab0221027604e8171109a00e400f41ad8d1e0f843704199885a0ddc20c81990316027c031413f827e1bfc382840b0a9e107c2a08539061e0c340d986a705de06b20d9c40b0a9e0c34187841f0a7206ca0d6cbeb0ab2290209fc7050e1a1bfc0d681bb05e21b62081c37f027e040c07441bb8842102c29b8555061e0c340d9c17b17d506c62058555086d061e0258186835f154c18141ad85fa1a9a0d5c337011d069e184830d1201056603e8158834b0ecc69f419b8a820a4c0cd41a38a6600320cec0fd0131059e0b386ea833714cc293800c82cf0c241868875082a176a0aec2dd0605056e2168cb282af06e425b822682a736a40a981558aaa154c51f41539b5227e42a789fa82a32dc454281f116cd053e33f8816829b2e4432e88d6829703340a4cbbb10550516209854f0f7d05061ef8cc5071219641f985dd0d2104de57c8aff067e2bea088c2dd174a288207dc0fb055e0acc4d040fb8fd20aac3fc40e7936628ac2868a3a81b710e420f842111b5033620487be804b007c08e8121016e375200cc019004902d600c845a803b006400e40b38032113204dc0190cf9026600c81368127006433340878032197a042c01909c1020e00c846c810300642d540778032167a03ac019099d018e00c814080af0064088404b803214ba00fc019003d00a617d82f703b10066025801900ea00a200cc06300ea0bec00c866d0d7619ca025c0750096015c36b407585e21604031870680af015c33c4063845a006202bc2690031015609186e280a307945af8b5303ce29ba025c6fb0dad00d6205856c805f048c6d0402d81522a82014c6f90dde1b52013cabb01b62a82012c1111791008e0e88dc68037289c693887a801b00940068b3100362c4c011834d14be0cfc58d806b069200bc5934025801a2cc400d8b1300460cfc58d802508c217e40068b3100362c4c011834d14be0cfc58d802715ca0d941a48b2700520efc56c862d005900a60068b3100362c4c011833f1636180c57a836707d1009e0148b070046006c589800d16620cfc58d8349164e0d3452f8309033600d4025816302d22b6456580e50baa09e42d685b30b1a20240be83671572009c02c8a9f0ab600e404c80ba8097008c00d8b13001a2cc419f8b1b069a297c0358d87153e009e0068b3100362c4c011833f16360d9459e8461004d00a60068b3100362c4c011834d14be0cfc58d8365167a01ac1a48b2708c205b46c38a9f193a2b94013cc6f045e16c42e68cf90b79008e0068b310046297c10380270c5615ec0258b1b003600a4589404b80362c4c0118a5f001a06ec59840298046297c0148076804b0034598848308ad008e011804b1211008e025800d1662009458d848500462bd400d8b13041a08445728b0700a2222462a868280a32b64030800d1662006c5a48b1280970034598804b03f62b92025c023005b224457a402580462bd4034800d16620094016802f83f6012c01e8ae4805b008c57a802d0136172a016c02315ea08345728211160e0094034800d1662006c5898365167a30e46018451159500960118af5001a2cc4012820d15ca00b454f83c308ad00b6593801b162600940f0802315ea08345728211160e317c56589110c0601a4016815b1b0d00b600d8b13164e08345728211160e30945a081e1001a2cc401a846118420f2c1be80270c4a18242c781b1166e09cc23b851c804f003421f8b30804b2c9c012802309662bd2012c00d1662006c5898039007600f454f8acb15ca0e143894023801a2cc40f780231636009430b8ab8804b0034598801b162611840118b1b1a1206ba011c02500462ae2012c01b16260034598846100b61a52011c06b00462b9401e800d1662121c00d8b1308c20dc459e85ff1806093402f86250c462b645df8b9903960a4c3008b2718ba069c0474023805e2c6c0068b3103d2008c3118b99038e0d941b38ab900b6015a011c00d1662) (q (ReplayFast.packedGroup 6 0x18c038807700260a862b48559048b0fb459440638026018c12282a10617335408b82bb997e3032150c5591bc22ca204ec559002624ec6f0809d0509091612280638186004c49d83d300c60a84142cce30e9902760e9809d162a1e7c3d283190f2d018e1e980c3002624ec1f683771baa0a1403185210f690a163d6869f0f1d09160098245050a01b403b428586ee0a92122c5590ad22ca2031c0130246018c122427b8f561df435687a0848b0e7c3a64227848a05420edc3ed19de0f2424d83fe83a735040e94063816e018a0a0cba7051d03ce079814080c702e403140a187fa0282025c1bb00960ffa0eac33903aa129a0ddc2a507a20f4c290869e83330ffc152417d816e03a20acc6590bba06ea090c2ab116903a609d831e8097134c36f4033816e09ea009c199009603a400980331916056407c8ce3019220444ca875905e6275207cc81107be28ba019c379084200cc21b86190bca204444989b680670f4c0198419020a045c0c48025084220444db8429066e0b5c15b8055196500ce15d881080270664025817d028e2e2c6e78159024209cc5d1810b01fe33242ac83fb07f202dc566801f009e04ec56d80e503b60f4c6718013018a2c5401980f90b161c2411341db82760f24035817082b3101c1a141218332012c0908421171628bc4db8035147d04865c58a2f07ba2832074c9fb00970664074834b0096322c5098d911916108409084370c1e0fb41854121831e0f4c1a2404b8242101420384090316062405b80eb14220ddc025833706fe0f4c3ff89ad13fe0adc16b8158824310a409083770832041408b8189004a0cdc1bf83d3009a00bc70841218852108409081db086e0a1430741db8852063c1e98d3b03b50d2e07481990696322c6c8891f094a013425f8e1119c614842698123018631241f6833706f6023c056434b8e760d2c1bb8419020a045c0c4802508520cdc1bf83d3009a3844290812319dd0dfe21482a518220f1a1a5c1210696183c214828587da34ea074c0e91716284c14240e99716284c0cc80e91b9e2e2c0a38421075615641bf83d319c610dc25f8325018e183c3088619162a2e542f280011446282c18c8a2c86ff373c0c7834583b60c2e21484211a760d141fd837f066e0c2a1c2c52109a6030c62441db8c1e036a074cb8b094a373c2ac81db1a261f44061812304060dec1e9804d097e14842698c49066e0ee400f80fd01d10dee7008b2886f3102c2048a2682430fec1bf818b031202e409043718872071c307435186320d421a4c4210b2210e46f8860f0c2218640638b950bca0002198c96312b20c2615586b28003197469f8b9108760c546e1815d09fe119469a800083b7168c5c88b950c1e03344f389e1198a26720ccc19911b6066419888b903b6322c6c683491a6618642f287c1061222d41a7c26305e6228a184c50f11b1076e45c88c703b60ace3e08893115906660cc82b2857726dc517889307be1d22159c34f06620c2415d82b286df102c20f843904c618642f283598a1e2582159c2f5059e156458487e905662662184c34f05ea0cc413982cf061209cc167855916120adc15587f2861309cc2ac851916122d0c15b8308869f27ec1a78199820a045c0408198869f0d3c15d89a0869f0cc448f89f90d5a27aa1a5c41f019a10dc4f083df0fe90d26203840911890d0e2048a14813b2e2c5098ceb027210b46e7809c86632e2c15088b911b6231c46684090f7e184430c8b950bca236416e8cc50a7a06bc456850704d60aa414888868207107c21c86190bca0b5c0d782630556258204ec1031746042c66483fb016e027400f83d300e236840264329860210e2193c13b19710c7e09a801e863b1eb4189c54f0f550c4646d854f11b10c3e3d78cc50f010c3609a80fd02e50c2e00f80b703150a16214841f1b9e2e8c07f8cc907f602dc00f813b066e0f4414282a4861314344024199822e066215dc1031b22021c040820300c50a866e7809999d604e40678099033a333a080c1390202021a14fc4210ae61ae20eec1dd04ad0a4e055810c84f702e400f423597ce11c20edc3b70199051651a8a31028a0bb43d38145046a076c177854f05e2263c43888d30d72168c2cb8d9b143908d60ed81450f4e0bc417788d1146e21bc0f5c42108161d1c69480dd0f95076e518814505de0bb411a81da828b0a4c0a2827b0f4e27bc0f5886d052e0bcc4d789cb05560a7c2a882fb14650a7e36e8a1683d7102c2aa88d10e8e07ac694886e84f71e9c4f78263107a262445084170aaa07ba0a2c7a7028a27bc134894a828b28c43d389ef11d60a4c0ed82fb04d605141918555081613a42ac88d1053e10e42aa840b0c1e18445c88b95032e0c546e180c304f6130412b8117047a320c27e429f82160b2466141458aaa0b744418913121e051430786190bca0bcc1818d3511ed0a4608582908533159c5f442959b362eec0a2429385f223aa0c1c2e103050a1629083d31a5909ee4d8850d145108361a9820c83ff07fc1064279881610e45dc860484df356412acbef19d909161048a6a846b1e9c2058b8b05e207cc468898b0d7203245c88ce30c1e041c0668a18846316546cd422f821605ca107c4ff027f136c31a820e800704fc00140f5827e03d2113c13f0ab5000609f8000841f04fc2b1420d827e15aa103c13f185d) (ReplayFast.packedGroup 6 0xf744bd41df90321ae441b4137907e1ae440f410d8002085408686190bca183c5c881df026e0bcc13e8879109e34d440f427d82ba21da09bc137107e360440f41df85f6077a10ac00105f2077a09bc8230d72210a086c00107de040e42d83dd10cd03ce20681ee81af102c206885680f70cfc58e401381ae1e3c07980d7000201ec009886505620bec2ac8b2907ca0bcc03840f381ae000403d8013117210841e9886508720ac43078611038e165c17d834a81af000407980d700f61d443a68421086e184430c85e50f561cd414c877c81e7035c000807b00260fbc30886190b2e1794086855916520f9403882f306aa098c07986a90fc1035e06b83d3000201ec009886502060a1c1cb812186e21d32081c00100f6035c08182f3026e0d540ef8263029625fa081c0d70ab2000403d801310ca0e0408184e9022a030c6f888d911b6231c14a881e822b08b412b8abb01ba037c5508a610dca34544488215047a2b9c5998d1118b62c52081c865026e040c1aa40d785ee139c1e9800100f6004c214810d0ea21d340de8df1024632cc17d85eb01ad043617d82f7026e04341c782cd16120ad415588fa821b000403d82f710ca13e409b82410146077c08a810d0241077e131883e80f701ec17e80010f1e27944fd89f9052a215203dc2fd00260be4000827d06ee10a42ac886500f60f9409c8c0f1966148419a833706ca0d9c34f8b8703be2b045b18253132909f61e982fd00260be421480010ab2219403d813919660cd419b836705ea077c14987770e0209f2149c13702060a06131899484fb1eac39a877d0cca1eb20a7c9e50156215209bc26312ad03ce4aa8875106901ee17a8071859e03ec58440138a32004c5a180710026000413e82810a322d0c15d841b0f8a0eac06d860f0c222e4432e8597172a0cc412184e9167e0a4c59483ed18fe2c7403d80c10a4203cc09b8c490552030c4798df1029d01ee2458317088218e42fd833300f60184530816315b50a4e6ff829306860f741d98339052a216a1a1c7c5119a0d245164293862e0f7414943318f8a036c3078b910a322d0c15d841b08520d541cd83af0fa2344c59481230186012e63f804a85030004198827d80021f1417e8343050209f430887be8767288c4d68db310c50d0e009851906860aec5a1434385f200041cd83ef0c22165c5ca8342873b098c4c9434386860edc4da841110ed0e6e1cd8c4c8027156417b83c3073a3784009439d80020f0c2ac833185ee0bec19882bb1c020fbc308839d172a20e45d0897286630ecc1cd83ef0c1e184430c83af17222e542f284211ab20d0c1db833087870bf42ac43b784c633144ab43b391be2ea418185e10b2e2e5419c8a03198a269a1cbc28710ca1ce43c087af071310e41bfc6110c32179414c435590ca0d540f78263114d0d561318842869727a442c8d9b13f90d1643a88c88673280442e882b13510a4e50a88cf052621aa18cc9d910a60a544ee427d84fa1e92140c597172a0c6439b87a308221dfa13ec7390f0236cc3d7423985b61cda0e4c1c904720cfc288423996320d3452b41c996162c3c1a38a54826f2c2424784ff01e62b6c32281c881e7048c0af816508762b34584827d11590366155828080a71dbc4ef826312f50096372806d00ce009a000c0250616000417b800105fa014c2738de10696004e38f8013084210dc3088b950671004e3a280130e9d02d627d8d72804b000405a842b004902d6029856900020e5c041c7ab0f421df4079872480a7014c08b809d000210ac029802586ee106420181170a820eac64581050312062c012804f06aa0cdc06c84e705ee0bec16780fb16062bec24583330bee18d426c84bb1602134427a8239016a020c1e38515026e1e2a06cc2f701b203ee1a280fb1379014e000805314260bf417d837f05ee38041cd88df071210e421088be87631f841ef89828697002c1a5439b87ba0d0e1318982856322e421084390c1e2e4435c897080a70004158805305520d0c17d8a13073e0bdc1cd83af19c603244b082ab12ad0ebe13188a2873f25c41f7839d8c1e2e4435c88b88737002c085847f18150d0e029800106860bdc1cb834581f60d121a1c343072f002c122405380020dfc02982fb05ee0fbc1c4c6190bca098c1c4438f89ce302c376852b00ea02cc25b84fc8713057419840d985ee3732029c37f0a320ac415d8389160a000427382fb1686373c5928b3b02ca05b40b584f909f60c9456b8a5d030a2cd45978b1100a6037c05b8467069a2adc06c85ff00de2bca1c4c37f057614640008387960a0bdc167437f8002002c1bcc4e70697302c376852b00ea350c05943458fe20adc4cc43438ff226844fc80f313d50aee4d089f90a1a27aa158c2fd00010a8639287590e9906be30786191a6a17940d7411185621c72009c74b0e8604443a040018002045c009809d85763352009c001002624ec358806305ea0a1c64584370c3217943c7872511261df2031c6b112760272000c063002624ec1d58de10542051c6758287050a10dc30786110c322e445ca85e50e9a1eb43e880590cba33343c780010f550ce618c87aa863f0fec634409d8f5a107c21b86190bca1e3c3d5872500ef143c3c2406380c62e2c03180c30ab2004c04e807686331df466287a080ef14645a180718f421eac286877c80c7))))) (q (q (q (ReplayFast.packedGroup 6 0x284c27c80db0482183c30880a31722165c0bf8137061a00ca009c001025e01ec036801d08520bac17782f10a9a03540358cef0a42004c1e98142802701ac214801300ce0df40ed407b800204bc00e842905d60bbc178854d0a52217c0ab818309f213ec2798c3308020d741ab823d18920a940e481b70a420f4c05d81431716284c03d804d053e25ea036c1b71ab9007600082ef013e372c03684f90039027e000812f02b604f421480e906ae060c6388ccb0146080c17782f10a9a027c1bb88650356107c21c860f0c222e4469d8597026e34a446c41ab91b60a7c4ca409f8852027c20d83c509e60d8a0c1c4fb09e60894197837282b70bac17786e70a5213ec2798225022a0cbc0398d8f1269035604781b7007208fc27a80d517fe17ac677415186fa14c20a7c37702a2019c04741438286107c2a18def0cc5050e1f7860f172219740a18025029e228c3ac896482a300fc01d83a080cf019c0358cb2829f1ee469f87e482871ae46fb804d11b5045e1f7860f0c222e442cb8117030604da0a0c3bb077217ac10f809e827b13ec6aa412f860a000208fc22311022f2a08dcab701be297208bc95700c622b208acc150dca045204fc41b013e02ea04dc09b0b2223d208acdb7028504462188d6908f504360a8822714de07d45af40ff80de019411240d5836e0882069c6e51b0d03464b281cd12b5026e14f809b111503062058409100102762f58655197a075c2518d4a81371c042c8408780c6018203dc8a9117a230c35688c080c7108433a86b880c325ec2a7897880a71f942a787e2809724342a7890a80532a0406f8ac0804b102c2048980802706ac15240018002004c00cc78f0aaa1eaa009c001002615341bc8152802f0b8c1708856802700042a6815305f60bdc009897113420bf460584e7071e14b41668029002e006448182ad137900665818ae904a62aa4218814f1521005e000854d02a60bdc1c782cd05fa10ac17d801312e222e421080c90d722e44307801706ee106408b8403013a03ec1b08aa8802f284c7008434802715541ce40018002005c3c740018002004c00c8865002e009400588bb00a610e2012c00100260bf400c82f5002e009402583ef00a718442cb805310aa27e414a89e480a721644fe83a51a51012e1e983e1010e1fe200cc0170f1e006400b80130002012c43082fb09d20cac0298b1508360dec4fd84f718fe0c6403d8b328097012c00b8e01073d012e00c80170026063c1d58e0116520fb40a38ceb0272026c1b5836715b62b3459f8b1d01ca0184245812e804b0c644ef40178002004c012801909d2005c17d82f9050e10a443082f30ea2018c06083d307ca0a14025841b0186028c11d864918fe1eb40df80e907fe06ea060cb291bc21eb406085210edd014e120823d023e13f437281dc80971d4421b86110b2e1e4c39a40258026014c00c802507ca074c58a80d108520f4c00080170ea2106c069828501861d343d68e110246012a069c3e503a62c5406880ff028e0bd4675813901a6026c0408adb159a06fc0fb80e50972195411d83671a2a359457b8b1d08d616fc00640d184e608b41d58c0b09ce0ef4295852d07822cfc58e80b315b6122c0e08061066608d45734025802e004c0298019004a0f4c000875107da018c17a8287086e18642f280d1036a0afc144839905150346068875d05721c92068c30302ba08e2012c2f7071e0092029c05301a2148400080170ea21dbc3d640d18026002c06a405380a603541bb8c0f0026044c00080170ea210a40608c230a26048c6a780d081ab006459480171bc103460de845880a7005c00c86b1165100961688b090eae04443ae40198a92004a00bc0010282004c08688650756002c2ac805304860bcc2748b3f00320f4c1f2801715b6009429083bd0d3e2c74220848b00c2341431c402588520ddc09e83d0802f009460a8143011e005c53080bb1b7100662748b2904d62cfc2148381022a046c06880d5023e32cc58e80191a6e13dc2458acd162a2ccc19e862082370d9c08a40c188520ddc1e38335023602ca029c0010282004c086800b085221941bb835500a60f4c0268521018204f41e881230d160d3a09ec429066a0d741c6886903660a3c0e080b281830004009810d0282002c1aa886500a60f4c699860f172215640268521097e0f94214837701820f440128c151b32050c0478017017614a2060c3bf06ce17ac56d8abb15ee0a6c12981df03de226a029c00b0ab20d5420f842910ca0ddc21c860f0cba0304290805318420f1c09e815b0bd62bda0adc41f0dbe10e41b3860f1576071c12988a280a70d5420f842910ca0ddc02984390c1e071c1a7400b89ce002c37682f7071e152c29580b30382144c147828b02260b420a0c013021a000417c82fd05ea05041f2815a842b098c4bf415b84c608520a0c2fd085a0ddc029808786ee044c07f8139181e021c0ad81bf09420502029c5591652219413e852100a60f841ce87b310220a543ff427d878e17ac1b2836715ee2cfc55d8253042b0e743f0836f1329043613e821505f6043420681ef052618442cb891706890a4e20681ef05b60a4c69380ab0f7e10e41f7859b119e23741fa838306b50a4e20687bf119509f610a810d081a07bc1d7421585f20bf408682db04c610344c1897f1a4e2eec21c83ef083e) (q (ReplayFast.packedGroup 6 0x25420ccc313028305044bf8141033209743cd4199805225020c1c2f111b5050e1788878828305040008143028200a4204841f087218445ca89930c0a24920a0c14105de00020a0c40903061ac414f81408307000417880290812060c14f825d1129060e01482870ece0c843d5417f905e0a544a841618f5618143b0415b91ba181444c41518ece05363d582830e69050e1788994828322fc1f087c0827b092c5574137913202c4411402f8cba2e4421485570fa234fc200802e81a337fc06841318816288a097c5530edd04862a781ea823f04240ce4117858e08ba08ac2c9052104461ea86c2820b0eac0cd401785ae005a07cc029028900c60188bf481ab153c20740af884a10ba04fc40b05ba046204dc555144501b620682db023101ae2aa899280030004035806d02a6155440788d905ee155451189d30812049434583e1141501b639d806b00021fe445c815305ee26f4092809b0d150006036809f00d602bc4bf84210002264c13c8924815f227c45388a5083e09e4000888c814f2e8427f8d2918ea02bc05384c3098e07fa04fc89d013e01ac06a841f0872183c12d814d00022252056c0ad110d0356036806b11b60a7c0148392813f1cec04f80bb853e1e3a036c0bb084201b401284390c1e2e443f08d3105ee2582036c89d00da02ec06a82f7084210e43078b911a62096c000893281ab02ec14f872481a304c43fe40bb80d6228c036806b000202e612d8894815b0b743088619172a179429e82b3034e0c0a036c2f700da027a050c4210e7610e43078b91015a18445ca80a117be26fc302892a815b1fd45ef89b880db1cec036409f80d622e2036c4210872183c5c887f917be26f2035c06b05fa054a035c06b00da1dda035c2f505fa02b42058029013e01b403585e10bc62e542ee8dc30872107c3b584c90f3d01ae12d806a815b027c014806d04b61da2050c7f50ff609e43e7409f80da1e3a04dc3e113b502361548ca081070d644c9406d805201b44ae893680df09e44fc406d80523792035c7690e32143c3b040678142062a030c0e114a500a600082ed0052000403382ef05e20a1c030831d17161d441f281210f59019e01486b100520004178831d00ce24ec17582a10f09019e177800080c300040308067074e00a4035800105de0a1c38f87a1063a01b2033c0290ad20184035831d0489018627d800100c201bc014806b05de02b46c480830e9a019c19b832f12d20242041c0290f5901be000802900d60bbc143871f0a9a1e84036cde1086e18445ca827b061d019e014871f0a9a378470884bf009a338c091838480c3019c03080950159019e0008061058a06d4175828b047a37d427a8da480c31534041802980020bb40094015901e153c40840138002004c00a82f100ce012a009c00100260c1c16581e1002a0bbc1788311113a0184043802900c500560008013060e01b41638dc1002a2cfc17582ef05462bdc126806f018604445c5875b1be2228a037cabb01ba037c5508a61198e05840b6819880db004c00082eb05de0c1c00a806d167e0a8c57b824d00de030c0468a6103da06346f8887e80df2aec06f8daa80db000400982ef045a0bfc1838015167e01b455d81e1167e374c53080e115420d9c6008b1d00de16e457b406d83c2093c06f8a61043a08445998af7090609b4329406780da019a043c9950a9e264a014c3e1005101b62a782611325019e13089948097246c2a78918807b05441e6401586d60052014ca0d0a9e282a00ac4f100020bac0148013000201ac033801506ca13bc183803d04790056033806b000200a4009836509de0c1c04e82ef09a60b1c00a818d047a026c5f081c90095019e01480131b820002030c80f0a9e2f02029c54f144500a62788053012a0d940298013000200a426982eb013a0bc4277823d179e0bbc43280150392012c04d405389e2000400982eb0052014c37282f101461724214836506be361c08f81b9179e02141be8403080a0bbc08a81c907920f4c08b80870621014e0008013060e14a410b823a805313c404f800105e20bbc0148311113a019c05c836506be025414e806d064a0fb4029806300c201f43c140678052027c00082f106be025414e806d07da0962014c09f0002004c177835f012a0a7450983ed00ce00a204fc00105de0bc4068831105d6138c21484d3017606e40da80b306ca0d7c1be829d013e0fb429083c681a3000400982ef06be0a7450983ed00ce2ca205dc4ef0479014e060806300a5027e2108a1300da018c21a80530c1e034432e854680db03e42a7880f07be28b2035c2f10001004e00982ed0001019e6c6829f0761004e000801300da01ac2a684f909f60bbc6c5806700de005201ec03d058e1db40e2807b88922eda036c0130a9a0004214806d012a0bbc175809d05e213e427d84f300f60dcc6c783ff06ae027c0338add007a07140748449088e1e6204fcba31b3e090203dccc71c2a08fa036c54d0026000417784fb00ce0054175809c80d70bbc6c24067831a23c414f8886803b04140194013800204bc177801309f213ec07f8d8a802701ec0098089000204bc036801d08520bac0338c3907ca333c00f820306ae332c0a08da680cf01ec00980890002007421482ef05e215340338c2117161484432876f0355019e097817301d6000417782f10a9a) (ReplayFast.packedGroup 6 0x14e45ca84bf009a122440787d305ce035429e88f9098a119410740b98816101c40340b198b21842039c073075102861d58533001a066c408407981621ffa028c10d18c2014201ec03d079101c613982f90017002c03b807105e20052038c00b05d601dc00081510f821fc46a88b910c1e014e20e80c10871002e0e98077011a098c3924001828a002c0298151011a01c401482f10002049c17880290842102414f80a10ed21cb43b582e902ce2e4432e81970dfa09440e580788143102414f814c80030234178802900020c7412e80a0800300a4046815100e2102414f8767011a10240a88071053e000466480a302160b1c11487ab0c0a0b9c26480ba80f30bac3b04071838e00a4178807103be02e420f80790e7a0a5444b40798506339c3a7407185e200a400082c71746042c66480a31ad601c430786110c2619745ca85890c76056c37e84d303ca01e40bb816f077e363a0efc72b04ba2052029c00b03be0bc402941278842049c050826f0639077e017808d03be07ac5d1840503d107ae43281e9853e1e6a0efc151118d071e17883108303140467440bb8cae171c6b682368017002c0a240b991ba226414188228017023400580b90aaa02ec07c8950817302e4005808d030203e4204829f1bcd0606005808d04c61e6a005c08d001600a449b80bb84ba0062005c02f01760f9405c8421030227940ef800b02ce071c4fd41df93f22154141893683b30ba42108ce31c2210dc5dd800283032e2c01740bb811a02e425280ba817305440468181005202e20e4c8b90aaa23620c0c151117102364ab806d80da264c0a888a303b210840468924813f1084673408d92fe077c13c406d80d6054445189710392264c036883f01e61dda036c06d1716260a036c06d07ba25da036c421081610dc04f8611172a0c54283808d00da20fa046c2a9196d01b6210840b086e01b4046861080070164001818083cf04b40de41df85e2021a0ecc02905e20bac0ec406b80d625c20eec3b50019076e17a81d9931614cc00689950a4e25820ebc44f18d506ae299800d0a4e26620a8c2ef02a206ac4d0415185fa05420e9c0770ff1073e1ec87f8839b27bc1eb89da82a307340d582ef0f1e27ec0e781d3005205440a981d682a30bd40a841d7881a1dba0e9c153039e107c6738936839f0bbc0e741d187aa219a0e7c85513f6074417a81cf0a66054400641cf813207dc3a941cd85de06ac0a982ef015a1fe20d8c083002906ae0d5895703561ddc17e81ab132626540d8883f1bc607440e4c0770fc106c614a897e835706c40d541c1928a0f7449e41b18362098c0e081d105fe006405687248363098c3d582ff003206c46f3825f01f21cd43ae82c919421e54308870a8363098c3d582ff0032070407c8029083a23fc0d8809f0c220aa465087348383098c6f3419187aa2852092c17b024a073c0c8824b048e17420dfc1bf14c62d640fa8b4a837f06fc0f4820114d106fe5b281e7150506860d08a308377001408e41b9885203a41e841b7910a2fa20daca3d0a6622cc00641a187b628220cfc19f034217620cdc5270fe104c621187f081370ba434b400381ca000a03bc19b015a01dc04d89e4815b020c17e802f028a02b403b83d9118e271c0988758834f102c6e1419b85e2020a056c2f70107020c20580771445020e0568077010628920aac2eb138d020e01780771432020c307865d0846271c03b802f14321b6c17a88c6815b01dc029c053144901de03b80ad005e055417e8555146a102405788d8815b02b417e80ad05f600bc0cd814507b201dc20488b90032018c4b8419b85e202b2093c8770a9e21e2056c0ad00ee0bbc0a940ad805e01dc0938311015a076451c4127862207cc056c12707b210243454083883a1b2a03bc1a7033602b420482fb005e05141ec841d086e18642f2807705ea020a056c1a7033610240b0841d07b210dc307861117222e54697890508120f6420e84370c1e2e4469780ad05f6228a03bc3d9083a10dc30c85e505ee01dc13187aa80ef098c03b41ab84c61df2056c3d9083a10dc3078b911a5e236420e83d9086e183c5c88d2f04be02b20d3c1a705fa066a0d3c1a702c2102436d88b8834f0bc40cd419d8a0e0c520cdc02f033605141ec855907d62ca20cdc19b005e05141ec8409033a1d6417788da833b0bac4ea419b85de00bc204814507b21b6c20f84370c1e1974175814082ff0bac3c24161805e05120a8c4531379050621188b4805f00bc0008029128204de134879a805f069c4f2800180020be401787c100020bec09b802f002902c63e980b10f6504de017802908421f4c13c880e805f000417d81a702a600ba053c4e51b6102864a9854f12a100be01782fb000101c6053819a805f10240a8802f0c222e540148904805f18445ca80290282069c2ac860f172210845ef86130b8a04dc014800102c20bcc0508071005e322c134832d125e0d4449641618c222e54014800105e6058209bc409026e054669c8421033904de01486110b2e05443ec813706d205fa0a8c60f172200a405f8421034e065c2ac8aa101ba05420d3c2ed0001067628084388283050451f419b8a0234e20a0c60512a5029e2108d3880271224053400180020bc40a0808700020bc40a0801300520c7412e8952833314e416f401382820664009854f04ba))) (q (ReplayFast.packedGroup 6 0x1cd40538179084619840cc82f90eed029e17a878481330f5c3ca404385fa010c3d0809904ba251204cc04305f21e8404c841f124225f413c89848133252412e8986808702fc00080a705f20544061814505de14642ac809902120614021851e8187054417a83d5083e101c21980350c1e197421189d2814f029c17782f90f2224e412e8974814f0be405340bf817e030c17789ea81870be405f894504b6260a05fc2ef017e0be46ec40c184ba24da05fc0bf05f205446d9839d1bd102fe17782f901e21cd2053c28105fe0e4a04fc423109d01b6211859d0611009e293884e80070be40a84001813e000c0008273004e054403680d711b101b613980a70003000404f8003971601c2000c273004e000405f83d7000601b406080c30e6a098c42a40c184e6009c00080bf07ae24f2001c09f04e601c45c58027000202fc43283d700da0e0420e814701821d542838003018621dc39a83a30b42354a001c951105e0ba40018ba081832e2c1eb80c10186213c41281428187040c3ca40c190ca0a7c3b340bf80e2027c5c5886504e6009c000841d086e18445ca806d057a01c404f8b8b0702051c05f87550a0e03041d187aa81831da4396866b03b102fe708812d057a1e1c060867103b1027e139802702a2000420e809f112a236413c88c6813f027c139802700020eac03680c3017e305c13188e081871294131871e817f09cc013806d013e0af46f3878e813f09cc03880c3004e000403680bf013d030e6c187c4817f0eac05f825d182d027e1398071004e01b404f800107560af4708873502460f9c08b40c19c220af40968730813f09cc0138001083a0eac0a8809f0e7e0304061409f84e6009c000806d013e036c081825b05d61e3a081c2551aa5036e20683ab017e0af43b340c384e6029e01381511129027e20680a70186027c3c240c3881a0eac0968e11013e305a053c3ab017e0af4708812d0ec1009e05380c3004e0be405040c3804e036a060cce90e99029e013810e8007193c32c8b910ae206545c8853702f6065c0cf8002805b27c409689be804f009c0388b8b0059009e4328027005a03040538b910c1e2eb2053c07105fe0b24210811308760bcc0cb8123018605cc0b780a707ca022419d814505f6156429981dd163903064328bad0c1e2e4406081451aa20bcc075c2ed137903063078b91004e01c4210802d07ca0b24089817302460652016c2f9005a030406d802d81d600b421082690f5609e43cd402d81d60bec038802d1b060bb40a68421048610dc3088b9513f627e43e484210da607e2075c17505f603ac21081c112a610dc179895105ba06bc49940eb8816101c4a3402d805a1d9c081802d0e6a1f1407582e5084210dc3088597172a0434119853e821b00b43d54103805a01e2075cde1005b00b40e08103013e0be446c889501af207c14188c6805b0bb406b8421005a09a408640d785f2035c20f80eb02320bec411411985f60602075c2fb1131035e08c8894817f049c4a5402d905e03cc49b4027804e322c0ad4027805a1eac038815b0226035c013802d0f1e0b1c1e98c570a0e0be40bb874d08421d4405f402d82b6322c038815b0226009c1e980d702ee03ac210802d058e315c283818d19ce21da0c6c40b017f2f0c1d1402d85f6156405f802d10a905de06b817585da24da0aec40b081a20c20adc02701ae05361768e00824f0f544a2402781ae009c176878e823333a440f410f85f22252013c2ed00e2009c08782fb0ab204640b68b288233042c0e1410f81d6108406b82ed021b24dc674885481d7035c06dc2f905da22e206bccd30ece09943ae407985f21d32028c3d710b5009e0388051058e0be403c83d3004e042c5d18171080a048c0de80da81832254050c2690e99009e03c83d300e2014416382a9021a1084050811302e2048c075878f01ae01c4089817102460bec2ac80bf004e030c0c940a1821a01e40388051058e0aa470087c5084234ac43e407980e2014416382a9021a01e45d1840519c6028417d8559021d028621084370c321794060815d0ebd01e6050807100a20b1c08c83e500f22ca208cc10d084201c402882c705521f1421b86190bca21f417d855919c6043e53080df0f1d04360388051058e0be428140eb85b21b8a050c07100a20b1c0a282c105f20bec22580a10a05036e3a688b904d22252050c0a1137a20944fd40a184d60282060c421023209ac6f540bb825a1b8a039c045197d014617d80db017601c40608177021e05d45308b0900a20bcc104807281770be403880c102ee042c17d80ba81b70bb42ac40bb831a036c3088597017503061e982f905f60bb417980c0817702ec47140c180e215645308b090c2a03040b7812301d607c41048af700e701cc59940eb831a3842060c42100e203ac089810f02161f1421b86110b2e030410481fd1666318457340c19206238c21e82690e6902ee4138ced0eb90286132876680e309cc00582f300e101e617d855880e301c407c807904e6002c17d80a080f301e40568273001602e617d815280f309cc176800a80e309cc00582fb036209cc00582fb005e02e403b807108fa1ffc407828319161eca038c02f00e20c8c05c8077018210dc3088597191601dc03c40b984e6002c17d807704e6002c1218071005e35fc05c87c1064605ec21b88110c22) (q (ReplayFast.packedGroup 6 0x131c05f8204804b00dc0258b8b014200543f080250db502961718539084205ec00a860f0c22197405d819f172a15142a180d50a7a149429180938976142c09f404b80960282045c0031021012e01b8b8b002a012c067801501d9012e392804b0f5501de00189fa806f005401b8077014a022c04980f71241024e08080f881170284046808b0125029603b80370f8a005415e80c101a2005406787c5057a1ae42d18597018a16a433184210a8a13540648ca9091214e45ca817b002603e429183ad07ee28b40e886f51a522e8463a80a508ca0832062c00310d633b44a48029020d030600a83d501f2004c0684077806e005403b808d0ee21de46d9872e80ef00dc033801500ee004c08740778f8a03d407c40378212005402c802f028a03a404680c1021600544128077006e0bac4b04037811a0054509810b006e25f435e896b130a056404183150b221dbc26384c30a12122409f4037811a14e4210817b002a03141ba83d501ae2fac6718e11009a12fc4b984bd02521494291803681d300bc07481448217284c0018015021602344cb80d7130d042e0018015019e064415e4109805e0514084810b0219043e0178145002a016400587230e36035c393410d802a02343b880d70ef1042e017871f002a305c4194109805e051438f8003002a03c43d287af01ae04441ea87810c2238440858b95025a1e24175828d033a1e42081c01500b202343ed814b0f610406046883f0116260a07ac01517da20ca078c01500b2000c40187e5019e1ca2074c015019e03240808a1319c5031e00188da818b14e4210817b002a101c1ea8375009a338c25f8beb0a4a031407840c18fba035c3f140bf8b2e0b8409988f901e9024e04680151082035c41d406b853a0512033c0030f5900de06280c7002a033430884090a7205ec16b881311f2037406f8bd30c6607ec103822b063606a416a8275006d00ae4ca800380ce000c17d8067011a00ac131874d05ee01ac20580930133005400080f90f0a04b404c8e1080d7019c04687ab11b200540678a228057019c04682f100d61e3c01588b8814300bc0a2409385f6019c04680a104c6024a057c0150efe03cc42440a185e2019c4d0409380ce1df2045c01507aa028200cc0150032004a043c02f028a1074432801510aa1e3c05f89e4805f005401780290025019e00a805900ce1c9417887f904c60bec3f0406785f6019a040c2f3109d019e033808b0032021c040801500ce00a40a2841d0816024c131883f006a25fa049c08100ce00a40a28015083a102c1c487348117021c00a808100ce00a40a280d701162e2c4c182630f41022e043808b04c6024a045c08b0101024e00a88a301e620fa045c0150e9a022c3bb4087802a020417880670052051406b89eb010e2e2c42a4087802a0bc40408067005205143c7841d081600d44f2408180d61eac13182fb132501ae17889f880cf005400982f10ff21c9413487d280c703e4009404b881602ba016c85110562722015c40b002a0a7a00cc02b01fa047c00c800f006500ae6e781850126062200cc10901fa047c0408066802b00640a982ed0032054c00c808700560064037854d1b820052015c02b00320984025402b863a006617882fd003215340e482fb18160bdc035852104c600ac01480c0805705140e6806307e2102c016802a803f03a4668801e80a7203c1bf805281db01643ff40db80b21f02056c2750a720922045c40b0a6e10840bd82d71be210e412386110c320b545ca85e5144209dc18140838aaa069a03bc22d01b5002e139800a80df051c0414059828e02b2021c14700ed00d66728d9a802701bc17880db008600d45c5889502ba250408184210872183c3088b910cba165c5ca808b105e1ad44a98d950b22344c3e88d3f01da0164009410392a2036e06d8103021a0a0c2108ce70f35043606d84210206339c3d541038206102c06d806f006a2e2c39a86990186050a081c035171621da06dc0351716010c06d82f100dd036e46d841f0e9a339c40f4035806a251406d8421080e00d400089510652249a050c2e10141036e0218895006b01bc178803501b6040c37a8a2d145e102c0614103806a010c46640f78842339c43340db8f4200d60218035117e282c210827913fd00d606d806f080e00041ee80f700c6101c2108103006a0bb44c94103936a1b1c06182f1136d03de00083dd00de010c46c88ad006a107c0c140db808600043a6877d084233cc01a87aa81630cdc0dc40a1880e03dc21080b1086d01be05089370142010c45c80db084201ba06dc0a113c9030e210829f03f1028605089410186028406d810308121d9c499829f05e62492081c409084234ac18440db8142022a061c0c3014302842108137081209a469580da82030f5450840f1897a136c1a9863881b700043be83090f0a0bcc6f440d786020442067c409053d028602180a0814f19842d18611014e10da061c043112902ee5c8865d014f06943e8408b8002249a02bc2ab0175010e17e802785de010c013814507ca0ddc09c81ad000233ac067805705ea05c40b9810101160b32013c0271716010a013c0a7004e107400080c3124e1d9c0a5894081871034000876b128624a405fc1490871029e4178027814e107467380bf05ea0eac01381a2817f029c20e8ce710f1029e3b387ad0006) (ReplayFast.packedGroup 6 0xfec0c4816b02d20c1c00080b5122901b6012814500462e2c28c82cb0112055c0d980b3010a12d40ea406785e2008a031cdcf031206140be831e80572cbc5798b11164a347c59d40238002014c2ac8153005600940a2859305e613a4648830b01ce14645b982cd1ac2008c00f405385f600ae00a80278056000a012c035000200941d58053004d016600081b480a70bac012402980022452012c02901720092025c00113a100960008053009600a41d582fb0ab214cc0128b891716146202bc2f702a5014e5c580e680a309a4026c0011299012e17980288087000446a4037805e00d600082970f5100be00089b2805300a4016c015005700046bb4029800600041d582eb004f0bc40da4025800222da00dc001132100660008a2a802b00043d44013800228f2005c0011475000e4fa800180160be400980710032005400080030036012c0128027122e19840a04027805a009600a8013000201c4013804b0036102c0018019104a029c48b884e8037000c00980710032006c02b840d002601c400c801500160bb441282f3137a03cc04c401b8006009c4108015002601c400c88250016009c0404003802601c4028801b00260054005800105da009c0018739104621640ac80830982352413588288037009400a800b05da000c3d788dd01e627f2009c043006a00ac01b841f0052004c00d8015005d00d6009801b000601bc3f540298026006c07c802b0052019c02983d70fcd00a600d89b48027006c001801500260064014804d006a0144015404d8056013402c8037052a006c0058015133a03cc17c88aa80b3006c013800b134602bc17c88ae80a703e41ec8066809b009c001801b001600543c0884b134a03cc17c88b0806f006c3be403585d606aa017cce70f9900ae01388470037006c0178035005600da01ac027009900be0178015002600d4028801900a6245c330842302fe052c0aa4053802a288c0a587aa80a3009c00c8865083a00540098003147e245c3374035804e0064432841d002a000c43c84390c1e197421182eb109d00be00d8051006a028400a83d900a6073a015c01500b200bc01588fe806b014400d803500320054013800b010e018c0a580f305f2231a031c41d001600543cd8167017601e201ac02700061eb401a8a3e80a3006c0138051009b01340b040518036009c0288018809b0f643d940378006190a016c027103d006e00a804b003600b420f8037081a10dc30885970e66013403380630e49013620f8015081a10dc307865d0e4e1fcc674842301f21f5201bc04b003600da016c04b00360134012401b804e0054009801900da025c30786110cba165c00d842300ce00b43c3401b80da005400c80970c22165c1708013004e000c033801b0f5d01b600c841d002a009c012806d0032009c082885080db102c21b860f0cba027a033c01501f2078c04b406399d21f4a026c0150d8a022a01bc02700861eca012c025004f000c037803700e21fa4026802700c6102c16b804b006e002c1218015005e051403686890fda033436f812f0c2214942918b950a7a024c29f4063802a009c026804b006e1fcc0368160804f019c205804d083e00dc0138015087201dc07c806280ef183c32e804b009a00dc00a813080c7018c177840b002a1f4c34680c30f81019e01b880e80c700dc3fc404d811600de01b804d00160be400c80578096041445a404d806e002c17c80c6806f009c44e804d0096006401b80a7172a005441280130016090c4e389d3019a2884052850704d6266408a88fa809b012c01b8019002a2094075800a80970bcc0054037801600540098019006e0bcc02581e7000600544eb899b05ba056429f84c104d6352447e404b801600dc1798019083a000c00a82d700ae275201bc00b05e6006400582ed000600540f389c0804f1c94005801505f200643a68067104a0bcc3c24019802a018a005c00300de00640058003002a00dc07c802f004e1f7a01bc3ab0032002c00181da8033000c03780188057052c3ff4019806e006401582630016021c0a8402b80320054015800b02a21d443c7841f0e6a10e40bc82d70c1e184430c85970bca04cc05683028033002c177800b0032012c13187f88097002c00c8724805700ac01bc2ef001500ae0158076806b0054001802f028a10742058a25006a21e2015c26300cd009600188788017009445180250056002c01b881f009a012c001806f0e2d0136001806f0f85012e00a80590f7a052c3dd402b806e0094025802b002a004c07c841d081600544638035103d012e01288d8806f009401b801501b500de01b802b004a2e2c46c8015002600a407c840b002a1cfc131804d1172149c17588b4806f0094063402b8e9a0096012802b006e012c0508103011a000c00a88430cd21f92025c0c1006f1ddc012802b006e03c405f80a1002a1d441c086db0e2a012c39040bf800601bc393402b8842005400980f9017e023401589930816029421c40bf817e030600a8025019e03045118015019e048443140c1802a033c0018a24817f1ddc012803700ce02fc3d540a788420054053404b85d214e4210817b002a059c0cf804a817f1d4400a801301f2051c1c087350cee1e6c025c2e90a7210840bd801502ce2e4432e80bb0fa2344c2a28543012e03540ec812b0196135c26a85230c22)))) (q (q (ReplayFast.packedGroup 5 0x37c01a8023005601c41b385291562007c5558c331912111c1f286e5067501c6014802b00a201dc01e821306ce13c4447807e807b055c529803d01be2aa46198af9012236fa015c029005601dc038402b87ca01dc01a816d005501c60b68169158a058c56780e5006a02240a38145014200341da809f0c0612741538ae91606016414d824d05f601c2050c3e70702078460e8afb01422bfc10d8adf006209fc58240a181062be43288b0500622f3c56f409f82da01dc57d409d85f202740078026813b0be4043409b81362c3c0488b188137024c00f8b0a81332a540498a98805300a400a826b04ce0134001407f84ae006a031c07f00fa018a04bc51914b902360a981b717d2009429085e106ee0c7c046401f869a007a03fc07f003d024e1a3801e81230d0400f4083867e007a02dc05b0105023620b809a802300440dd407d80fa007a045c075005d01ce5c98bd4801300242cc406d87d6000457e404d809a003e00a800f00c30bb400d400f85de0bc4007800b0026010c1188072801f005403a800f0065005e00b806d05b60182028c0510005021e00d825d0099021605585ce81071234623408182a636ea037c21500dd00b6177800305f200b2012c153004901ee1778042804b1564012407780f600d403b407b8006005413182f3003500de00182b7006d000600081a080f3000407340778002324203ac001052d01ce0008a1e80e300044af406f8002278a036c001133d019e000880c80c700043e3406180022112027c00113ed00f60308a90806700044394025800214640738b428047003c0128145007a013c000851901ce008c019402b800200aa027cc0d19ae01cc66a403d801e1564011c2fb004500ce0a98b42805714640738b048047008c0008922804700043c6876504b61dd200fc0011411003e01182ed0002008c6e78025028a2e2c0078063003e019c192851901ce0bac5d9807b038a00ac0128145012200cc07e813502e100ae24a813b009e0bac2148337007a138c0154033806608ea031c001001e008c6e78b8b003e0bc4175851901ce128c03d81c5092a018c0b681bf1229018e00084b11229007e01281450046373c6e08063003e02dc27c824080c70004007802317160bc4175851b1b820b2c01281450112039c00a84f309f6018c07f8cd880c70d8408d400f8046373c012814517161464007806301fa01b4037803308f501be007802519560512036c025028a018c07e81b3064e00cc0c5824107f60fe403a8335078d003e0078b8b0a3200940a284291b9e007c0d980b7030a062c120815f07f636f403a400f804600940a28dcf00da003c175809d0162) (q (ReplayFast.packedGroup 4 0x540c780030046374c012801b01922a1c03780ab1baa00ca012c013002a019c03e80190051008e009801500ce01f400c8023004a00a6051801b0192098c071804e804b37540014023806a019c00a8033002e292c0048a43015601ba009c2ed006a006417980fb002500661788052800700d4012800b006a0bc417b802900ce008c019802f0006006406c804a805301e428c8037028e0e1a013c015012a018c5294017802e00ca00fc24b0035005e077808a80270b3c040400f801e0184006400f84ba0134006c027006a008c006809d001e002c17d8077006a005c02c8153000600cc0218013084e0154046400f80ee00a417d82c301010036006800f05da021a006c051005200d401181e1005601dc01e82c302ca007c526800d14ae01c452d803114a2017c243804507ca01fc52e845f0006098c323407f87220e2c0eb836d06761b94294404580f2025a018c6030bd60f9417d8024801b0594526816b1496039401a81e1028e003452d808314aa01141058a4f00623224313823e80630e041ca803114b9011652d808314aa2f3c111400d81ca0784109821914a2293c2df800d04fe297403f8078803f00a401580350046014403b803d01c2037c00f8045043213dc11e407f870200c2022c09900fe026c02285f280ff2ab40498ab0803f) (ReplayFast.packedGroup 3 0x2453080190ab1002600c8152800b003403a8067002e00140088013001e0024294400f801a01d40028067005a005c0078011023a0b3c1798dca80270034033801700ea0014039801180fa292c6d68aa301ba034c545400580060e040068067006601d400782d30022008400281e1002e01f45258217043a361c01f8ac315922a2c5638463010a326a008c02103c2010401d8049008e01f45218a55149e02ac054846f0b9e346a007c00d00ce005c03b8ac5001e00ec03e8a52801f003403a807700ce005c562801100fa1b42005c015001e008c1758035005e004c00d800b05c614dc033804b04e20abc09240238026))) (q (ReplayFast.packedGroup 2 0x2bdc14e835700260194179801f1575004e0c38039003a02f2008c00d00ce01dc03680090006001420c800d002210a40a7401180ee003c0f08009000a003400183ab083201ac63f835706be0d8457d8b031552122c02e83330bfa170c02d8ae900d2361c0c3400f80ee003403a82d3004d0026006806700fa) (q (ReplayFast.packedGroup 1 0x3404740018026003c00480110422003403a82cf00ce0194179800107d62bb409e801a8027003c00480110422003403a82cf0006001417b855900ae) (ReplayFast.packedGroup 0 0x15001601ec00480050006000400680070072061a006c0010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21023 : (runProg 6 (evenMask 217) (s21023,get4 s21023 0) p21023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h80 h88 h95 h103 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s21023 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5027 u102 102) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1005,(R (R (R Z5759 u100 100) u102 102) u126 126),Z1005,Z1005⟩,(R u109 Z2322 109),Z3668⟩,⟨⟨Z162,Z5197,Z162,Z162⟩,⟨Z1330,Z6868,Z1330,Z1330⟩,(R u113 Z2558 113),(R (R Z4044 u72 72) u126 126)⟩,⟨⟨Z489,(R Z5364 u102 102),Z489,Z489⟩,⟨(R u24 Z1624 24),(R (R Z7439 u16 16) u80 80),(R u24 Z1624 24),(R u24 Z1624 24)⟩,(R u113 Z2921 113),(R (R (R Z4700 u60 60) u112 112) u124 124)⟩,⟨⟨(R Z694 u16 16),(R (R Z5557 u102 102) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z2136,Z7781,Z2136,Z2136⟩,Z3375,(R Z4837 u72 72)⟩⟩,⟨⟨⟨Z35,(R Z5071 u126 126),Z35,Z35⟩,⟨(R Z1037 u88 88),(R (R Z5810 u102 102) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u45 Z2386 45),Z3774⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z5229,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1394,(R (R Z6945 u16 16) u80 80),Z1394,Z1394⟩,(R u113 Z2615 113),Z4206⟩,⟨⟨Z509,Z5424,Z509,Z509⟩,⟨Z1737,(R (R Z7469 u16 16) u80 80),Z1737,Z1737⟩,Z2999,(R (R Z4742 u72 72) u102 102)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5605 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2184,Z3460,(R (R (R Z4886 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5113 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R Z6345 u16 16) u80 80),(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,(R u49 Z2495 49),Z3852⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z5275 u100 100) u126 126),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1442,Z7157,Z1442,Z1442⟩,Z2734,(R (R Z4412 u60 60) u124 124)⟩,⟨⟨Z556,(R (R (R Z5478 u60 60) u102 102) u124 124),Z556,Z556⟩,⟨Z1822,(R (R Z7486 u16 16) u80 80),Z1822,Z1822⟩,Z3211,(R Z4771 u72 72)⟩,⟨⟨Z927,Z5662,Z927,Z927⟩,Z2225,Z3505,(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5160 u102 102) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1207 24),(R (R Z6792 u16 16) u80 80),(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u49 Z2525 49),Z3882⟩,⟨⟨(R u24 Z365 24),Z5316,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1506 29),(R (R Z7404 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u120 (R u103 Z2816 103) 120),(R (R (R Z4579 u60 60) u100 100) u124 124)⟩,⟨⟨Z599,(R (R Z5529 u60 60) u124 124),Z599,Z599⟩,⟨(R u104 (R u103 Z2007 103) 104),Z7612,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3320,(R Z4801 u72 72)⟩,⟨⟨Z989,(R Z5718 u102 102),Z989,Z989⟩,Z2260,Z3615,(R (R Z4976 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5044 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),Z1009,Z1009⟩,(R u45 Z2331 45),Z3729⟩,⟨⟨Z175,(R Z5206 u126 126),Z175,Z175⟩,⟨(R (R Z1354 u89 89) u94 94),Z6894,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,(R u49 Z2586 49),Z4073⟩,⟨⟨Z496,(R (R (R Z5379 u60 60) u100 100) u124 124),Z496,Z496⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7443 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2953,(R (R Z4725 u60 60) u124 124)⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R Z5572 u112 112),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨Z2159,Z7852,Z2159,Z2159⟩,Z3395,(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5087,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3797⟩,⟨⟨Z261,(R Z5237 u100 100),Z261,Z261⟩,⟨Z1413,(R (R Z7071 u16 16) u80 80),Z1413,Z1413⟩,Z2628,(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z525,Z5442,Z525,Z525⟩,⟨(R Z1762 u100 100),(R (R Z7473 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z3023 u60 60),(R Z4750 u72 72)⟩,⟨⟨Z903,(R (R Z5615 u100 100) u126 126),Z903,Z903⟩,Z2188,Z3465,(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5125 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1152 24),Z6741,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R u113 Z2508 113),Z3861⟩,⟨⟨Z308,(R (R Z5283 u102 102) u126 126),Z308,Z308⟩,⟨Z1453,(R (R Z7196 u16 16) u80 80),Z1453,Z1453⟩,Z2754,(R (R Z4458 u60 60) u124 124)⟩,⟨⟨Z567,Z5493,Z567,Z567⟩,⟨Z1832,Z7495,Z1832,Z1832⟩,(R u95 Z3244 95),(R (R Z4775 u72 72) u102 102)⟩,⟨⟨Z957,(R (R Z5678 u102 102) u126 126),Z957,Z957⟩,Z2237,Z3545,(R (R Z4949 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5176 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1215 24),Z6815,(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u49 Z2529 49),(R Z3982 u72 72)⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5329,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u29 Z1510 29),(R (R Z7412 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u120 (R u103 Z2823 103) 120),(R (R (R Z4610 u60 60) u102 102) u124 124)⟩,⟨⟨Z606,(R Z5533 u102 102),Z606,Z606⟩,⟨(R u104 (R u103 Z2012 103) 104),Z7690,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,Z3328,(R (R Z4811 u72 72) u126 126)⟩,⟨⟨Z993,(R Z5724 u102 102),Z993,Z993⟩,(R (R Z2292 u100 100) u124 124),Z3633,(R (R Z4988 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5055 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R (R Z5799 u60 60) u102 102) u124 124),Z1023,Z1023⟩,(R u45 Z2336 45),Z3759⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z5212 u100 100),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1359 u94 94),(R (R Z6935 u16 16) u80 80),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u49 Z2591 49),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨Z500,(R (R Z5385 u102 102) u112 112),Z500,Z500⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7450 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2982,(R Z4730 u126 126)⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R (R (R Z5578 u60 60) u112 112) u124 124),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,Z2174,Z3430,(R Z4858 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5100 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1108 24),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u109 (R u103 Z2423 103) 109),Z3816⟩,⟨⟨Z267,Z5246,Z267,Z267⟩,⟨Z1418,(R (R Z7076 u16 16) u80 80),Z1418,Z1418⟩,(R (R Z2653 u56 56) u60 60),Z4314⟩,⟨⟨Z536,(R Z5449 u112 112),Z536,Z536⟩,⟨Z1789,(R (R Z7477 u16 16) u80 80),Z1789,Z1789⟩,(R Z3047 u124 124),(R Z4756 u72 72)⟩,⟨⟨Z907,(R (R Z5640 u60 60) u124 124),Z907,Z907⟩,Z2198,Z3491,Z4907⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5136 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1164,(R (R Z6780 u16 16) u80 80),Z1164,Z1164⟩,(R u113 Z2513 113),Z3874⟩,⟨⟨(R u103 Z342 103),(R (R Z5300 u60 60) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1464 u124 124),(R (R Z7297 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u120 Z2773 120),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨Z579,(R (R (R Z5506 u60 60) u124 124) u126 126),Z579,Z579⟩,⟨(R Z1840 u40 40),Z7516,(R Z1840 u40 40),(R Z1840 u40 40)⟩,Z3268,(R Z4783 u72 72)⟩,⟨⟨Z968,(R (R (R Z5699 u60 60) u112 112) u124 124),Z968,Z968⟩,Z2241,Z3574,(R Z4961 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5182,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z6839,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2550 113),(R Z4001 u72 72)⟩,⟨⟨Z472,(R (R Z5337 u60 60) u124 124),Z472,Z472⟩,⟨(R u95 (R u93 Z1583 93) 95),(R (R Z7419 u16 16) u80 80),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,(R u120 (R u104 Z2872 104) 120),(R Z4618 u102 102)⟩,⟨⟨(R Z613 u80 80),(R (R Z5539 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u103 Z2022 103),Z7722,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3337,(R Z4819 u72 72)⟩,⟨⟨Z997,(R Z5741 u126 126),Z997,Z997⟩,(R u45 Z2298 45),Z3641,(R (R Z4999 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5061,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1030,Z1030⟩,(R u109 Z2362 109),Z3764⟩,⟨⟨Z194,Z5221,Z194,Z194⟩,⟨Z1376,(R (R Z6940 u16 16) u80 80),Z1376,Z1376⟩,(R u113 Z2605 113),(R (R Z4177 u60 60) u124 124)⟩,⟨⟨Z504,(R (R (R Z5415 u60 60) u124 124) u126 126),Z504,Z504⟩,⟨Z1723,(R (R Z7455 u16 16) u80 80),Z1723,Z1723⟩,(R (R Z2995 u124 124) u126 126),(R Z4736 u72 72)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5595 u60 60) u124 124),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z2178,Z3454,(R (R Z4869 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,(R Z5862 u126 126),Z1140,Z1140⟩,(R (R Z2459 u16 16) u40 40),Z3824⟩,⟨⟨Z290,(R (R Z5265 u60 60) u124 124),Z290,Z290⟩,⟨Z1430,(R (R Z7080 u16 16) u80 80),Z1430,Z1430⟩,(R (R Z2678 u100 100) u124 124),(R (R Z4360 u60 60) u124 124)⟩,⟨⟨Z545,Z5463,Z545,Z545⟩,⟨Z1811,(R (R Z7482 u16 16) u80 80),Z1811,Z1811⟩,(R u45 (R u29 Z3121 29) 45),(R Z4767 u72 72)⟩,⟨⟨Z922,(R Z5654 u102 102),Z922,Z922⟩,Z2217,Z3498,Z4923⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5147,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1202 24),(R (R Z6786 u16 16) u80 80),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u113 Z2519 113),Z3878⟩,⟨⟨(R Z347 u72 72),(R (R (R Z5310 u60 60) u124 124) u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1502 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2808 u39 39) u56 56),(R (R Z4543 u60 60) u124 124)⟩,⟨⟨(R Z591 u16 16),(R Z5519 u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1943,Z7554,Z1943,Z1943⟩,(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R Z4789 u72 72) u100 100)⟩,⟨⟨Z984,(R (R Z5708 u100 100) u102 102),Z984,Z984⟩,Z2249,Z3589,Z4968⟩⟩,⟨⟨⟨Z141,(R (R Z5191 u60 60) u124 124),Z141,Z141⟩,⟨Z1321,Z6849,Z1321,Z1321⟩,(R u113 Z2554 113),(R (R (R Z4038 u60 60) u72 72) u124 124)⟩,⟨⟨Z480,(R Z5358 u112 112),Z480,Z480⟩,⟨(R u95 (R u93 Z1593 93) 95),(R (R Z7434 u16 16) u80 80),(R u95 (R u93 Z1593 93) 95),(R u95 (R u93 Z1593 93) 95)⟩,(R u120 (R u104 Z2880 104) 120),(R (R Z4664 u60 60) u124 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5549 u100 100) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u109 Z2115 109),Z7740,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3353,(R (R Z4824 u72 72) u126 126)⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u109 Z2313 109),Z3647,(R (R Z5009 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5028 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1006 24),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3675⟩,⟨⟨Z163,Z5202,Z163,Z163⟩,⟨Z1347,Z6871,Z1347,Z1347⟩,(R u49 Z2576 49),(R Z4046 u72 72)⟩,⟨⟨Z491,(R (R Z5370 u60 60) u124 124),Z491,Z491⟩,⟨(R (R Z1629 u16 16) u31 31),(R (R Z7440 u16 16) u80 80),(R (R Z1629 u16 16) u31 31),(R (R Z1629 u16 16) u31 31)⟩,(R u113 Z2927 113),(R (R (R Z4722 u60 60) u124 124) u126 126)⟩,⟨⟨(R Z695 u16 16),(R (R Z5569 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2150,Z7823,Z2150,Z2150⟩,Z3378,(R Z4838 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5072,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1038 u88 88),(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u45 Z2394 45),Z3793⟩,⟨⟨Z247,(R (R Z5232 u60 60) u124 124),Z247,Z247⟩,⟨Z1395,(R (R Z7038 u16 16) u80 80),Z1395,Z1395⟩,(R u113 Z2616 113),(R Z4218 u102 102)⟩,⟨⟨Z512,(R Z5426 u112 112),Z512,Z512⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z7470 u16 16) u80 80),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z3011,(R Z4744 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5606 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2185,Z3462,(R (R Z4887 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5114,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,(R (R Z6716 u16 16) u80 80),Z1148,Z1148⟩,(R u49 Z2496 49),Z3854⟩,⟨⟨Z300,(R Z5276 u100 100),Z300,Z300⟩,⟨Z1447,(R (R Z7188 u16 16) u80 80),Z1447,Z1447⟩,Z2742,(R Z4416 u126 126)⟩,⟨⟨Z559,(R Z5480 u102 102),Z559,Z559⟩,⟨Z1826,(R (R Z7487 u16 16) u80 80),Z1826,Z1826⟩,(R Z3234 u31 31),(R Z4772 u72 72)⟩,⟨⟨Z932,(R (R (R Z5669 u60 60) u100 100) u124 124),Z932,Z932⟩,Z2230,Z3506,Z4936⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1209 24),Z6803,(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u49 Z2526 49),Z3885⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5324 u60 60) u124 124),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u29 Z1507 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u120 (R u103 Z2819 103) 120),(R (R (R Z4580 u60 60) u100 100) u124 124)⟩,⟨⟨Z600,(R Z5530 u126 126),Z600,Z600⟩,⟨(R u104 (R u103 Z2008 103) 104),Z7617,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z3323,(R Z4806 u72 72)⟩,⟨⟨(R u24 Z990 24),(R (R Z5720 u102 102) u112 112),(R u24 Z990 24),(R u24 Z990 24)⟩,(R Z2266 u60 60),Z3618,(R Z4977 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5046,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1017,(R (R (R (R Z5786 u60 60) u100 100) u124 124) u126 126),Z1017,Z1017⟩,(R u45 Z2332 45),Z3735⟩,⟨⟨Z181,Z5207,Z181,Z181⟩,⟨(R (R Z1355 u89 89) u94 94),(R (R Z6902 u16 16) u80 80),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R u49 Z2587 49),(R Z4104 u112 112)⟩,⟨⟨Z497,(R (R Z5380 u100 100) u126 126),Z497,Z497⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7444 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2964,(R (R Z4726 u60 60) u124 124)⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R (R Z5574 u60 60) u124 124),(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,Z2165,Z3412,(R (R Z4849 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5088,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1065,(R (R (R Z5844 u60 60) u112 112) u124 124),Z1065,Z1065⟩,(R u109 Z2420 109),Z3799⟩,⟨⟨Z262,(R Z5238 u102 102),Z262,Z262⟩,⟨Z1414,(R (R Z7072 u16 16) u80 80),Z1414,Z1414⟩,(R (R Z2650 u56 56) u60 60),(R Z4246 u126 126)⟩,⟨⟨Z530,Z5443,Z530,Z530⟩,⟨(R Z1763 u102 102),(R (R Z7474 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z3037,(R Z4751 u72 72)⟩,⟨⟨Z904,(R Z5616 u100 100),Z904,Z904⟩,Z2189,Z3467,(R (R (R (R Z4901 u60 60) u72 72) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5126,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1154 24),(R (R Z6749 u16 16) u80 80),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u113 Z2509 113),Z3866⟩,⟨⟨Z314,(R Z5284 u102 102),Z314,Z314⟩,⟨Z1456,(R (R Z7200 u16 16) u80 80),Z1456,Z1456⟩,(R Z2756 u56 56),(R (R Z4460 u60 60) u124 124)⟩,⟨⟨Z568,(R (R Z5496 u60 60) u124 124),Z568,Z568⟩,⟨Z1833,Z7498,Z1833,Z1833⟩,(R Z3258 u125 125),(R Z4777 u72 72)⟩,⟨⟨Z958,(R Z5693 u112 112),Z958,Z958⟩,Z2238,Z3546,Z4952⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5177,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1218 24),Z6817,(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u49 Z2530 49),(R Z3989 u72 72)⟩,⟨⟨Z459,(R Z5330 u100 100),Z459,Z459⟩,⟨(R u95 (R u93 Z1580 93) 95),(R (R Z7413 u16 16) u80 80),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,(R u120 Z2867 120),(R (R (R Z4611 u60 60) u102 102) u124 124)⟩,⟨⟨Z607,Z5535,Z607,Z607⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7712,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3330,(R Z4812 u72 72)⟩,⟨⟨(R u24 Z994 24),(R (R Z5735 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3635,Z4990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5057,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1024,(R (R Z5800 u102 102) u126 126),Z1024,Z1024⟩,(R u45 Z2337 45),Z3761⟩,⟨⟨(R Z191 u100 100),(R Z5213 u102 102),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1360,(R (R Z6936 u16 16) u80 80),Z1360,Z1360⟩,(R u113 Z2602 113),Z4118⟩,⟨⟨Z501,Z5407,Z501,Z501⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7451 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2992,(R Z4732 u126 126)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5584 u60 60) u124 124) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2175,Z3437,(R (R Z4861 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5101,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1111 24),(R Z5856 u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R Z2456 u40 40),Z3820⟩,⟨⟨Z268,(R Z5253 u112 112),Z268,Z268⟩,⟨Z1419,(R (R Z7077 u16 16) u80 80),Z1419,Z1419⟩,(R (R Z2654 u56 56) u60 60),Z4320⟩,⟨⟨Z539,(R (R Z5451 u60 60) u124 124),Z539,Z539⟩,⟨(R Z1791 u39 39),(R (R Z7478 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R Z3048 u124 124),(R Z4761 u72 72)⟩,⟨⟨Z908,(R (R (R Z5644 u60 60) u112 112) u124 124),Z908,Z908⟩,Z2199,Z3493,(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5138 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,(R (R Z6782 u16 16) u80 80),Z1167,Z1167⟩,(R u113 Z2514 113),Z3875⟩,⟨⟨(R u103 Z344 103),Z5302,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1465 u124 124),(R (R Z7298 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,Z2787,(R Z4517 u102 102)⟩,⟨⟨Z580,(R (R Z5507 u60 60) u124 124),Z580,Z580⟩,⟨(R Z1894 u39 39),Z7521,(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z3274,(R Z4784 u72 72)⟩,⟨⟨Z969,(R (R (R Z5705 u60 60) u124 124) u126 126),Z969,Z969⟩,Z2242,Z3575,(R (R Z4963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5184 u60 60) u112 112) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,Z6841,Z1307,Z1307⟩,(R u113 Z2551 113),(R Z4006 u72 72)⟩,⟨⟨Z475,(R Z5338 u126 126),Z475,Z475⟩,⟨(R u95 (R u93 Z1590 93) 95),(R (R Z7420 u16 16) u80 80),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,(R u120 (R u104 Z2874 104) 120),(R Z4619 u102 102)⟩,⟨⟨(R Z614 u80 80),(R Z5540 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u103 Z2029 103),Z7731,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3339,(R Z4820 u72 72)⟩,⟨⟨Z998,Z5742,Z998,Z998⟩,(R u45 Z2302 45),Z3642,(R Z5000 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5066,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,(R (R Z5805 u102 102) u126 126),Z1031,Z1031⟩,(R (R (R Z2381 u102 102) u112 112) u126 126),Z3767⟩,⟨⟨(R u1 Z195 1),Z5223,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,(R (R Z6941 u16 16) u80 80),Z1380,Z1380⟩,(R u113 Z2612 113),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z505,(R (R Z5416 u60 60) u124 124),Z505,Z505⟩,⟨Z1731,(R (R Z7459 u16 16) u80 80),Z1731,Z1731⟩,(R Z2996 u124 124),(R Z4738 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5597,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2180,Z3455,(R (R (R (R Z4873 u60 60) u72 72) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5108,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R (R Z5866 u60 60) u112 112) u124 124) u126 126),(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,(R (R Z2460 u16 16) u40 40),Z3825⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5267,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1437 u60 60),(R (R Z7081 u16 16) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u49 Z2682 49),Z4378⟩,⟨⟨Z547,(R (R Z5464 u100 100) u102 102),Z547,Z547⟩,⟨(R Z1815 u100 100),(R (R Z7483 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3169,(R Z4768 u72 72)⟩,⟨⟨Z923,(R Z5658 u112 112),Z923,Z923⟩,Z2220,Z3500,Z4924⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5154 u60 60) u100 100) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1203 24),(R (R Z6787 u16 16) u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u113 Z2521 113),Z3879⟩,⟨⟨Z354,(R (R Z5311 u60 60) u124 124),Z354,Z354⟩,⟨(R u29 Z1503 29),(R (R Z7306 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2810 u39 39) u56 56),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨Z593,Z5520,Z593,Z593⟩,⟨(R Z1946 u40 40),Z7581,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3317,(R Z4792 u72 72)⟩,⟨⟨Z985,(R (R (R Z5714 u60 60) u100 100) u124 124),Z985,Z985⟩,Z2251,Z3591,(R Z4970 u102 102)⟩⟩,⟨⟨⟨Z148,(R Z5192 u126 126),Z148,Z148⟩,⟨Z1322,Z6850,Z1322,Z1322⟩,(R u113 Z2555 113),(R (R (R Z4039 u60 60) u72 72) u124 124)⟩,⟨⟨Z483,(R (R Z5360 u60 60) u124 124),Z483,Z483⟩,⟨(R u95 (R u93 Z1594 93) 95),(R (R Z7435 u16 16) u80 80),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,(R u120 (R u104 Z2883 104) 120),(R (R Z4684 u60 60) u124 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5550 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u109 Z2116 109),Z7748,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3357,(R Z4825 u72 72)⟩,⟨⟨(R u24 Z1002 24),(R (R Z5751 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u109 Z2314 109),Z3649,(R Z5010 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5039 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1007 24),(R Z5773 u100 100),(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z2329,Z3710⟩,⟨⟨Z164,(R Z5203 u112 112),Z164,Z164⟩,⟨Z1348,Z6873,Z1348,Z1348⟩,(R u49 Z2578 49),(R Z4047 u72 72)⟩,⟨⟨Z492,(R Z5371 u126 126),Z492,Z492⟩,⟨(R u95 Z1639 95),(R (R Z7441 u16 16) u80 80),(R u95 Z1639 95),(R u95 Z1639 95)⟩,(R (R Z2942 u89 89) u125 125),(R (R (R Z4723 u60 60) u124 124) u126 126)⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R Z5570 u126 126),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨Z2151,Z7826,Z2151,Z2151⟩,Z3384,(R (R (R Z4846 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5083 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),(R (R (R Z5815 u60 60) u102 102) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u45 Z2395 45),Z3794⟩,⟨⟨Z249,(R Z5233 u126 126),Z249,Z249⟩,⟨Z1406,(R (R Z7068 u16 16) u80 80),Z1406,Z1406⟩,(R u113 Z2617 113),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z518,(R (R Z5428 u60 60) u124 124),Z518,Z518⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7471 u16 16) u80 80),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z3016,(R (R (R Z4748 u60 60) u72 72) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5607,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2186,Z3463,(R Z4888 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5122 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1149 24),Z6724,(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u49 Z2505 49),Z3856⟩,⟨⟨Z302,(R Z5278 u102 102),Z302,Z302⟩,⟨Z1450,(R (R Z7191 u16 16) u80 80),Z1450,Z1450⟩,Z2743,(R Z4452 u112 112)⟩,⟨⟨Z562,(R (R Z5491 u60 60) u124 124),Z562,Z562⟩,⟨Z1827,(R (R Z7488 u16 16) u80 80),Z1827,Z1827⟩,(R Z3235 u31 31),(R Z4773 u72 72)⟩,⟨⟨Z933,(R (R Z5675 u102 102) u112 112),Z933,Z933⟩,Z2231,Z3519,Z4938⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5163 u102 102) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1212 24),Z6805,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u49 Z2527 49),Z3886⟩,⟨⟨(R u1 Z408 1),(R Z5325 u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1508 29),(R (R Z7409 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u120 Z2820 120),(R (R Z4602 u102 102) u112 112)⟩,⟨⟨Z601,Z5531,Z601,Z601⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7620,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3325,(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z991,(R (R (R Z5722 u60 60) u102 102) u124 124),Z991,Z991⟩,Z2272,Z3619,Z4978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5048 u60 60) u112 112) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R (R (R Z5787 u60 60) u100 100) u124 124),Z1018,Z1018⟩,(R u45 Z2333 45),Z3756⟩,⟨⟨(R Z188 u72 72),Z5208,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z6932 u16 16) u80 80),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R u49 Z2588 49),(R (R Z4109 u60 60) u124 124)⟩,⟨⟨Z498,(R Z5381 u100 100),Z498,Z498⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7446 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2965,(R (R Z4727 u60 60) u124 124)⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R Z5575 u126 126),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,Z2166,Z3417,(R (R Z4854 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5091,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R (R Z5850 u60 60) u124 124) u126 126),Z1095,Z1095⟩,(R u109 Z2421 109),Z3800⟩,⟨⟨Z263,(R (R Z5244 u60 60) u124 124),Z263,Z263⟩,⟨Z1415,(R (R Z7073 u16 16) u80 80),Z1415,Z1415⟩,(R Z2651 u56 56),Z4252⟩,⟨⟨Z531,(R Z5444 u100 100),Z531,Z531⟩,⟨Z1765,(R (R Z7475 u16 16) u80 80),Z1765,Z1765⟩,Z3042,(R Z4753 u72 72)⟩,⟨⟨Z905,(R (R (R Z5622 u60 60) u102 102) u124 124),Z905,Z905⟩,Z2192,Z3488,(R (R (R Z4902 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨Z87,(R Z5133 u112 112),Z87,Z87⟩,⟨(R u24 Z1155 24),(R (R Z6764 u16 16) u80 80),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u113 Z2510 113),Z3868⟩,⟨⟨(R Z323 u39 39),(R (R Z5295 u60 60) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1461 u124 124),(R (R Z7201 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R Z2757 u56 56),(R Z4462 u126 126)⟩,⟨⟨Z573,(R (R (R Z5500 u60 60) u112 112) u124 124),Z573,Z573⟩,⟨Z1834,Z7500,Z1834,Z1834⟩,Z3264,(R (R (R Z4781 u60 60) u72 72) u124 124)⟩,⟨⟨Z959,(R (R Z5695 u60 60) u124 124),Z959,Z959⟩,Z2239,Z3547,Z4953⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5178 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u24 Z1223 24) u56 56),Z6832,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,(R u49 Z2531 49),(R Z3990 u72 72)⟩,⟨⟨Z465,(R Z5331 u102 102),Z465,Z465⟩,⟨(R u95 (R u93 Z1581 93) 95),(R (R Z7416 u16 16) u80 80),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,(R u120 Z2868 120),(R (R (R Z4612 u60 60) u102 102) u124 124)⟩,⟨⟨Z611,Z5536,Z611,Z611⟩,⟨(R u103 Z2016 103),Z7713,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3331,(R Z4814 u72 72)⟩,⟨⟨(R u24 Z995 24),(R Z5736 u126 126),(R u24 Z995 24),(R u24 Z995 24)⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3637,(R Z4993 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5058,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z5801 u102 102),Z1025,Z1025⟩,(R u45 Z2338 45),Z3762⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z5219 u60 60) u124 124),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1368,(R (R Z6937 u16 16) u80 80),Z1368,Z1368⟩,(R u113 Z2603 113),Z4136⟩,⟨⟨Z502,(R (R (R Z5409 u60 60) u112 112) u124 124),Z502,Z502⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7452 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2993 u124 124) u126 126),(R Z4733 u72 72)⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z5585 u60 60) u124 124),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,Z2176,Z3451,(R (R (R (R Z4865 u60 60) u72 72) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R (R Z5860 u60 60) u124 124) u126 126),Z1114,Z1114⟩,(R (R Z2457 u16 16) u40 40),Z3821⟩,⟨⟨Z270,(R (R Z5255 u60 60) u124 124),Z270,Z270⟩,⟨Z1424,(R (R Z7078 u16 16) u80 80),Z1424,Z1424⟩,(R u120 Z2661 120),(R (R Z4357 u60 60) u124 124)⟩,⟨⟨Z542,(R Z5459 u112 112),Z542,Z542⟩,⟨(R u103 Z1808 103),(R (R Z7480 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z3050 u124 124),(R (R (R Z4765 u60 60) u72 72) u124 124)⟩,⟨⟨Z920,(R (R (R Z5650 u60 60) u124 124) u126 126),Z920,Z920⟩,Z2209,Z3495,Z4920⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5145 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R (R Z6783 u16 16) u80 80),Z1193,Z1193⟩,(R u113 Z2516 113),Z3876⟩,⟨⟨(R u103 Z345 103),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R u29 Z1483 29) u31 31),(R (R Z7301 u16 16) u80 80),(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,Z2802,(R Z4534 u112 112)⟩,⟨⟨Z581,(R Z5512 u102 102),Z581,Z581⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7547,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3280,(R Z4785 u72 72)⟩,⟨⟨Z972,(R (R Z5706 u60 60) u124 124),Z972,Z972⟩,Z2243,Z3581,(R Z4964 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5186 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1310,Z6842,Z1310,Z1310⟩,(R u113 Z2552 113),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z476,Z5339,Z476,Z476⟩,⟨(R u95 (R u93 Z1591 93) 95),(R (R Z7421 u16 16) u80 80),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,(R u120 Z2877 120),(R (R Z4661 u60 60) u124 124)⟩,⟨⟨(R Z616 u80 80),Z5541,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u45 Z2084 45),Z7734,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3351,(R (R Z4821 u72 72) u112 112)⟩,⟨⟨Z999,(R (R (R Z5744 u60 60) u112 112) u124 124),Z999,Z999⟩,(R u45 Z2303 45),Z3644,(R Z5003 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5068 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1035,(R Z5806 u102 102),Z1035,Z1035⟩,(R u45 Z2383 45),Z3769⟩,⟨⟨(R u65 Z221 65),Z5224,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1381 u31 31),(R (R Z6942 u16 16) u80 80),(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R u113 Z2613 113),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z506,Z5420,Z506,Z506⟩,⟨Z1735,(R (R Z7460 u16 16) u80 80),Z1735,Z1735⟩,(R Z2997 u126 126),(R Z4739 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5599 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2182,Z3456,(R (R (R Z4874 u72 72) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5109,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z5867 u60 60) u112 112) u124 124),(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,(R (R Z2461 u16 16) u40 40),Z3830⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5270 u100 100),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1440,Z7106,Z1440,Z1440⟩,(R u49 Z2693 49),Z4393⟩,⟨⟨Z548,(R (R (R Z5470 u60 60) u100 100) u124 124),Z548,Z548⟩,⟨Z1820,(R (R Z7484 u16 16) u80 80),Z1820,Z1820⟩,Z3181,(R Z4769 u72 72)⟩,⟨⟨Z924,(R (R Z5660 u60 60) u124 124),Z924,Z924⟩,Z2223,Z3501,(R Z4928 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5155 u100 100) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1204 24),(R (R Z6790 u16 16) u80 80),(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u49 Z2523 49),Z3880⟩,⟨⟨(R u24 Z356 24),(R Z5312 u126 126),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1504 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2811 u39 39) u56 56),(R Z4548 u126 126)⟩,⟨⟨Z594,Z5521,Z594,Z594⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7582,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z3318,(R (R (R Z4796 u60 60) u72 72) u124 124)⟩,⟨⟨Z986,(R (R Z5715 u100 100) u126 126),Z986,Z986⟩,Z2253,Z3613,Z4972⟩⟩,⟨⟨⟨Z159,Z5193,Z159,Z159⟩,⟨Z1323,Z6855,Z1323,Z1323⟩,(R u113 Z2556 113),(R (R (R Z4040 u60 60) u72 72) u124 124)⟩,⟨⟨Z486,Z5362,Z486,Z486⟩,⟨(R u95 (R u93 Z1595 93) 95),(R (R Z7437 u16 16) u80 80),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,(R u120 (R Z2888 u88 88) 120),(R (R (R Z4698 u60 60) u112 112) u124 124)⟩,⟨⟨Z671,(R Z5552 u102 102),Z671,Z671⟩,⟨(R u109 Z2121 109),Z7753,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3359,(R (R (R Z4835 u60 60) u72 72) u124 124)⟩,⟨⟨Z1003,(R Z5752 u126 126),Z1003,Z1003⟩,(R u109 Z2315 109),Z3651,(R (R (R Z5018 u60 60) u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5040 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1008 24),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u45 Z2330 45),Z3719⟩,⟨⟨Z165,(R (R Z5205 u60 60) u124 124),Z165,Z165⟩,⟨Z1353,(R (R Z6886 u16 16) u80 80),Z1353,Z1353⟩,(R u49 Z2579 49),Z4054⟩,⟨⟨Z495,(R Z5376 u100 100),Z495,Z495⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R Z7442 u16 16) u80 80),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,Z2946,(R (R (R Z4724 u60 60) u124 124) u126 126)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5571,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z2156,Z7829,Z2156,Z2156⟩,Z3385,(R (R Z4847 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5085 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),(R (R Z5816 u102 102) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u45 Z2398 45),Z3795⟩,⟨⟨Z256,Z5234,Z256,Z256⟩,⟨(R Z1410 u89 89),(R (R Z7069 u16 16) u80 80),(R Z1410 u89 89),(R Z1410 u89 89)⟩,Z2626,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z519,(R (R Z5440 u60 60) u124 124),Z519,Z519⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z7472 u16 16) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3018,(R (R Z4749 u72 72) u126 126)⟩,⟨⟨Z883,(R (R (R Z5614 u60 60) u100 100) u124 124),Z883,Z883⟩,Z2187,Z3464,(R (R (R Z4891 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5124 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1151 24),(R (R Z6733 u16 16) u80 80),(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R u113 Z2506 113),Z3857⟩,⟨⟨Z305,(R (R (R Z5282 u60 60) u102 102) u124 124),Z305,Z305⟩,⟨Z1451,(R (R Z7192 u16 16) u80 80),Z1451,Z1451⟩,Z2751,(R (R Z4457 u60 60) u124 124)⟩,⟨⟨Z565,(R Z5492 u126 126),Z565,Z565⟩,⟨Z1828,Z7490,Z1828,Z1828⟩,(R Z3237 u31 31),(R (R Z4774 u72 72) u100 100)⟩,⟨⟨Z936,(R (R (R Z5677 u60 60) u102 102) u124 124),Z936,Z936⟩,Z2236,Z3531,(R Z4947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5175 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1213 24),Z6811,(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R u49 Z2528 49),(R Z3980 u72 72)⟩,⟨⟨(R u65 Z434 65),Z5328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1509 29),(R (R Z7410 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u120 (R u103 Z2821 103) 120),(R (R Z4604 u102 102) u112 112)⟩,⟨⟨Z605,(R Z5532 u100 100),Z605,Z605⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7622,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3327,(R (R (R Z4810 u60 60) u72 72) u124 124)⟩,⟨⟨Z992,(R (R Z5723 u102 102) u126 126),Z992,Z992⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3620,(R Z4981 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5054 u60 60) u124 124) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,(R (R Z5788 u100 100) u126 126),Z1019,Z1019⟩,(R u45 Z2335 45),Z3758⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z5211,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R (R Z1358 u89 89) u94 94),(R (R Z6933 u16 16) u80 80),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R u49 Z2589 49),(R (R Z4111 u60 60) u124 124)⟩,⟨⟨Z499,(R Z5384 u102 102),Z499,Z499⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7447 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2970 u60 60),(R (R Z4728 u60 60) u124 124)⟩,⟨⟨Z724,Z5576,Z724,Z724⟩,Z2171,Z3427,(R (R (R Z4856 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5099 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1107 24),(R (R Z5851 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u109 (R u103 Z2422 103) 109),Z3813⟩,⟨⟨Z265,(R Z5245 u126 126),Z265,Z265⟩,⟨Z1416,(R (R Z7075 u16 16) u80 80),Z1416,Z1416⟩,(R Z2652 u60 60),(R Z4306 u126 126)⟩,⟨⟨Z534,Z5447,Z534,Z534⟩,⟨(R Z1788 u39 39),(R (R Z7476 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z3046 u124 124),(R Z4754 u72 72)⟩,⟨⟨Z906,(R Z5638 u112 112),Z906,Z906⟩,Z2197,Z3489,(R (R Z4903 u72 72) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z5135 u60 60) u124 124),Z88,Z88⟩,⟨(R u24 Z1158 24),(R (R Z6779 u16 16) u80 80),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u113 Z2512 113),Z3873⟩,⟨⟨(R u103 Z341 103),Z5297,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1462 u124 124),(R (R Z7296 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u120 Z2764 120),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z574,(R Z5502 u112 112),Z574,Z574⟩,⟨Z1838,Z7515,Z1838,Z1838⟩,Z3267,(R (R Z4782 u72 72) u126 126)⟩,⟨⟨Z960,Z5697,Z960,Z960⟩,Z2240,Z3566,Z4955⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5180 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u24 Z1224 24) u56 56),Z6838,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,(R u49 Z2532 49),(R Z3994 u72 72)⟩,⟨⟨Z471,Z5334,Z471,Z471⟩,⟨(R u95 (R u93 Z1582 93) 95),(R (R Z7417 u16 16) u80 80),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,(R u120 (R u104 Z2869 104) 120),(R (R Z4616 u102 102) u126 126)⟩,⟨⟨(R Z612 u80 80),(R Z5537 u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u103 Z2021 103),Z7714,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3333,(R (R Z4816 u72 72) u100 100)⟩,⟨⟨(R u24 Z996 24),(R (R Z5740 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,(R u45 Z2297 45),Z3639,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5060,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,(R (R Z5802 u102 102) u112 112),Z1029,Z1029⟩,(R u45 Z2339 45),Z3763⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R Z5220 u126 126),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1370,(R (R Z6939 u16 16) u80 80),Z1370,Z1370⟩,(R u113 Z2604 113),Z4164⟩,⟨⟨Z503,(R Z5411 u112 112),Z503,Z503⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7454 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2994 u124 124) u126 126),(R Z4734 u72 72)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5586 u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,Z2177,Z3452,(R (R Z4867 u72 72) u100 100)⟩⟩,⟨⟨⟨Z61,Z5103,Z61,Z61⟩,⟨Z1120,(R (R Z5861 u60 60) u124 124),Z1120,Z1120⟩,(R Z2458 u16 16),Z3823⟩,⟨⟨Z281,(R Z5263 u112 112),Z281,Z281⟩,⟨Z1425,(R (R Z7079 u16 16) u80 80),Z1425,Z1425⟩,(R u120 Z2667 120),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨Z543,(R (R Z5461 u60 60) u124 124),Z543,Z543⟩,⟨(R u103 Z1809 103),(R (R Z7481 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u45 (R u29 Z3115 29) 45),(R (R Z4766 u72 72) u126 126)⟩,⟨⟨Z921,(R (R Z5651 u60 60) u124 124),Z921,Z921⟩,Z2212,Z3496,Z4922⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5146 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z6784 u16 16) u80 80),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R u113 Z2518 113),Z3877⟩,⟨⟨(R u103 Z346 103),(R Z5306 u112 112),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1501 29),(R (R Z7304 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2805,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z585,(R (R Z5518 u60 60) u124 124),Z585,Z585⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7548,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u120 Z3299 120),(R Z4787 u72 72)⟩,⟨⟨Z983,(R Z5707 u126 126),Z983,Z983⟩,Z2247,Z3582,Z4965⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5190 u60 60) u124 124) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1311,Z6847,Z1311,Z1311⟩,(R u113 Z2553 113),(R (R (R Z4037 u60 60) u72 72) u124 124)⟩,⟨⟨Z478,Z5357,Z478,Z478⟩,⟨(R u95 (R u93 Z1592 93) 95),(R (R Z7422 u16 16) u80 80),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,(R u120 (R u104 Z2878 104) 120),(R (R Z4663 u60 60) u124 124)⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5548 u60 60) u100 100) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u109 Z2110 109),Z7735,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3352,(R (R (R Z4823 u60 60) u72 72) u124 124)⟩,⟨⟨(R u24 Z1000 24),(R Z5746 u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,(R u45 Z2312 45),Z3645,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5070 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1036 u88 88),(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u45 Z2385 45),Z3773⟩,⟨⟨(R u65 Z227 65),(R Z5226 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1383 u31 31),(R (R Z6944 u16 16) u80 80),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u113 Z2614 113),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z507,(R Z5421 u100 100),Z507,Z507⟩,⟨Z1736,(R (R Z7468 u16 16) u80 80),Z1736,Z1736⟩,(R (R Z2998 u124 124) u126 126),(R Z4740 u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5603 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2183,Z3458,(R (R Z4875 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5112 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R (R Z5872 u60 60) u124 124) u126 126),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R u49 Z2490 49),Z3847⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R (R Z5274 u60 60) u100 100) u124 124),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1441,Z7121,Z1441,Z1441⟩,(R (R Z2731 u85 85) u125 125),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨Z551,(R (R Z5471 u100 100) u126 126),Z551,Z551⟩,⟨Z1821,(R (R Z7485 u16 16) u80 80),Z1821,Z1821⟩,Z3182,(R Z4770 u72 72)⟩,⟨⟨Z926,(R Z5661 u126 126),Z926,Z926⟩,Z2224,Z3503,(R Z4932 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5156 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1206 24),(R (R Z6791 u16 16) u80 80),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u49 Z2524 49),Z3881⟩,⟨⟨(R u24 Z359 24),Z5313,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1505 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2812 u39 39) u56 56),Z4552⟩,⟨⟨Z595,(R Z5527 u112 112),Z595,Z595⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7587,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z3319,(R (R Z4797 u72 72) u126 126)⟩,⟨⟨Z988,(R Z5716 u100 100),Z988,Z988⟩,Z2255,Z3614,Z4973⟩⟩,⟨⟨⟨Z160,Z5194,Z160,Z160⟩,⟨Z1327,Z6863,Z1327,Z1327⟩,(R u113 Z2557 113),(R (R Z4042 u72 72) u126 126)⟩,⟨⟨Z488,(R Z5363 u100 100),Z488,Z488⟩,⟨Z1606,(R (R Z7438 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2895 49),(R (R (R Z4699 u60 60) u112 112) u124 124)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5556 u60 60) u102 102) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u109 Z2122 109),Z7776,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3373,(R (R Z4836 u72 72) u126 126)⟩,⟨⟨Z1004,(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),Z1004,Z1004⟩,(R u109 Z2318 109),Z3656,(R (R (R Z5026 u60 60) u102 102) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21023 ok21023)
