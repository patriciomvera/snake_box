import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s14243 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 747687700647411724) (lf 548869) (lf 548869)) (lf 57729259986953) (lf 9445872513900345000124) (lf 112155286634526)) (node (node (lf 1515671) (lf 8707908129171172032550) (lf 1515671) (lf 1515671)) (lf 1761367) (lf 3424567) (lf 116553870213160)) (node (lf 16308936883) (lf 827459) (lf 10939121694) (lf 1144024264971190318)) (node (lf 4362575917) (lf 2105583) (lf 963869282075697204) (lf 91269867290632))) (node (node (node (lf 1409392645) (lf 140748628738062) (lf 1409392645) (lf 1409392645)) (lf 127556839325892) (lf 3162371) (lf 100059182383134)) (node (node (lf 1368227) (lf 140750642348100) (lf 1368227) (lf 1368227)) (lf 53332287348809) (lf 3359055) (lf 1135006070465789996)) (node (lf 9002857885867424645268) (lf 16443580645) (lf 117653516083230) (lf 819754094670823476)) (node (lf 4228309039) (lf 139104664576181) (lf 112161125400640) (lf 17180876880))) (node (node (node (lf 3020005381) (lf 828752496758816804) (lf 3020005381) (lf 3020005381)) (lf 129757137707210) (lf 3326217) (lf 954863182198259742)) (node (lf 126456052375714) (lf 1826971) (lf 3318163) (lf 963886874261880876)) (node (lf 9076626847213796245654) (lf 16577847527) (lf 138551552344104) (lf 963880277192015936)) (node (lf 614467) (lf 140204310421719) (lf 954873085252239432) (lf 1062939679260966920))) (node (node (node (lf 10182981059645083369476) (lf 1107975676206120996) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 14430150867) (lf 3473695) (lf 1135019264605519902)) (node (lf 59926403964941) (lf 6510338135) (lf 3219847) (lf 900819985864507438)) (node (lf 1007677) (lf 9224444023324234301610) (lf 112161125400622) (lf 138546787385408)) (node (lf 127008023060679) (lf 1693418338862694456) (lf 1144026463994478659) (lf 140750642249736)))) (node (node (node (node (lf 1106053) (lf 107758045659148) (lf 1106053) (lf 1106053)) (lf 48933166948361) (lf 14093884496544902398014) (lf 3087368222)) (node (node (lf 1269899) (lf 7305793459875714990136) (lf 1269899) (lf 1269899)) (lf 65426780905495) (lf 3350935) (lf 138546787385384)) (node (lf 31339638579237) (lf 1892581) (lf 10939269150) (lf 1135019264605519918)) (node (lf 499765) (lf 140753462198504) (lf 1144013269854871604) (lf 17181138958))) (node (node (node (lf 2617319431) (lf 7305649325995941199894) (lf 2617319431) (lf 2617319431)) (lf 630859) (lf 3260675) (lf 116553870065694)) (node (node (lf 29140078370853) (lf 108857557385286) (lf 29140078370853) (lf 29140078370853)) (lf 778333) (lf 3375445) (lf 112155286831148)) (node (lf 93696104730989123407855654) (lf 15906676933) (lf 138549404860446) (lf 918833286473154612)) (node (lf 8523341871) (lf 134705544077493) (lf 117658683621440) (lf 90162369495048))) (node (node (node (lf 2080497675) (lf 882795692287361060) (lf 2080497675) (lf 2080497675)) (lf 5436399631) (lf 3326229) (lf 116553870213150)) (node (lf 22542605918217) (lf 6510321741) (lf 3473761) (lf 117654187327532)) (node (lf 35737953558581) (lf 16577781927) (lf 107214597963820) (lf 954875276826345536)) (node (lf 1663171) (lf 140204310192311) (lf 1135017065582231619) (lf 91265370996744))) (node (node (node (lf 1237015) (lf 8707908128071660404772) (lf 1237015) (lf 1237015)) (lf 48933972254741) (lf 3309863) (lf 1135023662652096542)) (node (lf 11068532865973856059404) (lf 8523604055) (lf 3441021) (lf 100062001020974)) (node (lf 1007667) (lf 16980484331) (lf 117658683621422) (lf 954873078608461896)) (node (lf 1035937878814244998) (lf 2072827) (lf 1135023662652096579) (lf 140750776483848)))) (node (node (node (node (lf 1138823) (lf 129749620555788) (lf 1138823) (lf 1138823)) (lf 57729796874249) (lf 141304358953183) (lf 109955994976286)) (node (node (lf 1279072875734794252) (lf 140749837107256) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 135804116066455) (lf 3473729) (lf 4295344172)) (node (lf 93091568025198314593337364) (lf 1925351) (lf 109964249595934) (lf 1135023662652096558)) (node (lf 1024061) (lf 9224480056519836713138) (lf 954870335600754742) (lf 91267720216614))) (node (node (node (lf 11208417415) (lf 6789149506826970382372) (lf 11208417415) (lf 11208417415)) (lf 1679437) (lf 3449251) (lf 139646432821278)) (node (node (lf 1026919682161262724) (lf 140750776631366) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1007699) (lf 3539285) (lf 138546787123244)) (node (lf 135802102669491) (lf 15369543845) (lf 139646432993310) (lf 1144013269855109172)) (node (lf 1441187619047702584) (lf 1103514964915290292) (lf 13087014976) (lf 129749619949576))) (node (node (node (lf 3422724115) (lf 8560181053094384680996) (lf 3422724115) (lf 3422724115)) (lf 12322848423588385046542) (lf 3375389) (lf 139646432968734)) (node (lf 57727112241161) (lf 8389369941) (lf 3162467) (lf 98960341893166)) (node (lf 3825655849) (lf 13282128667113555558440) (lf 10939531308) (lf 1144026463994478656)) (node (lf 117111747322053) (lf 7986913337) (lf 954875284275494988) (lf 882806686598234120))) (node (node (node (lf 10256632915856606773254) (lf 1153051257985663012) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 102762974726246480931749908) (lf 3457325) (lf 1144031961552699422)) (node (lf 11142328850567594852390) (lf 8523603999) (lf 3359103) (lf 116553870213166)) (node (lf 1548459) (lf 16980484301) (lf 6442999854) (lf 963882476886474828)) (node (lf 48933166964805) (lf 2072701) (lf 1135024762163740739) (lf 17180524552)))) (node (node (node (node (lf 7158066364012550996100) (lf 1044925280483049486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 128106595147973) (lf 9445881521099197104318) (lf 6442811422)) (node (node (lf 319523) (lf 891820484265033796) (lf 319523) (lf 319523)) (lf 1108007568553853078) (lf 3195205) (lf 900818886352863276)) (node (lf 6936804533563976614036) (lf 8929278100447367282850) (lf 112163272884254) (lf 1144031961552699438)) (node (lf 4362592311) (lf 8389566517) (lf 1135014320695902262) (lf 108859906261062))) (node (node (node (lf 9740205152082650513412) (lf 8707610890496253411364) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 59928551661581) (lf 3178761) (lf 954862082686615582)) (node (node (lf 30239724199943) (lf 140753058463824) (lf 30239724199943) (lf 30239724199943)) (lf 1810635) (lf 3359067) (lf 1144024264971190316)) (node (lf 135801968418983) (lf 7449927719) (lf 10939269160) (lf 918834385984782390)) (node (lf 175926223028280) (lf 8523800631) (lf 139646432993344) (lf 828752495148040200))) (node (node (node (lf 3556941843) (lf 1044925280483409956) (lf 3556941843) (lf 3556941843)) (lf 1513262256791060552) (lf 3522845) (lf 1144024264971190302)) (node (lf 57728185999369) (lf 1024093) (lf 3482023) (lf 963869282075574318)) (node (lf 4362543145) (lf 16040960235) (lf 4295344163) (lf 1144030862041055296)) (node (lf 8412634141899923931268) (lf 7852597305) (lf 112161125564492) (lf 891820483057057800))) (node (node (node (lf 14429642899) (lf 1153022670817132582) (lf 14429642899) (lf 14429642899)) (lf 1098999269653364884) (lf 3375413) (lf 4295344168)) (node (lf 3557187603) (lf 1585320401457348696) (lf 3539327) (lf 139646432968750)) (node (lf 1564827) (lf 17114718443) (lf 139648916504622) (lf 1144030862041153620)) (node (lf 57729796874311) (lf 114852565098911132447113276) (lf 138546787385411) (lf 140753058463752))))) (node (node (node (node (node (lf 548871) (lf 1044925280483049484) (lf 548871) (lf 548871)) (lf 48933703852101) (lf 9445872513899808129212) (lf 116553870016542)) (node (node (lf 1515669) (lf 1153049059096592422) (lf 1515669) (lf 1515669)) (lf 65426915254343) (lf 3359035) (lf 6442975272)) (node (lf 12282388627) (lf 843843) (lf 98960543219742) (lf 954875276826345518)) (node (lf 532541) (lf 1941737) (lf 98966986031156) (lf 8255111176))) (node (node (node (lf 13221798021) (lf 1044936275599491086) (lf 13221798021) (lf 13221798021)) (lf 15570903238) (lf 3187075) (lf 4295344158)) (node (node (lf 1400995) (lf 1044942872669519940) (lf 1400995) (lf 1400995)) (lf 6510288983) (lf 3178833) (lf 100059853537324)) (node (lf 1499191) (lf 15638241477) (lf 10939531294) (lf 900818886352961588)) (node (lf 4228309023) (lf 139104664461525) (lf 112155286855744) (lf 17180876888))) (node (node (node (lf 5167489029) (lf 8560118002699601379364) (lf 5167489029) (lf 5167489029)) (lf 1062970472097464516) (lf 3178773) (lf 100062001020958)) (node (lf 126455045701766) (lf 1728715) (lf 3375457) (lf 116554675683372)) (node (lf 9076653869361651826838) (lf 16040911047) (lf 139646432993320) (lf 109957605818432)) (node (lf 680003) (lf 140204310421687) (lf 963880277192015939) (lf 1098968476816801800))) (node (node (node (lf 14295408787) (lf 140748494864420) (lf 14295408787) (lf 14295408787)) (lf 16309199059) (lf 3490079) (lf 1144026463994478622)) (node (lf 59926403915789) (lf 794719) (lf 3375485) (lf 918834384642424878)) (node (lf 516147) (lf 1941613) (lf 112163272884270) (lf 139646433230912)) (node (lf 118210990497927) (lf 1693417238545760312) (lf 963886874261880899) (lf 108857020432392)))) (node (node (node (node (lf 1138821) (lf 5906235404) (lf 1138821) (lf 1138821)) (lf 57729259970569) (lf 14093884496544365527102) (lf 98959536521246)) (node (node (lf 156134677839884) (lf 8560172056890246201400) (lf 156134677839884) (lf 156134677839884)) (lf 103367511432038939215151174) (lf 3375425) (lf 139646433230888)) (node (lf 29140480991253) (lf 1990885) (lf 4496818206) (lf 1144026463994478638)) (node (lf 8389107765) (lf 7852679219) (lf 100066497396790) (lf 747687708499165220))) (node (node (node (lf 4764803079) (lf 738672807629848598) (lf 4764803079) (lf 4764803079)) (lf 15772262603) (lf 3293443) (lf 117653515911198)) (node (node (lf 98967120789636) (lf 1044943972181082182) (lf 98967120789636) (lf 98967120789636)) (lf 761939) (lf 3391829) (lf 116553870213164)) (node (lf 93696104730989123407855638) (lf 15906676901) (lf 138546787147806) (lf 9371864822732938641460)) (node (lf 8523341855) (lf 1135041812513980628) (lf 117653516083264) (lf 90162369511432))) (node (node (node (lf 25840603750407) (lf 1153029267752779812) (lf 25840603750407) (lf 25840603750407)) (lf 7449747471) (lf 3162391) (lf 117653516058654)) (node (lf 57727112241189) (lf 8389402717) (lf 3490145) (lf 1135024762163740716)) (node (lf 3825655861) (lf 15503777959) (lf 10939269164) (lf 963882476215304256)) (node (lf 1728707) (lf 1144050111280365750) (lf 1135017070347386952) (lf 1044926379994693640))) (node (node (node (lf 30238650327059) (lf 9003056033251550101540) (lf 30238650327059) (lf 30238650327059)) (lf 64327403610133) (lf 3457321) (lf 1144030862041055262)) (node (lf 61026049810471) (lf 6376054815) (lf 3473789) (lf 1135007169977434158)) (node (lf 11585104751533025017898) (lf 15906726093) (lf 117660831105070) (lf 963880277863219272)) (node (lf 8486466154191170060422) (lf 2089211) (lf 1135023667417153620) (lf 5906235400)))) (node (node (node (node (lf 1335431) (lf 17180590092) (lf 1335431) (lf 1335431)) (lf 57730333745161) (lf 9445881521099734106334) (lf 112155286667294)) (node (node (lf 1288081174635470870) (lf 1153049060304551992) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 1108007568553951430) (lf 3506497) (lf 116553870065708)) (node (lf 134702591025317) (lf 1990887) (lf 112155286593566) (lf 1144030862041055278)) (node (lf 16980091061) (lf 2007157) (lf 963870381587324982) (lf 1044926383417786406))) (node (node (node (lf 13355901063) (lf 747687703466000420) (lf 13355901063) (lf 13355901063)) (lf 59928820162629) (lf 3514795) (lf 98960341893150)) (node (node (lf 1368103) (lf 127550328864848) (lf 1368103) (lf 1368103)) (lf 12765696389844770111562) (lf 3359063) (lf 139646432968748)) (node (lf 135802505339063) (lf 7449944167) (lf 139651063988254) (lf 918834384642506806)) (node (lf 1441187619047702584) (lf 1135041811574325428) (lf 138549404860480) (lf 17179983880))) (node (node (node (lf 5570207763) (lf 9076689887159191650340) (lf 5570207763) (lf 5570207763)) (lf 6510223437) (lf 3391773) (lf 963880277192015902)) (node (lf 31338833158153) (lf 761941) (lf 3309923) (lf 900818886352863278)) (node (lf 35737953542185) (lf 15638257865) (lf 138551552344108) (lf 963886874261880896)) (node (lf 117111478853765) (lf 7986815065) (lf 963882476215304259) (lf 891813885987192840))) (node (node (node (lf 10256777031044682629126) (lf 9003083054849314373668) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 134704470204565) (lf 3359023) (lf 138546787385374)) (node (lf 11142328850567594852366) (lf 17114587351) (lf 3383707) (lf 117653516058670)) (node (lf 1548443) (lf 1135037413930598604) (lf 138546786975779) (lf 1144026463994642508)) (node (lf 57729259987013) (lf 14020088513050675347516) (lf 1135024766928781398) (lf 127550328864776)))) (node (node (node (node (lf 872488965) (lf 1062939679260966926) (lf 872488965) (lf 872488965)) (lf 127556839325892) (lf 9408965512754617893054) (lf 138546786959390)) (node (node (lf 352291) (lf 8560181070686570725444) (lf 352291) (lf 352291)) (lf 9076798001593970114710) (lf 3162439) (lf 918833285130780716)) (node (lf 9002857885867424759972) (lf 7315726437) (lf 116553869975582) (lf 138546787385390)) (node (lf 4362592303) (lf 7852433461) (lf 1144014369366499382) (lf 140750776918086))) (node (node (node (lf 1006739467) (lf 9002758795676143108132) (lf 1006739467) (lf 1006739467)) (lf 1062970472097464516) (lf 3211529) (lf 98962489376798)) (node (node (lf 56628540203047) (lf 1071986461069115472) (lf 56628540203047) (lf 56628540203047)) (lf 2056413) (lf 3391835) (lf 963882476215304236)) (node (lf 7010591510958326464662) (lf 16577798375) (lf 4496818216) (lf 954863183003811894)) (node (lf 175926223011896) (lf 7986798647) (lf 918844288233209928) (lf 90165322481672))) (node (node (node (lf 5704425491) (lf 1062939679261327396) (lf 5704425491) (lf 5704425491)) (lf 5839167571) (lf 3359007) (lf 954875276826345502)) (node (lf 10920940896786378440740) (lf 14832804045) (lf 3424633) (lf 98962489376814)) (node (lf 12416639157) (lf 15906726091) (lf 10939269166) (lf 117654187327552)) (node (lf 8412670172895966150788) (lf 7852466233) (lf 112163273048140) (lf 107757508788232))) (node (node (node (lf 12282159239) (lf 1062940778772955174) (lf 12282159239) (lf 12282159239)) (lf 1098995421161226388) (lf 3424565) (lf 6442827816)) (node (lf 3691405331) (lf 1585320401457348688) (lf 10939072542) (lf 963880277192015918)) (node (lf 1466539) (lf 17114718439) (lf 878301994975412276) (lf 1135024762163822678)) (node (lf 44535120453641) (lf 141304224719085) (lf 139648916504672) (lf 1071986461069115400))))) (node (node (node (node (node (lf 548883) (lf 91264834125836) (lf 548883) (lf 548883)) (lf 57729796874309) (lf 9335178535360133824700) (lf 6442778654)) (node (node (lf 12349259924) (lf 1153051258119880742) (lf 12349259924) (lf 12349259924)) (lf 48934106488855) (lf 3391803) (lf 112156629106728)) (node (lf 16308953267) (lf 843811) (lf 100060054863902) (lf 963882476215304238)) (node (lf 8389140541) (lf 2105581) (lf 98962489499700) (lf 127553751547912))) (node (node (node (lf 1006706695) (lf 129749620490254) (lf 1006706695) (lf 1006706695)) (lf 15570903236) (lf 3195139) (lf 109955994992670)) (node (node (lf 1466531) (lf 1062957271447437380) (lf 1466531) (lf 1466531)) (lf 6510288981) (lf 3342673) (lf 100062001020972)) (node (lf 65424767508503) (lf 15638241445) (lf 6442999838) (lf 918833285130879028)) (node (lf 8523341879) (lf 139104664461493) (lf 112163272884288) (lf 140753058619496))) (node (node (node (lf 5167751181) (lf 8781478931584518651940) (lf 5167751181) (lf 5167751181)) (lf 129757137707204) (lf 3195157) (lf 109955995140126)) (node (lf 1035927981061849222) (lf 9224371956932425629850) (lf 3408225) (lf 1135023662652096556)) (node (lf 9076653868811560468630) (lf 16040911015) (lf 10939121708) (lf 1135017065582231616)) (node (lf 1614019) (lf 140204310323415) (lf 963880284506996808) (lf 140748494503944))) (node (node (node (lf 14295408773) (lf 1044925280483475492) (lf 14295408773) (lf 14295408773)) (lf 14295916691) (lf 3522847) (lf 963886874261880862)) (node (lf 11068316684945203691532) (lf 8523620447) (lf 3391869) (lf 954863182198259758)) (node (lf 1007679) (lf 68726792478765) (lf 116553870065699) (lf 1144052852273938496)) (node (lf 1035945575462789314) (lf 1024123) (lf 116559172075604) (lf 108857557303304)))) (node (node (node (node (lf 1335429) (lf 127550328799244) (lf 1335429) (lf 1335429)) (lf 57730333810761) (lf 115457101795695841518534718) (lf 100059182366750)) (node (node (lf 156136825651220) (lf 8560181064089500958776) (lf 156136825651220) (lf 156136825651220)) (lf 103366625961301253300994070) (lf 3408193) (lf 98959536537644)) (node (lf 64325255864341) (lf 1876163) (lf 109962102112286) (lf 963886874261880878)) (node (lf 499757) (lf 16577896691) (lf 100060054945846) (lf 1044925283906158628))) (node (node (node (lf 1543626759) (lf 738672808166719510) (lf 1543626759) (lf 1543626759)) (lf 13758980235) (lf 3350935) (lf 6442827806)) (node (node (lf 125356406513826) (lf 140750776565830) (lf 125356406513826) (lf 125356406513826)) (lf 1007709) (lf 3424597) (lf 117653516058668)) (node (lf 93696104703966975552176150) (lf 16443547845) (lf 138551552344094) (lf 954862083492184116)) (node (lf 17114325175) (lf 1135041812513980596) (lf 10939531328) (lf 101158827966472))) (node (node (node (lf 3154370575) (lf 891802891542118436) (lf 3154370575) (lf 3154370575)) (lf 5033746447) (lf 3211543) (lf 6442975262)) (node (lf 31338833174537) (lf 794717) (lf 3514795) (lf 138546787385388)) (node (lf 35737953558569) (lf 1908841) (lf 117653516083244) (lf 112156629106752)) (node (lf 1613893) (lf 1112522164304265398) (lf 1144024264971190339) (lf 1062940778772611080))) (node (node (node (lf 47830836371475) (lf 1153049058962374692) (lf 47830836371475) (lf 47830836371475)) (lf 102762974726248130400632900) (lf 3375405) (lf 117654187327518)) (node (lf 61026049777679) (lf 1040479) (lf 3506557) (lf 109955995140142)) (node (lf 1564861) (lf 16980484325) (lf 6442827811) (lf 1135017065582428232)) (node (lf 1035945575395639430) (lf 2056435) (lf 1144030862041055299) (lf 127550328799240)))) (node (node (node (node (lf 1335435) (lf 828752495148040206) (lf 1335435) (lf 1335435)) (lf 99135754527527676485877828) (lf 9445881521099734106302) (lf 116553870049310)) (node (node (lf 1288081174635470862) (lf 1153051259327840312) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1108007568553951382) (lf 3522881) (lf 6442827820)) (node (lf 134702591025301) (lf 1990851) (lf 112161125400606) (lf 117654187327534)) (node (lf 16912982196) (lf 8389566579) (lf 100062001020963) (lf 107760394633284))) (node (node (node (lf 13356032135) (lf 747687704002871332) (lf 13356032135) (lf 13356032135)) (lf 44535388872717) (lf 3547567) (lf 900818886352863262)) (node (node (lf 30239724216359) (lf 129749620555856) (lf 30239724216359) (lf 30239724216359)) (lf 1827037) (lf 3424599) (lf 109957605818412)) (node (lf 101717107859607) (lf 7047274567) (lf 10939105320) (lf 954863182198341686)) (node (lf 1441187619047702584) (lf 2023543) (lf 138546787147840) (lf 738672804676943880))) (node (node (node (lf 7748434236364146507923) (lf 1153030367264423972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6510223433) (lf 3440925) (lf 109957605818398)) (node (lf 57728185999397) (lf 8389369933) (lf 3342697) (lf 918833285130780718)) (node (lf 4362543157) (lf 15638241481) (lf 139646432993324) (lf 116554675683392)) (node (lf 125908377247941) (lf 7986683961) (lf 963882483530252364) (lf 1044936275599491080))) (node (node (node (lf 10256777044238822162438) (lf 1153052357497307172) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1098999269653364932) (lf 3457327) (lf 139646433230878)) (node (lf 1466419) (lf 12986944728738600517712) (lf 3408255) (lf 6442975278)) (node (lf 1564851) (lf 1957999) (lf 138549404860462) (lf 963886874932985940)) (node (lf 40136939708425) (lf 14020088513050675216444) (lf 1144031961552699459) (lf 17180590088)))) (node (node (node (node (lf 1409359877) (lf 1098968476816801806) (lf 1409359877) (lf 1409359877)) (lf 13490503876) (lf 17249067261) (lf 139646432804894)) (node (node (lf 417827) (lf 1153030369411907652) (lf 417827) (lf 417827)) (lf 53332287348821) (lf 3342663) (lf 954862082686615596)) (node (lf 9002857885867424759956) (lf 7047258181) (lf 116559171977246) (lf 139646433230894)) (node (lf 4362592287) (lf 68727329169461) (lf 109955995164736) (lf 130850138996816))) (node (node (node (lf 111062084173963) (lf 1153012775078117412) (lf 111062084173963) (lf 111062084173963)) (lf 120960038027460) (lf 3260681) (lf 1144013269854748702)) (node (lf 88859811120682653817520134) (lf 1827027) (lf 3490139) (lf 112156629106732)) (node (lf 9076653869361651925158) (lf 15638257863) (lf 10939531304) (lf 963870382258569270)) (node (lf 565315) (lf 7986667575) (lf 954873083104755784) (lf 90165859352584))) (node (node (node (lf 3556941829) (lf 1071946878650286116) (lf 3556941829) (lf 3556941829)) (lf 5839151123) (lf 3408159) (lf 963882476215304222)) (node (lf 3154485291) (lf 16980353237) (lf 3449251) (lf 1135006070465789998)) (node (lf 12416630964) (lf 15906726059) (lf 109962102112302) (lf 1135024762163740736)) (node (lf 5839069255) (lf 7047159865) (lf 1135019264605519939) (lf 107758045659144))) (node (node (node (lf 14429905047) (lf 140748629082150) (lf 14429905047) (lf 14429905047)) (lf 9003002017000365523092) (lf 3506485) (lf 98962489376808)) (node (lf 12282405043) (lf 1585320401457315920) (lf 10939105310) (lf 109957605818414)) (node (lf 9224227824150015983770) (lf 1958125) (lf 98960543318068) (lf 1144052852273938528)) (node (lf 57730333745223) (lf 9445872513900345131228) (lf 139646433230915) (lf 140753461166088))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 140749836845068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 44535120437257) (lf 14093884496544902529086) (lf 138546786926622)) (node (node (lf 1269907) (lf 1153052357631524902) (lf 1269907) (lf 1269907)) (lf 65426915254295) (lf 3522875) (lf 116554675683368)) (node (lf 1482805) (lf 106994141370981130044981282) (lf 4295254046) (lf 112156629106734)) (node (lf 4094074925) (lf 2105577) (lf 1135006070465912884) (lf 17180876808))) (node (node (node (lf 1543577607) (lf 738671708118220820) (lf 1543577607) (lf 1543577607)) (lf 1663051) (lf 3219847) (lf 112155286683678)) (node (node (lf 1351717) (lf 1153049061109858372) (lf 1351717) (lf 1351717)) (lf 6510288969) (lf 3342675) (lf 1135007169977434156)) (node (lf 65424633258007) (lf 16443613413) (lf 13087014942) (lf 98962489475124)) (node (lf 4228243487) (lf 139104664330421) (lf 116553870237760) (lf 140753461534830))) (node (node (node (lf 25840603750411) (lf 1153022670682914852) (lf 25840603750411) (lf 25840603750411)) (lf 7449747527) (lf 3277077) (lf 112155286831134)) (node (lf 31338833174565) (lf 6510321749) (lf 3440993) (lf 1144030862041055276)) (node (lf 1515577) (lf 16577781959) (lf 107214463729708) (lf 1144024264971190336)) (node (lf 1630403) (lf 140204310323383) (lf 109964249792584) (lf 828753594659684360))) (node (node (node (lf 14295670933) (lf 1107975676206186532) (lf 14295670933) (lf 14295670933)) (lf 1744981) (lf 3162407) (lf 116554675683358)) (node (lf 11068532865973856059428) (lf 6510338079) (lf 3416479) (lf 963870381587218478)) (node (lf 417835) (lf 68726792233005) (lf 116559171977262) (lf 918844281589432392)) (node (lf 963880284776317062) (lf 1040507) (lf 116554675683395) (lf 1044943972181000200)))) (node (node (node (node (lf 1597573) (lf 130849266335756) (lf 1597573) (lf 1597573)) (lf 48933703852041) (lf 141304358953199) (lf 4295327774)) (node (node (lf 156136825651212) (lf 140749837041720) (lf 156136825651212) (lf 156136825651212)) (lf 103367511432038939215151126) (lf 3440961) (lf 100059182383148)) (node (lf 64324987297813) (lf 1876131) (lf 109955995164702) (lf 116554675683374)) (node (lf 8389107757) (lf 16443662515) (lf 954863182198366262) (lf 1044925281758674980))) (node (node (node (lf 2617434119) (lf 9076536757075279380502) (lf 2617434119) (lf 2617434119)) (lf 15772246155) (lf 3416479) (lf 138546786975774)) (node (node (lf 125355399856260) (lf 1044943972181147718) (lf 125355399856260) (lf 125355399856260)) (lf 778323) (lf 3490133) (lf 6442975276)) (node (lf 93696104730989123407757334) (lf 16443547813) (lf 139648916504606) (lf 1135006070466150452)) (node (lf 17047216310) (lf 1135041812513849524) (lf 6442999872) (lf 127550328258568))) (node (node (node (lf 1543675923) (lf 891802892078989348) (lf 1543675923) (lf 1543675923)) (lf 7449665551) (lf 3277079) (lf 138546787123230)) (node (lf 57728185999399) (lf 6241820749) (lf 3539297) (lf 139646433230892)) (node (lf 4362543159) (lf 7047028777) (lf 117660831105068) (lf 1135019264605519936)) (node (lf 97926681115941660810297348) (lf 7986913369) (lf 1144024269602144328) (lf 140748628738056))) (node (node (node (lf 47832447049751) (lf 8781713118765142343716) (lf 47832447049751) (lf 47832447049751)) (lf 102762974726248130400632852) (lf 3391789) (lf 1135024762163740702)) (node (lf 11142112669538808283150) (lf 778271) (lf 3539325) (lf 112155286831150)) (node (lf 1548467) (lf 15906676941) (lf 10939531310) (lf 954875277631717452)) (node (lf 44535120453701) (lf 2056427) (lf 117654187327555) (lf 129749620490248)))) (node (node (node (node (lf 1335443) (lf 90165322481678) (lf 1335443) (lf 1335443)) (lf 99135164195684672269221896) (lf 9445881521099733975230) (lf 117653515894814)) (node (node (lf 10551960982613777367054) (lf 891820483728162884) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1108003719927611542) (lf 3547567) (lf 138546786975788)) (node (lf 134702859460773) (lf 1990819) (lf 112155286855710) (lf 1135024762163740718)) (node (lf 1564735) (lf 8389566549) (lf 100062001127478) (lf 140750642700356))) (node (node (node (lf 1188989884648439812) (lf 8560036937906308562980) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 59928820162573) (lf 3383707) (lf 918833285130780702)) (node (node (lf 25841275035655) (lf 17180590160) (lf 25841275035655) (lf 25841275035655)) (lf 1810643) (lf 3539287) (lf 1135017065582231596)) (node (lf 135802102669479) (lf 7047274535) (lf 10939121704) (lf 100062001102902)) (node (lf 175926223028284) (lf 8523800663) (lf 139648916504640) (lf 747687700647411720))) (node (node (node (lf 1220629) (lf 90165859713060) (lf 1220629) (lf 1220629)) (lf 53331750395977) (lf 3490077) (lf 1135017065582231582)) (node (lf 57727112224777) (lf 761933) (lf 3285391) (lf 954862082686615598)) (node (lf 3825639465) (lf 128108541542600) (lf 98959536537635) (lf 1135023662652096576)) (node (lf 117111747289221) (lf 7852597337) (lf 112156629106723) (lf 140749836845064))) (node (node (node (lf 12282159251) (lf 8560118003799113007142) (lf 12282159251) (lf 12282159251)) (lf 990909030104334484) (lf 3506479) (lf 6442811432)) (node (lf 3691421747) (lf 12986944728738600517712) (lf 3506559) (lf 138546787123246)) (node (lf 1564843) (lf 8523735087) (lf 138546787147822) (lf 1135023662652194900)) (node (lf 48933703852103) (lf 14020088513050138345532) (lf 138549404860512) (lf 1062977062656868360)))) (node (node (node (node (lf 4630585349) (lf 140748494503950) (lf 4630585349) (lf 4630585349)) (lf 127556839325892) (lf 17249059068) (lf 98959536537630)) (node (node (lf 1351843) (lf 107758045757508) (lf 1351843) (lf 1351843)) (lf 5973401685) (lf 3457353) (lf 98962489376812)) (node (lf 9002839869819446395028) (lf 7852630117) (lf 116553870237726) (lf 1144052852273938478)) (node (lf 8523358271) (lf 139104664576213) (lf 109964249595968) (lf 17181139024))) (node (node (node (lf 3020005387) (lf 7305739405685070168100) (lf 3020005387) (lf 3020005387)) (lf 129756131049668) (lf 3293449) (lf 918834384642424862)) (node (lf 88859811120685952352403462) (lf 1827019) (lf 3539291) (lf 1144026463994478636)) (node (lf 9076653869361651925142) (lf 15638257831) (lf 6442999848) (lf 1135007169977778230)) (node (lf 581699) (lf 69826975031351) (lf 954873077803057219) (lf 1044925280483049480))) (node (node (node (lf 5704687637) (lf 1098968476817162276) (lf 5704687637) (lf 5704687637)) (lf 102158438002440724053245970) (lf 3440927) (lf 112156629106718)) (node (lf 128654337392778) (lf 16980353229) (lf 3187075) (lf 100059853537326)) (node (lf 516157) (lf 16040943819) (lf 112155286683683) (lf 1144031961552699456)) (node (lf 98531217821732469624815622) (lf 1693418338862825528) (lf 1135019269370642508) (lf 1044942872669356040))) (node (node (node (lf 12416376981) (lf 1044926379995103270) (lf 12416376981) (lf 12416376981)) (lf 1098999269653250196) (lf 3359031) (lf 100062001020968)) (node (lf 12148170899) (lf 1585320401323098192) (lf 13086588958) (lf 1135017065582231598)) (node (lf 4362575925) (lf 1958121) (lf 954862082686738484) (lf 90170355646472)) (node (lf 48933166964745) (lf 9445872513900345131196) (lf 3087335454) (lf 5368823820))))))
set_option maxRecDepth 524288 in
private def p14243 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa14144443b85f20cd4262442b81fa0462139c34900e5046e139811a820b041418e4287850e20a2214c34708a10a261448866850720b4141882e8843092441f44198892113220bc27708270b0c11e4287850a0a1c429440d845a00f2204c409109e07e4432440b888e001a204c20d03ee2142203c34b0269101616688f8828707140a1440387ca23fa200c3e912110fe61f283f8817f026405f43ff87ce101a1fec3e708190fee1f3840887ef0f9447043f587ca0fd21f6c3e507ed0f761f3840a87af125c23243cd892e116219bc4cd066d0f2e26684ca87571334257439189121102196c4c106590e3626c849e86c31364235433589ce0cd20b5c4e702d50d1e279834686a313cc23f433389be0cca183c4d3060d0ace25f82b2868f12e41594337897a0aca19ac4bb0565097e253825e82d712140b540078852001a199c421000d0cb621580068163027c058431d87da242a18dc3e90805021e177890280ab021c02a429987da0e4206fc0a301bd0a461f5841284ff0fac20b41eb87d61062060c0a1018102b604f80ac815f027c05741db838a076a0f4c3ef06c1077e1f4840083b30fa41ff414187d20ff209ac1c703d502ae04f80aa822b0fa420240c58322231a061c1c503b100ae1a3844a804f06b4482401d90b21eec00e80d91082009c0158135109900be11281e8804f00743dd885901b221040688833005e00d4013886107a6215a017c8590f76007406c8841010200ba01cc0a1007100be415802f104e21643dd801d01b2243a039c0a1018500be42c87bb109a0074068883301420364420802f10c200e609b8349018100be42c87bb102e08041448072804f0284062401d8f762164488801c803f139c255401d8f76009c41980290f76215c017827f0072009c419828110b20f4c1eb886110be218c148882b003a209c08a8849063a007c14c4027807209fc4738856803b0e3442c801d09ae009c027843b0882048c27084890796126422284d510ba0ccc0a0884903be216c18d835083bf0cb41d583fb04ce04cc0838060828306f418e8140807309fc017828110ae1eec42c884d037e0cd401581df0936137c21c83d710be135c413885907a6218408a8849003e00e203fc8d7036100be13f88570f7621641e983d710c2217c43183dd10660cdc014802f105601fc41384d70882122426a835106360e1442d402f90b20f4c43083d710be0f744198029005e135c01c8827003e0454424402f90b20f744198337088210fc24484c1093a11a40178123079a0d1c42681bf09050f761a48137079909fe42b884107ba2162013c02709ae09fc48948e790b20284473813707a6218226bc01d0071120e14281de826b00a409a80a1106504d60148027106620ac09a88e6822b0e341968114818b0d24062444f806a23aa225c1c700660a440f5443d85b609e2212c2e511e90c16279848302d509fe22784d7087901ce00e804f006e10e426f844b0882122424e843b09c210940df81df00e60c14024800684f709ec15b827e9227013c03a4323867a08641918356822b09cc08a83b0818b04dc06243ab871a0fec1d5485990b20e1c43149118426215a487c08310810a660688337052f00e4220848909aa0d42134c297057a0a620e7c2610529050e1c6832d0631050613481ce817b05040ba8142805f026419b802f017907960e381e48243135c227411f824205bc08f48e7806a239a1d9c18502fe060435042bb85760ad40d68416875f067417388fa86170ecc18583ae921b13ac238c4d908e102c619880b089f30e341d64133871a0cb41d64131826604c40be44dd87d60fa420f448789f205ac24b84868903137424043cb8682103c1e5490b84c60e42256c4dd0959136e0cd81b2886310c426d4909874e100247dc8fb05f1241e16d81d1047924161f582f30792105a481c1a7009a025223dc19b08f524061d1839f063123fe0c7836707ed23f617d88fb836e115626584cd09250a3e147845508bd23e617c826b0119100e16f840291ef0fa42008403071a0c9c18c4427800e109c21248f585f6102c479c433098523c60d6841491df0b6c12048ed81fa04f223dc185036d106e1f5841a8893138422243cd871a0f32216c42d089100f6044803c88b711ec22d41e7838e079a0f4c1c703d1128622d84f3098501960318065003110de16d827684a30b8c1668251086e12820f6c1c703d923ae0e3834b03d9111e26b844691d30fa420148e786960312472c4c3096713cc25948e391aa1312237c4e708dd10de21b84c305f512d627284c488f713cc2714455886212d2229c47b09ba1152217c42f08a6023220ac3eb082923861cc818b07e9237e0dc84ec91bb10cc27148d98312236246dc0a3014a05f2463c3e5118d23661f282d907320fd246bc48d11ab139c22948d3919206ca468c1c903960b12467c29f04b609ba466c057072609e2465c2d901190fce1f28155073206cc1f988c989ca1232463c2d907e9119e26f846689a3122c0d9449589f206cc21ac4350929108e21184d1060d11d626c847488e713cc23948c584c209e2272c4e709c9230e0ce88c1836e025445fc48b09e313cc22d446389ee115e2668462886713cc27841bb89e213cc24541b98866115a0afc1bb02be06e245ec2cd0306023217fc2e7033a024a17ec22b04750aa617f82a905f9) (q (ReplayFast.packedGroup 6 0xb84145493787f624b646b88fe892b067c24a84889253067c0ce867490470e6c496481981ee232a396c72d12521cba396c3990e591eae3d580d91031205640a882301ae1eaa095c1a30255112e0c482d3089524d646484da8e5b0e5c396493381ee24b2498c17f022124be0c283ec919703740c3816a821f043c465492d8312243c488492b826609e2494c39b0eed0e3e1c783ac924f0f240e7490983062424492c3b912191c864928727029e1c82492c15502961cda197c19f065d1cf61dc873c924705fc48d4921830606da1fcc36307260fe2075c0f701d5247e1da8268923b235c48840bb91aa02ea487c05f121d03ae1f383b901d5245e48b848a9237067c217c15503690386070830487c306b4217410b853e0f82072c10b01c902ee24680ba923303dc39b410d832204323c6c19b0f19245e27888269033034c40c4915886e0b0c48349138362232446c410f821e0312488c18905a6017c046482d834620b222fc0d71125043646a84e511960434062412b80de0bac095845f012523ae0c288eb0361243e2298110921b0c1c245490b85e206ac049411583260e9c16e8114904f06ac413424385b6090c161827c8f9f033c3e74909833206c2482c261086f074421b432f892a0f72057c119065e02ba481c26105b6074413a4127834a0bc41f98127012512c605a84b0837706ec47fc181036d0cbe08c832f023923e616f837102290c1e21983f28177067c0db40b9817602e4183447f835211fa075c1a108660d44075830491eb037407248eb91920312468c8d101c9239e14c84508f9703f420347c7834e06a433a44b1896203ba193c32706420e223dbc7c70f6e03543e548e1877a096c147c2eb051d234605388e0895723441e684ef0955234602b88618322232a39ec3b70e791ebe0c882d910c11eb646887ce8f571eac3d680d50f5d238602b8118893306a424443fd86ee0ff21a4c4990692105246fc1b7091610cc23f48dd85aa08dc1f648d18f8a032c3fc448185b61202462c2db1189231e0c283f4885f0f2420d43ff885e1232075c0eb07fd230e1ae80de914f02d406e80ee91430bac461486991a223da433c299091520a60c1882886370dc418d4295852a090223fc2ed08fd218e0ac815e90c30fb446f812e893f0ad424f40e781ba039a42fc06f05d621760d88167917e024a075c16701d604a242dc2d90322023446f80c48cff056433f44d583a21352039c03100e519fe0a7867e90b3235c0db485783a208fa08fc11f004609ea429c19b033a18b214cc4f1010d0406080829890a306640db482f87da20ae41784ee81ff03fc00c44e185b60744415827481e7021c0d380f28373063c16a836707da13b40dc84e090830f1c420484d83360664374484983a208ea420c3c3063120e60cc88d29067031402b839304f520be21a81b6905b01bc175809290570b0c11d44b983a209ea212c3e70849101e0d684b884bf070c12f43fb831a13821f9c2f107f50efe0d283be825f06440974113865e044a122c18507e5008e0118244806b00d420340b1804602c2270c2d709c120a616b81b511ae13823c9c4ef086a11ea1fdc1ab07f50efe17483be8f1b06040d8478b85ca0be2205c2e1059a0be2147c28f012500ee01d802108151e1617c878191e60fea0b1c18505a104be16c808e825b04bc0b1812c85370f2414d477f8f021dfc3c247818f021e4c064878c8f03034406b878a8eff1e04065877e904f0bc404a481785b206441f647a7830613423cfc47109211e261c2878906fa1e9c3cf4789870a1e223f0c2d909351e9e12587a689a3021c27884d08817102c03047c1861e0062110c1c5038e08823ddc31106e513ce17384d2867f0cfc03944e7833a06d2200c2dd03261002089c11301591386022808e89bf0dac1b7831889b30ca4193827487df0fbc1afc35f058907861b882df04c207440f0827505fa240226bc2e507ce0b3419a44d584c209da22cc36d06d20c621d0c3a1074a0c6210dc2e5043623cc17c431386260c241d84353844a087419e81ec8437069422c41e186a6078410d429585860afc14a44d3812a133625082f889970b941738650840b081c10287f8898322843f08211114d12fe3e0886901a220e225ec371047512e61e484b887c305541f043498692030225dc2cb07ed12e603e813e880706ac17883dc82130424182439d831a0b3c1ce83cd09de100a243c3e7077203dc24383fa812f013404b446d860a11b407340f3896203ca195c32b015912c622b8476895f0b1c15282f488b30b9422c40e981ba03a2201c36705aa0fe2196c2d508050c1e196830689130ba424444ab87260312253c19f07f5127e15f8240893b234c1fa40bd876a01a405e449b836623241f6448184f20b0c120409783460bac03783bd012e04ac22fc48108bd12661a280c084cb10cc1ee405584ca015224bc3cd096112261db83fa890b064416c836307d90f861cd83e089072434073447f86ee0f72157c2af04d90b46168839707e911ae1cb80c488d323741fa4465866e13da1dfc3bf07f511661dc83fa859f061c16780450897017c048444980d20ed409f4325864a02b2222c0ad01560c240048072888300cc0f3443f860a11b4074434b80ce0472198c0fd027d0a2601a834b00e50a1603388c4848b0cc4057423f847e0ae412242838506) (ReplayFast.packedGroup 6 0x154c2bd81ef0a220a942a385c108a2149c0e28057117915ee2cf85c70a660b340cf82a90ad7060c47d4527912e019c0f785cb0a4d118e23f8463010d158e0bf891a8aa7167c29985c70552158c25384f70796154c20582a30b8d154e29985c70b3e225c0cf85c5054e154c3c245638ac6171c299859f112e1714153819f0552154c17c84c3086615aa2b1c3b70a65154e16685c68a67225c2e7859f0a66171c12a82308a9f067c4904549886a1f7a2a3c4f108660bfc2dd84a68a8306141d7452d83062472257c7ad0192035c441431581b203543e2430d91e612ba0e2c30d062a07142e845198732259a27fc7f1019221f225ec80501962032102c20509810aa617282e70a6508f60ce892084630b3411841c985960722118c183115907260c288ac801f17cc00781c9097a158c0438518839711540da41c98552167c0c1800f0bbe072426784350396139c29641cb8552167c0ac854083930aa416681c9038a08f416d82e30bd60a9417c400f8b3e060c15482cd001e08c40e5885109260f2c2cc4231801e08c42cf818305520b3420e854710a2152427f83fb008a235426287dd0baa020c2bd8155100d152620e800f04620b342a480270baa153c3df84c48a93167c0c18547083a100442885490b22011415288128a8f10742cf82cd091a124c46a83cb117a015c3ed400f8b3e060c1668815098a133c46a8435117a0fec42880570aa613fc0c9800f0a9203f40ad80ae89ff151c0aa84e709fd154e15485528fbf053c0af45f389e2130c245845d11aa167c16682a9030622f440a885100ae072c20e87da8bab009c2ea859985c60a6e12982fa8397071c0e585f30b320bcc03e829a8fbb20543ed85f3004e16623edc1c7038a0b8c17d82f9113a0a942e588970b8114b6154852c8fab0b4c1cd88ce897b0b7c25e45c783de225c2e3426f9222125c13741f383e6222c3ea40f381ba013407945db9192139a100c193023907ce0f9820104162222095c0f702960ef4095449d830a12722e8c27b075a172e0e281cb05ba09da132c1a904c916ee034891e8b63054c0af45a589ca205a2cfc1ef112e167a25ec1c9038a12f22b5c48907ba0ddc2b545278552172a104c93b09d907d645181ff0426082444d41f183e207f43ef41ef8a4e071c0e281f50fba1f940f787ea83eb071c0e285d1038e071444f81f51151149e2d881c7038a1692154c5bb038e071415485270b4b080c3ec81f70fb5080e10181f10fc5149e3f581c70a4e07bc3f24527838a1f72154c5bb038e071429385a5098a16c415485d1840e07ec44c45b184121f822d2c191038a1394419881706c608fc28c85a505ce0c743fa85d08a4f06440e285270b620c7424684e5102e0d8c419823f0bb520ce2dd81c5116220cc3f0889e92d7026c04e816a90672354272812f0472205a2e8c8330ba116ee44b85ba92b70b8c17c491d833e06d2458c19111aa139446e812e90672354272883310c1225e0e281c7043916ee2e382d90b76225c17d82e70a21225e0c881c5098a23542728861018a015c1c9827b116116ee2e382d9123a1314171825305f216ec44b82a50b8124760c881c511aa1394097881711ba0d8c11f85ba8f5f08d411987ae91630b442e048978392071416d823c8fc3071c0e2820f03fe225a1a5c3a70695104e0c887e084fb0b6c209827c8f17067c165878a915b067417388fc8feb123424988d509ca0f2c20280c48fd31fa43fa88b103f622da3fac1ff041e22b23f4c7f50fe207dc3f4489d840607dc44e429d90b222f20b7c29d081504ee172895b094d00d60b6816f005600d409d41b1923a06c213ac2c3057209d23c0c2e50f0125a616d827492cf0b6417a84b50189245e48b815e8f1706143c58785098a133c2728435118e0f440da434b81fa056c1a5496586e210740a049638152007248dc2a908aa246a4b0c1ab091122360bf842e902b0b8415182f88fa7062404647ab8f562052358c1a90f09121e0c186b0834b0694243407f830601fa3c9c79306590996172826505f11f460c783f48443063404741db8442076c11246b1831a1ac203fc07f011d07ce3e881f30fa5222e44581f511192556451895492bf060c47e49558fba25543f9495d85860ae413c495b929613da3c0c78105f5099613284c292b30b942534957833e1092358c1910d61254e0c1808e9147254c45181f5115d25560f987e492a70804105889891670b24163874890ff0cb4317487785960b1c3ab4865917e23fa421c2a3054a19923c2c2e50f0920de16f823a906b060c2734741854e1d02418c6470f930fec3074679834e19e23ddc3090f750c760ce81b682eb05d418e47c1803e09b22dec2a7054a16f20edc7c103b51efe46a83fa8f6f22a445982010fd512862508092899b0b9c2668092818f031c06787bf0196035c3db40cf818e036406787b68f7f1ee40688830818f1efc3e480c701a61eda3e4c87701921f523dfc843106e03343df47bd90ca1ef406580d70f911ef63de80d11069219643287f3019221fa4a8c2a3054a1d4a4a7c2cb059219824a6c2cb05921d3a07fc8db01fe05f24a5c3cb05f52526464815e928f0a94334482b830a20ac46348d382c60614469494585ce06744a1c2fb094202524a0c14f0c1924fe0cd847b11fe186a49ec2a50cb5134e173819d09a524ee1e582a89273))) (q (ReplayFast.packedGroup 6 0x12cc0498449051513f60e1826e89bf16bc14785f909fa13fc27884df0a4913fe245818309ce149227ec155029e1614190859689f7060c42f4379835a0f0c20d435b85ae01140ce807e81c70fac0f5817902da038c162835b11d1052e07b814b104505de1bc817688d314942d784690306139c27bc48b09e2137e0438570851f149414785ae879f0f3c1fa44b7854a147a258c2a50b4d127615185f087bb0a8c15285e287830f041ee4469828e053c0aa85970f96161222cc37b050910660e181c105ce106421d4429829e05542c983210b0110660b083ae880f24d419643ed83860704173843a87a317b41e4c2e1037a070c16385a907920f5c26283d10f810f5e0e181c105f20f5c2618161068d0f5e0e181c10396059421d43c9838606fc49c88e50a4d0f1620183c18496209a115c22b013d0ef643082d9085109de032801903ae09da061c00901850ec61cc815505aa12721d0c41900e90d0e46c8155129109be1cd826e863303f40ad840683d307440f4839304ea241a18bc39307da0d8c27042fd85fa0282187c3fb0a990bbe0c284e6855313c422b848b09ee139c1ea84a6851f0b640e181c107ca0bbc15984350a2109ae0e181bf00de0a3425b83d7105908e61de81a300de0a3a066c8930ff20334441420181fa080211ac1c103860cd20f4c2db10b6015c20b41e1833e06143c582cb036a0f541ed846912b10036006876883b700341e241c9801a0d0a0d7c00d0781065e00682388287003426f40e3801a1efa032c00d00c9035e0068458819700340f040c1801a0e82052c00d0631028e006814281430034154409f801a08d200cc00d0031005e0d680c0802b019c009c7d5058610da007c37701e50036006853d05c614e429b819b0a6a060427d804d118100360068385070616f2006c00d0142003c00983871109003e006800f06fe005400b80c90f62092c3fd4017813e206c125886e802b028404f887b003a03243f74013801a003e050809f097e003c44080c90fed003e06b80cb0f99003627f80e307d2028400680a30026027c00a8387083a1dfc06780c70f7a005c0c9815b035e003a00bc0830ad617540e48081014202940ae801702da05141da815f0b06122c278843312b207a200bc3e9061e00340098017062e005446d81970af607241d8858311f2076a0e4c15f091613c40e481e98af2021c29741c982be122c21981830bca0a9c172832f06ee157448a854481c713fc1c383630142027c06780e303d2127c2a8826b02be122c27885750392094c260856084d716842a540e3813e13fc1c380a1019e0e041b185290a0213f4071850902be1234272851502c6147442b852304aa14320f4c4ff070e027c05080cf0792057c24584f10aea124c1e5848d09ca23540ce80c703d2020c3de8861018a0e4c13580870a8a23142b341e9810e15a40f4856e87930e042ad85b30962021c231855309e216dc20d84c3079216b416585908963156c2a5858b01ba01340d384b1010d16862d983670b4115462fb855106ce176227fc4ff0f5a0dfc2de44ff813e13fc3ee824b103d1f7605084ff04961ecc064882089ff028404f84ff0039038e050809f003a1f7407187ff101e03b440247dd917621ec07688248983219c23d417982f20b040f5420b900e223c11b8894840b130410288b904161fc22dec0a1013e12ba2a2c545126e15820edc1db0b791eb6050809f110e21d406487fc8907063c1968367090512be25787ad107a034443645158a2a0cb427e42338466122a05ec43309e20bc404980bd07e51f6e027802d06651f660c182cd075d0d2e179834a8fab0b6c42445478346151a27cc05f0fa90d2e03e892682ef10740bb432183260d2a05cc32109f1026604c80b88f7f0fa4434410f8312043a067c147019d1da617983c104fd158e15385628637107418d41cb83960be233cc19d0cf117ee14c84c28aa706b42a945f3829203dc498429d8306017c14e45eb83060a722f2c47f0add177e04182768b07160c2f285fb0bb70b4c02f815506b117560cf819b0af1174616583fe8b9f05340da45cb830a20e41fa45c7891a21422e2c2cb0b8306140aa85db07ed16ee16588c68a8f01bc2a342df85be25922d4c2a5094115d604385748b3f0b2c17c4599859620aa2c8c8150b5115ee0d6856b8a12154e2db84630ab50da624588fe8573243429641a5830e03740d242878292057a141c283050e213a0f4c2cb102905de1b4817703d60ad415f88e902e207a20bbc16d02ee23a415c81e8878b137c4784285878a0a42101c149126507d61d3828483e307d44aa820303e21f622a3c29f11c1047607e815b023914ce0cd89368a4f0b8425043c1878a0f0411a43ff830a20ba1acc18307fe14b2148c2f305210d0646a84e510c223341fa426f85a6017c1374239868223a41ac823886870d641a182348a23061418e44a1858e0be201dc861007604ba17bc2e709420bda07fc8f102b9003e00780fe89bf003c4204065801e019222cc00f08b1078600781e08743003c26f4319801e0e82154c00f120108e600788f6846b003c18c4019801e0062119c43308fd05ee42c808e823305ec0b8811883df1dac14f8768838b07140f7880b046620220f7c2370472227a0e2c8b5102208d4452400f8b8e003c0e241c7859a15aa0e2c5c70b3e071c1548533112e) (q (ReplayFast.packedGroup 6 0xa3e171891111aa13142d4420988d60a94104428d920612ac48241c3898a133c21a81c2850b053c2e5426d85ce250a135c2a50de109a631481630c5d095e171816081b30364066423d854a192211ac2c70592196a118c253061a11fa10cc37501e5080615286c082f70a9447d4121830605ea072c46f02fe066c06e80e5119501d603a8121000d072648687de8387061408684e681b303643e7400180021f6a01dc001007502660008098800f000400341c180020cca0dfc001084506f60008426832f07341364173862e0fd20b4c48d0fbd05960cf818111bd058616884b50b510536129837712ad050643381b6824f0a64092c48b0986138c0da811d8b3e0f6c2dd40e3833a219404340c983560f9c2788433024e0c1205ec24b0461001616d81d7082d000e22884c309c604bc46e82fa8003000405e8003000a0a8c29040058006000428583c50a6202f400280c9096d00160018001017a0b340e181c1092610d41e582e305360acc17d851707ca0954295850f019612da001c001017a0b340e181c101c61484002852b07ca000a071c0010a16060c1e28531017a0b340e181bf03820b84205843b07ae130c2678165028e12cc21a828d127201a41da81250a0a06b4198842f0a05001605e82cd000a256c000850b078a14c4267843501931f7c1a58504800b00041e28531083a000428f80bd000a0b8c25040058002142c1e28531004e14142a484ce80070b8c21d4001817a0b3400183ed07ca00042da80bd059a1064001c0bd05ce0b340e181c1000a03241f2819105660cdc11a83cd09da131406284050006169a064c005000202f415285e8800b000405e800507ca058415385c90192021c2bb40c9800202f417382cd08ba13c446a84c3011a015c48a80c8800b000405e82e7059a070c0e0833709da038c0028393018a0474140849c823b00040e081c3017a0b34173833709da038c0028393018a17c41308235098a0a9c2e484370191038e05e82e7059a07040e182b3079a000402b83bd0fa6019c2c34005800200140c181910b69001613d81c1038602f416682e7066e13b4000800506c6205c07185dd03a210f42e48261054217c2071c0bd059a0b9c11a84c50535001605e82cd05ce07040e1895d046a131419b84ed000223bc002881701930a6c2ee4005817a0b3417381c103860acc1e6808f046a131417d82370b46000e0e081c3017a0b3417382b3086a0c72000c11d019202f4166800107da058417382f9098a23540468057078a0014267843502ca098416e8279074e000c2c44005817a0b3400083ed083a1e8a000c0c9023a098416e8001000a0bcc09484d90282077c1cf814d05220a14071414d832e0724149414185e605b40b981eb07de0032094c2f304c20b741f4814111d20e8c0b68173001a0d7c0f54005823a000420082dd019202f417383c50b120a9c2e6800500ae13542f085b902aa0d6c2aa4005878a10042c48189017a0b340e181c1011a114446a8347091a0594001c42f0b71000620e814d0192047409480bd05ce0f1416682a70002173406582fb04a61782000c19d023a099c0648281017a0b3400280030002130c26284cf09e2235421a82ff011a10bc42883a100c1053620e83c50b7104a60c1818905ba07d42be411d817a0b3408e8161030605a41f6411d8252047420e8200823b04a405e82e7059a0be426288d5011a015c20e80bd059a0be4262801f078a06f40e185b90bda0f5c27e826d0b120e4c0c9811d0b3605342a14129817a0b3409487a307d904a605e82e7059a04a40e081c3056610d411e8169896202f2094c0c9017a12c41008027037e1e6c0de879702d2059405e800300020c0c18082a7054a16fc2c782190fbe053c3c387a509160f4c14b835101a204a2100c3c5061e02f2064c0bd05ce0b340de81c301920f741f682f902c2131426788d5003e10d4046805704ae09ac13485ab0bc60f5c428826d028e164c1c9820084d702f416683ed02c20b9c17c84c511aa023402b8165099a01a42678435003e130c25981c3037e09ac49c83b5051e169c2c783d7085e06b40a383310afd0a3e05e82cd037a070c1e484fd04da16342be83930326047212bc0bd07ba0f142dc83d10be9032605e82e7059a03242d58183033a10a40da83d7091a0a9c46a85c3011a015c48a828e819302f417382cd054609ac1f6816502c2032447d858c819302f417382a304d60b341f6816502c2205426784350892131446a808d00ae133403484c7086213241c6832108d210bc19080bd037a06fc04281470a76129c064859d069e08541f1825707260b7c2d140c9837a06fc3c887990f2a1e0c06480d1043202c43c744a7837e113c3cc446982c2059405e82cd11f615f2224c3c50b72166c21783210b110f1605e81c30382135c246854f017a0b9416681c30382135c26282fb08ba13d41e2850a861f0a942f642ed85ba02840a0428f861e174a134c5e309fa160205ec28f0bfa0bb42d7828f0bfa02f40a3852509ee14b205ec5250b5e14fc0ac828f0bfa060c0cf885d0a5a01a42458433094e12241da83b90bde165c05e828904d10ef60e181c107790a3e2d784df0bce0b4c23485ef051e17e40de81c3030614940ce829f0a8e165c0d684fd0b0a064c07e815b08921144254808d04da015c1c9811c88930bac0e181bf09e2) (ReplayFast.packedGroup 6 0x7c0cb8836809f067c0c683e701ba097c05d848b091a024404684f1086625ac020803f009d012e0078193008e0c6c33a819306361d8c071871c808f011c025864d0e9a0fec22882990de9012e04f865f012e0e7c0a78909013e053c0ce800f00960db420080a50ede151c3b84097801e027c19080530ede0db4169809702b21a1204bc19d0bae06040da807f06b2122c020803f09e210cc0278706809710744148772801f003c023869f0d5e186402586cf00eb118c34a404b883a0b7c02f83930d86080c13786a5004e1b22023c6af013e1af2007c0470c76011c007804b00be05a2025c727013e1ca2023c04b001e011c326873700ea017c3b182f1034a1bd203ac00f008e012c32687210dea1cdc07b81a300ea0d8c04b836d05e20ee41e284f507f9025e09480970eb501d606e874d01ee068c0c3812b0eb600341b683e70521011e007804b00ea011c02fc371083a05dc18d82ed02da0dec20a833b0711011e025872100be011c02f804b0dd20fbc316404787ce21340c381b3091a25ac24584f1092a03ac465864301f2011a02fc05f0e3901d61cf809f0cbe0fbc095836d001a1dc2025c04b00ea1bd2072c0b1047d01d603a804b001e0b7407a83710c5a05540c382f10a5a0d6c197848b00d213c402a882701ca00240558103836219ea07ac075009603d203ac04b001e028438e404b801e028402f804b02aa0ab2025c00f0142017c02582d680ab040c03180548097028402f82330f19011e0c388270116242c0258047008201d202fc7630cea05540ef400f801e017c36d87210c76077c393405f80be003c0a5405f830e003c39080dd05761d54326873707360b4c02f81a301ee04440c4847908fa111c18283ab0e9a0ac41388371052d0aee39083d681470c4c0b680a2801f003c393863b057605a60b486da857718ec20e81770db60aec39480f305be0dd4193400f801e112437a41b18496258a007c3c303620ab400785db0ccd06c63e381870ec61de40aa81b0878710740bb81ad004e0f0c1e8837101460b7a193c32703b5028e24f823f014609fa1ebc78d0916123427888d51222021c33343d187a2027c3aa844708c90f463b7826f0ee10e7e39b809f0e7103d637a80f50e0d0db63b1809f0ee503ae0c380eb0f1904a620e8128814310740bb83c301410b5e007864c859f003c30242ad88c61932148c6af088e10fa120c0b1065608fa0a4c19b029213420ebc0a90c0906be0d984db033e1c72072c23f0482075c116801881172354110808b055a039202dc05b00e905d60aa842c82d3118c398414b8e1e052c37440d782fe219c217409f813e035c38e8695033e24da07ac19f07ea1a52048c48b091a0c1446a846f01ea024206bc09f0a661b3c2318168813f107406b809f0dd21a540ba86db0802029438787150a8e18b20bac6e90c5a01141fd845109e220b438a800d08a61c3a04fc0d7013e1a9430c841d02ea1a7c20080a50d86151c364417582561b2400682910d8500360bb841d0019027e06b884d059d00361e8809f001a06bc1cf8174859f19fc41440d782ee107401380530786028408280d70e2a1b6c167870e820b1a7c364826f0d85035e02982ba814305dc20e82ed01420db408280d68577066c1f683f50c75077e1eb8086814b107422c80a482d314cc30c405382ee10740ef82bb078e014a0a0c183033a0502090c183084d027616b81208137060c04d809d0b2a05ac0b441898312112c1cd890e88cb1d6c225849709f1108e06e842288a71194229844a88cb017c2324073835a23b41988073083511961cd85f287a309841e844498c5a1c3c36d81551222235c41a4447808a1aba217c4e7036a066c316410582860412137c25b053e09ba216c1590cf9001e00380608853026c04e8304859f13e424b82ce884f056424a442582b206ca211c4830212138a048c8d1012110660cd85ce868306441a0404f8932013a20bc15911a5101e1f3825b08ca12221fac155105103ae075848a87df249449143ed91ce0fea027c90b104e0fcc027804b077201d20e4c3b903910cf6112833d04390fa6027803a87c70e640aa88ea87c306640e543dd859624ba0efc41d02ee077c1e1c30907b9014e1e1814301ae014a1eec37b03b50f5e45f878c81cf02a407343d385c6115414d430184a60c021dfc3bf093218821e7c3b70d6107860c2819f05ca1e2c0f08125091a10cc27283cf12b10f4616e84d902510f261ba80d880070644164800285eb0a9c17a43c583520f9c40c43bd831e05821d7c37704aa10921d2c2e3068b238c14d4073868a01ca1d1c87f0c110e86171829a829b0b240a6435f834613ea14dc2c90535027e20e809e86b7067442e434f83060eba15bc19b033a189a0ecc19b033e06743184101809a13ca052c41d02ee064c0ef80a5056e07641b680d7035e04020e5c2cd0306072a19bc09901e303c412580ee83bf064c05281de86670fec359431d83360c72003c447000d0c060d38300863b0d9c2e8425f833623fa029c193074a0762021c0c50086014c0308395085a097a18bc185080d0c3e0c88160861b0c543fc40d985e60f82066c0cd01b21f5c068887886070b2c16487088523239c488409f82ee06bc04f837b05210c06026826c83eb0b740fa42b380ce2412149c261052600cc0e742a1863218fa14bc1cd047d)))) (q (q (ReplayFast.packedGroup 6 0x9540ee8214808f066c0e34045876e1e12020c2e3038d00be028809880530a8c0e3402789ca05ca00fc2d907ca0da420980e100fd006e16d8276802f0d8c4774011802e0044326801b00821d8a008c01b002219dc33d82cf0d15004600783b30036054c0d7848b086600443be847f0e35004600d8153001e0ecc0d7848b086602440a9801b001e0ecc0d7848b08660044260847f0ce900460a9801b001e0ecc0d7848d0916004438e862d0b4a0d8c07284330806054c08189168037006c00bc00f002d006e00d867b0d06066c00783e30d11006e008800f003e1abc37a87610c9a02a406e83e5034e009c0728029070e0e040ab80470732013c24f81ad06f2106c1e381370036012c18540298022039432686f5009a207a013c18706c60df41c2836f06d611b40ed8918803f054c0078011004e039401786cd0e361e342478431093e007c1c0804706f206b406c841b0ef60ed41e3810b00961dda00fc027001e00bc36680a902a6007c014402f8022009c0728153005e0e1c1c08047008a1a540cd83e2808b06b400880e502a6003c1d980a9009e01143c6848f0862127c11f841b06f204cc1da83c7026e012c39683df107603443e1404b847e23bc0ea822a808f0e1c0ae804a805f009c01780470d2a130430c4047835a004407281530152211c24f827f03d604dc1bf84ae808b054c316819d122500be0138153001e0ecc01480a9005e1a540a486a480530044072815d108d009e0a9800f076600441b1837d070a0dbc1b581db109a06cc246846f004e1b34073871a804f054c00783b300220dbc1c2837d06d6076c42681b3091a1394242401f801e19cc38d81ad00221b3410c849f03d5006e3e1886b01a220ea008c00f003e0e1c1c1832500221a2433b867d0d0a181433d867900ea0f940c5832d06ce0374271810910e1004600f832506fe0e1c00d8011001e009c02280d30fe21ff412587b2804f009c4238097015224a4014401f801e020c00f86890cee19f434286050cf619e41f2818b08460cb200fc045014e033c14480d301aa1f9c3f68223003e07dc3f94045808e054c397869f0e52011436d408380360044007802700ea025c49483b30366122c2198083009e111420f80cc810702a4048404f818e0a24423801d107e0e0412388448037051c008800f01060d341c3838306fe0c940138075012e24a41d981b3091a1244237836102ba048c01480a9003a1f1406d80b3003607ec10388550646212a014c6cd07621af200dc0a910e21f1443a883d009e00a419c84a3094a119c1c880bf006e006c47a40838022020c0078289083e088c3f4801e812f1abc05480468107004404180b1012d011e35780470e99025e007841f040a089400f4083801e051c008841f0105024634a847f0d9d013e00780a9003a096411b804e810712bc03ac6890cee1a0c34283170cf5012e06387ab0512012c0548074809f061c05483670ec21c6c3c6879f11e900e63f687b703fa1f8a017c1d70c31007e3b686b50dfa1d9c3c9874280230044007801f005e0e1c19280390106055c423820b01521af2017c01f001e013c05880ad01560c2400480390106003c0ab802f043e07cc3b686550ece1d0c16a85c081071c9c0ba8026809f007c0078039018e0a243d58075002e055c054804b88420072023c6f50ec2011606e8482807319dc0258684804f1cbc34f87290db60c5c393401f82ba06b4007801f070e0c941bf802703d623c415e82b5026e02e4048872d020a011c01c87290db60fb431d4039815221cc41d881d01da040a00fc15d0022003c00f837507020dec0138097009e027c0418081013600e40588113044a071413d8044813f1a7c36d80f30c75025e35e865f01e61c1a00fc15d0022003c06c80830102051c00b801f0136012c01c80b1022602b411281c504f60c24022c1ef03ca07c201cc0a9008a0a2401c809704460a0c3b5404b8d120d9c025409b8d9a0d0c35740458152011425f82371002200c06887a8809f19dc30280f30cf5007e32f801f0e99005e39786db0e4e130431d4011801e013c3dd837d070a004400b80390829011600e80450979025e204801c8023013c1c2837d07d6057407f81ad004e07ac15e82b5001e0044048c0831256177a008c00f02ba0d8c025878907060cac00787bb032a1ef4098835d06e6037c1948011044a07b40f881ee80eb18640268694809f003c195838507060df43dd83630096013c0bc841506560fac063834904e604e40088195118605f2027c017018d012e34486830cfa19ec0cd8244808f1a2433b867d0d0a0e74343401f8e52035c383400f803e011c007819306361b3c03a8618803f012c00f864d0083118c37a401f8096007c02081650c590106140804b001e011c1b88115009e01040e4873a8083012c1f3819f013601040e486e88083063406e825f09160324020404f8096003c0238371022a013c231870e809f048c140804b08c6067c0c6856d036e0106169818d0916123427888d5104e242c4a9808d005a010401f805a803f012c0cf800f0326011c47c839306e2045400f804f0e7a06ec1f9404f801e056c027401f8cce19b416982e9003d013e025800f008e0dc408a804f0eea0edc15c81590d0d013e169804b05e2067c0078193008e23e41c98371009e1c5400fc29f04b6122420384f5044e) (q (ReplayFast.packedGroup 6 0x1aa2001c0270052000400182e700fa0c3c3a4400391660b9c00185fb00a1000e0528041054a027a000c029004e000c021802d00020c740c2894f03c2187418c80ad0c19000601380290006013c1338043005a253c0cd851303c2198c18c863f029e01fc309818510a2123446a88610042066c0a788eb072a104c18f848b06a211cc06e801f06ca00fc07d80610132110c0778001037e0eec096404f808600b44a7819b009e066c1718074809f196c0f088d30cc6053c1504043805a19844a7819b014d00b605281f5046a00b449e819b05c60534059402d814a07d411a819b05c60be4261843308fe02ca001c0270c8e00a4016864f009e099c327819107ca0b2417182290742000c1a384c511aa139404780430119013e3238649047a11ac27484ad072e0644164820902c21ebc157402d8c8e02940fa8651099608c4324402780d600b40148027009e069c173805b030a049a02dc0e30d95013e02781930636016a013c06b005a00a417382cd012e1d740c881610ea6069c026808709e61174013809a812f064c18d84630ebd016e04b805a80d700a4016806b01560b341a780b104c20b6c03382b304f20e4c0268087128a1174278825509ca122c463825f0d6d02c60438183034e0b9c278848b04be049415286c48157013c166834f014a025e231808709e2122c12f82a50d8d01ae016802900d602ac04b809f10ee0a9402040ab834e013c04f82c7054a040204fc4630eb101ae0168029014a01ac04bc2cd05b60984159804b012e021c1a0845c812f0a9c3a2406b814a21dc173804d010e117423084f111aa139423a84c30632121c046808f00a2031420287350d5600be27280c5102e0c7c1f28021034e037401f816b06ca03bc1c5802e80a316a43ab402d805200b4325819b00a20b340c185eb036e015c246849309ca0f2c027866f0156025c32940518cca210c16382e305f2130c262843309ca11fc0b18671013e19ba016c02d04c202ec0588067056610f41c982cd0336060c171859911fa095432b402d816202ec016806b03360b8c05f80510632059405940bf854a1852028c2e3128e0614035819b127e23f4245848d08e623540cd85d110560c7c0c283db054a0e5430a86410bd6254c00f80dd06ca0144010803f066d02ee058864f059602ec130828d05b60d0432284c5012d02ee0c882570c9102c605882cd03360dc408a80a505c602cc02382a502ca1852059c66b030605ea058c371022a02943248651047a0b1c13280a506ee1942053c25305c6257a03ec299000501ae16582c70cd1016e0d380b080970b34020c1a7020100b60cd80408053001c36880070d1a0634166861f05ce155c0ce802900d61b72014c0070c3e06741738029000e1a3430f82e70aae1b6401686d700961b541a283fa8097001c30f819d05ce032c3698049854e071a016c19d059a0b9c15285a909a6072c26684c5005a053c46a805a800f001c02582e7059601f40ce81e1030a04940b084f105fe025403480a705460a9c059804900ce056c042404985960784173818502c2067409284f105fe02540598075009102ce0c287130aca1c34029831911aa171c37240a7814e001a03ec00700fa0a9c13580b30dda0acc37781b90d2101f6003804b05ce0b2c17c84c511aa13940c8808d08d61bc40628393102e0d8c02b869103721204377404b8596188c0f081850c6201f402582a3054e18ac3128319051a188431380ad87a62142025c04b05c6167a025c06705960784318818507e2131426484cf09ca0e3421a85bb07ba0e8c428839306c6189c31084b904860c640af8625039a012c315407d85960784318818507e218a4134816109de0b8421a862b10a20c64310406b824a058427882ff012a014c46a83cd091a1314277811d05dd014e01683e901190126029804903d21bea029c02d030a1b8c2af885100d6123446a803a8093098403382b3087a1b841c98284800f001c02482e700a61bdc15182a7054a1c5c37f871105661c24181807d0e3e0a6c12984cf027610d41ea883480fb0acc384819d06321bac0a788290d2d014e02980b305460a94386809d06421c640e486e680a707d4029826a80db0b9c27884330781014e05281f5054a1c4c16682a503ea0724372815b00fa021402b88bd06b211441ea8306809318bc15182a50c5607d43144007815a02ec02986f70e2e0674003871f059a0112003c2cd033a15cc17382f909a6133426184c500d200b4036806f0966235437580fd02b606b409f8049017e096c45e89530042001a05fc3b505160924127824d066a1e84207879c80a71f643798053098620540b782c90de2013c377405389e210cc41689610dbe014c37c40bb8c4618bc31582e1017602fc17c8045099e18c421a80530fbe188205fc2c9058e189c0278628817706640ec80530c4102b605d82e7015a1f6405281f505ce0a042ac86f10df20b1c2d481ab043613cc26684c5005a2354348805b831a088401f808d0042016a05dc6230c5e029431881d905ca072c0ac85fe81670a8c37940ad815a1bda058c2e7038d02b60ce81c68157074442b83f904f9029e1658540813f064c18d409d883a100204dc2a30e8101161518044812f0b8c12a82f481230a9c0e5408385460f3a027c193009d01d60c182cd013a0ffc11b88fc809f0e9c47c404b87b2) (ReplayFast.packedGroup 6 0x1fa019c4c3098a13c446a808707f61bba014c3010d21009639286ef0e66069c04380f700761172010c74f06021bda00ec013000e000c01b805f059a007401f81e90dee17ec03e401d859a007401080250dda021c22d84ba804b0b34173807104aa018428c4021800200a40388722803b1bdc03887448027000c16680010c66001c01b82e30042017c32781e90c8a095417d84c511aa1394120810f0039001e001800700260084023846300ba1bba010c60f0c46191c01283a0802701441d28750800f000c01b8021006607a400980070ded00ce16682db099600cc0218049008a0dc420f846304aa018445b404988c61bb2023c4630d2101160d582cd08c60954030878105ee0ed40348294808700cc0d5809b05f2130c278843309120162019c6f900e21d1a010c2db0ca2188c16681a9008a192c130847f004213d432283410196193a010c1a9075d004e0e8833d05b60dc417e84e0800700dc00980210066010c001802900ba0e8426781c3086a1a5c14380a10d1d010e0a0819d05ce00a40aa85c503961c24151800d0e0900ce0218001008e066c29980330c15011e02e86088087004c01080370c4e184c01286130c4e097c245847301ba0adc16682e305f603c430080b50c7e0d2c041402180260764021804700660b340104047808e012407184630d7d01260c182e703b21c2c3ec815505520cbc05e8094808f0004014869b02ca1caa021c1d900c600cc313861302ca198a019c3a1099e10d44464013806e0004009805f0086067402481d1007e011c1a98225043a0cf4027803306aa02e41d6838f04c610dc02b806d03d222f449680748093010c02f80490096019403580e30b8a1ada035c2cd00e1019615385c50dfd012e0ce82e702aa072a024c2cd00be0004014807101c6012a021c05f059a010c01f81e9011d010e16680010092019417182fb008613bc12a84350c4a097c3084065898a133c21a893f00ca057a024c001005218d40cd82e30091011e0e8803f089e0872021c2550c6a0fdc32b4013806e004c02181d1044a0e0c42b4043808e118c1668042808f0b3417381d90052011c0358922808f00a438081550121010e03880e30d71004e01b81d9008e074419e85eb00ae004c0218436808f018c1718047010209542b140478c6219641538046810318940b2861080cb043431740638002182c01481650c79018615386ec80bb0e941fd403f83a208741f5826105e6241401f81e300c60106044804080971a840f48698807f0744482821d03c6019201bc037007e012c02e86ab0de2069c0308753013e021c026846108ea1a0445380f307921cd2038c1a7009a095413640618502254202ec2a50095016604386f2809700dc01f82e7059a0be426184f1011a00dc01f82e7059a0be426288d5098613c4488804a807f0004319828f0c9100de01b805d00b2067401f869310ce223202cc00100b21a7202ec05d007e01840ce80e307ea1c0a030c2cd033a0b9c030888d00d7122c249806b1295018601f800101c61c4c2e2871106e2107418d82df02ee028a02ec0e30051016615287d8807f067414e4037806e00fc04e8061051e0e8432d403f859a02640494037812e0b34000809d02fe018414786150a360b8c17d82550c52097c06e819b091612342f584730116017402c80f1007e09043018153015202dc05a81c1037a10e4226803700e21ee404087b4813b00041528638812f0b3404b809980c2256a04bc2e3008e00a2049c0010c1618dc2998028811b021c378406d835a0512030c4c5099e235421a89110b62180a025c0870051010616d82c5045a006a01dc6a911961bba013c1810849009626284cf11aa10d412f8830800f118c3b2400180c2041c0258041059a009c033826700020b8400382a3102a131426484cf11aa13941c6843504be193c28387c907ca205c3e8864706c60e4c42b82430c8a23bc0e681dd04aa089c10b82510876009412e803a80c3041c020800105c2001c151806c80970b3408380010546012c01381070642010400082e1000e0be426184cf086610d41df825f013a1942025c107004e0c840208001050202343074027820e00041708281000e012c421840b098a133c2728435004e024c12f80610c9d024e30d846b0c29009e08380010502012c421840b099e10d426288d5000e064c04983fb04be009c18d86468127041c00082e1000e01b6023860e8097041c00380010502012c04980e312a1012e0838001050201b40254093820e012e02580068083041c0038001059a0a8c02040838cba020c300408f8cde020c303408d8c2e250430682a305c20f8203ac0750d95020e4318455102901fe40a874a80fb20543ae405b8d46016c35640758d4e016e151805a80db0a8c100406b833a01b2030c649077a183a02dc1a300de08e415584cc80a7014c18687d680a7014c22f884680a7034c18a886c80a30ccc3a8404f85b625a413a823b0087098c060402d83f622ba013c6490ca20b1c041401f80a6024a000c0010052007c0138003005900be45f8418805b14cc30b4027800200a400f80030c95007e0008027005219743a580e30d75000e16483008003000400181410051000e013800303ea25340008029003e00861808028803f07d43a7819108c60134043875108ba118418c88d508ea1ccc0978861005e))) (q (ReplayFast.packedGroup 5 0x2c004805b00420484031400b809e019404b80510306007a004c00f001224dc00d400980720cb41b384eb09de11c421a80270011001e017805d00720b6401f8007065a0d9c275809308e2002601b804301d1001e027805700ca0d7c02840038022019c007804702b6047c008815b0006019c1d48007010a01ec1a9802303a6046400c803d057e08bc02c4007875206b407e8007009a02bc0058009001a01cc1e38357026a0182006c3eb058205f40f380df06220d5c0304007875206b407e8117000e003409e8331051200c419f802c801b10441e3835700a5001e0398035078e0d5c063827301860182002c00500220e141c3800f083e137400a8067000e00b4042844100560bcc00640058022019c003801700ba03f40018085000a01ec05780130031005e0088067111e1f5c48a801d1121001e0a3815b005e01bc01c8017000e011200bc02f002e136a037c081006e0bbc00bc0170919017604480790089013607e8023023610aa01fc029007e016c03e803b00be018c175806f02ce1062003c04f00ee017401b804d000e11dc22b808e80f3022404a401d841e007203ac08f00b900361308293039e01e4006402d844600b400e4061843e07c400e401785b60b642728341102e0b0c00b401f836e122c1f2842905b20d0c24688d509e2007c450401d801e0072021c08d00b500e60c2818f009d00be007804300ea006c019807f030600bc043402d80720184016808b0fc9011e0218047037200fa012c1d9006e06a4012408b80c207e43f94061807200b410681f70fcd00b6108820f005900e601c87b7042607fc4554059828601ca014c08b006e069c02e401d80c2016401484c10039007e175801e812f003c02a409582a201da049c001030a126a048c159008d023e043803680030004429400f8002003a046c001088d022e000884c8113000433f408380021a52040c0010c5901fe000871a80fb000439c407780021cda03ac0010e7d01c6000866680db00043aa406b80021c3a034c0010eed019600086c880c700043b840618002195202fc0010cbd0176000864c80b700043a6405980021d0a02bc0010d49015600086cc80a3000430c404f80021aba025c0010d850126000867a808f000433b404580021a0a021c0010d1101060008686807f0004342403b80021c1a01bc0010de900ce0008672805300043b6402580021d8a010c0010ee5007600086fc803700043b0401180020042009c17108190036020801a800f0684453400380ee0152000c013000e000c01b82cd003a0034010800100521aa2000c3e5000206e4019834b0049003600680a100b600ce16680330742) (q (ReplayFast.packedGroup 2 0x60018005006e01240008416800b000c01c82d109de10d427184f108f601d2001c0030096003c034818f008201b4035800102b201b42688070800700440078005008e000c003800b0012013c04180910f4e0142005c025063200a2003c05b030600ec02f82b702b21342001c00f000a011c0038003004a) (ReplayFast.packedGroup 0 0x1e0004019807f001e000402a80e30035)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14243 : (runProg 6 (evenMask 217) (s14243,get4 s14243 0) p14243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h72 h76 h80 h88 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s14243 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6946 u70 70),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1828,Z3207,(R (R Z5199 u79 79) u84 84)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z7618,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,Z2189,Z3575,(R (R Z5366 u84 84) u96 96)⟩,⟨(R u93 Z1287 93),(R u49 Z2493 49),(R (R Z4198 u79 79) u87 87),(R Z5550 u87 87)⟩,⟨(R u29 Z1502 29),(R u120 (R u88 Z2875 88) 120),Z4447,(R Z5978 u68 68)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7106 u64 64) u71 71),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1868 u68 68) u108 108),Z3317,(R (R Z5223 u79 79) u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7747 u64 64) u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2247,Z3680,(R Z5441 u86 86)⟩,⟨Z1359,(R u113 Z2550 113),(R Z4231 u79 79),(R Z5593 u112 112)⟩,⟨(R u29 Z1564 29),Z2979,(R Z4518 u96 96),(R (R Z6627 u64 64) u104 104)⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z7514 u104 104),(R u14 Z264 14),(R u14 Z264 14)⟩,(R (R Z1974 u70 70) u104 104),Z3359,(R Z5251 u79 79)⟩,⟨(R (R Z984 u84 84) u87 87),(R u109 Z2321 109),Z3756,(R Z5488 u86 86)⟩,⟨Z1410,(R u113 Z2612 113),(R Z4308 u84 84),(R Z5711 u96 96)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3037,Z4564,(R Z6801 u68 68)⟩⟩,⟨⟨⟨(R Z483 u12 12),(R Z7544 u104 104),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u109 Z2110 109),Z3464,(R Z5283 u79 79)⟩,⟨Z1105,(R u45 Z2383 45),Z3868,(R Z5522 u87 87)⟩,⟨(R u29 Z1472 29),Z2731,(R Z4386 u87 87),(R (R Z5745 u96 96) u112 112)⟩,⟨Z1799,(R (R u60 Z3075 60) u64 64),Z4619,(R (R Z6847 u64 64) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6994 u70 70) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1833,(R Z3234 u64 64),(R (R (R Z5208 u79 79) u86 86) u87 87)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z7688,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2209,Z3613,(R (R Z5410 u84 84) u112 112)⟩,⟨Z1309,(R u113 Z2506 113),(R (R Z4210 u79 79) u96 96),(R Z5557 u87 87)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R u120 (R Z2887 u104 104) 120),Z4467,(R (R Z6166 u64 64) u71 71)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7311,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u45 (R u39 Z1873 39) 45),Z3323,(R (R Z5228 u79 79) u87 87)⟩,⟨⟨Z894,(R (R Z7769 u104 104) u108 108),Z894,Z894⟩,(R u45 Z2297 45),Z3707,(R (R Z5455 u86 86) u96 96)⟩,⟨Z1382,(R u113 Z2554 113),(R Z4246 u79 79),(R Z5620 u112 112)⟩,⟨(R u29 Z1568 29),Z2992,(R Z4530 u96 96),(R (R Z6717 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u39 Z315 39),(R Z7523 u104 104),(R u39 Z315 39),(R u39 Z315 39)⟩,(R u39 Z1984 39),Z3420,(R (R Z5261 u79 79) u96 96)⟩,⟨Z992,(R u45 Z2331 45),Z3761,(R (R Z5494 u86 86) u112 112)⟩,⟨Z1414,(R u113 Z2616 113),(R Z4324 u86 86),(R Z5718 u96 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3044,Z4583,(R (R Z6811 u68 68) u108 108)⟩⟩,⟨⟨⟨Z512,Z7552,Z512,Z512⟩,Z2151,Z3505,(R Z5296 u79 79)⟩,⟨(R Z1119 u24 24),(R u45 Z2394 45),Z3876,(R (R Z5527 u87 87) u112 112)⟩,⟨(R u29 Z1479 29),(R u120 Z2762 120),(R Z4398 u87 87),(R Z5769 u112 112)⟩,⟨(R Z1814 u103 103),(R u109 (R u93 Z3141 93) 109),Z4667,(R (R Z6855 u64 64) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7017 u70 70) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1837,Z3243,(R (R Z5212 u79 79) u86 86)⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z7717 u64 64) u108 108),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,Z2235,Z3617,(R (R (R Z5420 u86 86) u87 87) u96 96)⟩,⟨Z1330,(R u113 Z2511 113),(R Z4216 u79 79),(R Z5570 u87 87)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z2942,Z4488,(R Z6423 u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7490,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1924,Z3333,(R (R Z5234 u79 79) u87 87)⟩,⟨⟨(R Z934 u86 86),(R (R Z7781 u64 64) u108 108),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u45 Z2307 45),Z3715,(R (R Z5462 u86 86) u96 96)⟩,⟨Z1390,(R u113 Z2558 113),(R Z4251 u79 79),(R Z5646 u112 112)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z2996 u124 124),(R (R Z4536 u96 96) u112 112),(R (R Z6743 u68 68) u71 71)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z7533,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u39 Z1999 39),Z3451,(R (R Z5267 u79 79) u96 96)⟩,⟨Z999,(R u45 Z2335 45),Z3765,(R (R Z5510 u87 87) u96 96)⟩,⟨(R u60 Z1422 60),(R Z2651 u56 56),(R (R Z4350 u86 86) u112 112),(R Z5724 u96 96)⟩,⟨Z1749,(R u60 Z3056 60),Z4596,(R Z6829 u68 68)⟩⟩,⟨⟨⟨(R Z533 u12 12),(R Z7560 u64 64),(R Z533 u12 12),(R Z533 u12 12)⟩,Z2161,Z3531,(R Z5302 u79 79)⟩,⟨(R Z1170 u24 24),(R u45 Z2398 45),Z3880,(R (R Z5535 u87 87) u96 96)⟩,⟨(R u93 Z1486 93),(R u120 Z2774 120),(R (R Z4403 u87 87) u112 112),(R Z5802 u112 112)⟩,⟨Z1820,Z3158,Z4687,(R (R (R Z6862 u64 64) u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7089 u71 71),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1847,Z3261,(R (R (R Z5217 u79 79) u86 86) u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7734 u108 108),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2240 u108 108),Z3633,(R Z5433 u86 86)⟩,⟨Z1354,(R u113 Z2521 113),(R Z4220 u79 79),(R Z5576 u87 87)⟩,⟨(R u29 Z1554 29),(R u60 Z2959 60),Z4508,(R Z6575 u108 108)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z7496,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1943,Z3351,(R Z5240 u79 79)⟩,⟨⟨Z953,(R (R Z7807 u64 64) u104 104),Z953,Z953⟩,(R u109 Z2315 109),Z3733,(R Z5472 u86 86)⟩,⟨Z1401,(R u49 Z2588 49),(R (R Z4270 u84 84) u96 96),(R Z5675 u112 112)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R u60 Z3006 60),(R Z4551 u96 96),(R Z6795 u68 68)⟩⟩,⟨⟨⟨(R u14 Z465 14),(R Z7540 u104 104),(R u14 Z465 14),(R u14 Z465 14)⟩,(R (R Z2056 u8 8) u56 56),Z3458,(R Z5276 u79 79)⟩,⟨Z1009,(R u45 (R u14 Z2339 14) 45),Z3830,(R Z5515 u87 87)⟩,⟨(R u60 Z1431 60),(R u113 Z2708 113),(R (R Z4377 u87 87) u96 96),(R Z5737 u96 96)⟩,⟨Z1761,(R u60 Z3067 60),(R Z4602 u112 112),(R Z6839 u68 68)⟩⟩,⟨⟨⟨(R u76 Z542 76),(R Z7587 u64 64),(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z2185 u108 108),Z3563,(R (R (R Z5329 u84 84) u87 87) u96 96)⟩,⟨(R u29 Z1260 29),(R (R Z2458 u16 16) u64 64),Z3886,(R (R Z5541 u87 87) u96 96)⟩,⟨(R u93 Z1491 93),(R u120 Z2815 120),(R Z4418 u87 87),(R Z5846 u112 112)⟩,⟨Z1824,Z3183,(R Z4703 u112 112),(R (R Z6873 u64 64) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6953 u70 70),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1829,Z3208,(R (R Z5201 u79 79) u84 84)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z7622 u64 64),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,Z2197,Z3589,(R (R (R Z5368 u84 84) u96 96) u112 112)⟩,⟨(R u93 Z1292 93),(R u49 Z2497 49),(R Z4203 u79 79),(R Z5552 u87 87)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R u120 (R u88 Z2879 88) 120),(R Z4450 u112 112),(R (R Z6003 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7122 u71 71),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),Z3318,(R (R (R Z5224 u79 79) u87 87) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7748 u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u60 Z2248 60),Z3689,(R (R Z5443 u86 86) u96 96)⟩,⟨Z1360,(R u113 Z2551 113),(R (R Z4234 u79 79) u112 112),(R Z5598 u96 96)⟩,⟨(R u29 Z1565 29),Z2989,(R Z4519 u96 96),(R (R Z6651 u64 64) u108 108)⟩⟩,⟨⟨⟨(R u14 Z265 14),Z7516,(R u14 Z265 14),(R u14 Z265 14)⟩,(R Z1975 u70 70),Z3412,(R (R Z5253 u79 79) u112 112)⟩,⟨(R (R Z985 u84 84) u87 87),(R u109 Z2322 109),Z3758,(R (R Z5489 u86 86) u112 112)⟩,⟨Z1411,(R u113 Z2613 113),(R Z4311 u84 84),(R (R Z5712 u96 96) u112 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3038,Z4567,(R Z6803 u68 68)⟩⟩,⟨⟨⟨(R u76 Z489 76),(R (R Z7545 u64 64) u104 104),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u109 Z2115 109),Z3465,(R Z5284 u79 79)⟩,⟨Z1114,(R u45 (R u39 Z2384 39) 45),Z3873,(R Z5523 u87 87)⟩,⟨(R u29 Z1473 29),Z2734,(R Z4388 u87 87),(R (R Z5746 u96 96) u112 112)⟩,⟨Z1800,(R (R u60 Z3078 60) u64 64),Z4651,(R (R Z6848 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7009 u70 70) u104 104) u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1834,(R Z3235 u64 64),(R (R Z5209 u79 79) u86 86)⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z7691,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,Z2210,Z3614,(R (R Z5411 u84 84) u112 112)⟩,⟨Z1315,(R u113 Z2508 113),(R (R Z4211 u79 79) u96 96),(R Z5558 u87 87)⟩,⟨(R u29 Z1507 29),(R u49 Z2902 49),(R Z4470 u96 96),Z6350⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7312 u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u109 Z1905 109),Z3325,(R (R Z5229 u79 79) u87 87)⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z7770 u104 104),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,(R u45 Z2298 45),Z3708,(R (R Z5457 u86 86) u96 96)⟩,⟨Z1383,(R u113 Z2555 113),(R Z4247 u79 79),Z5624⟩,⟨(R u29 Z1569 29),(R Z2993 u124 124),(R Z4531 u96 96),(R (R Z6734 u68 68) u71 71)⟩⟩,⟨⟨⟨Z317,(R Z7530 u64 64),Z317,Z317⟩,(R u39 Z1987 39),Z3422,(R (R Z5262 u79 79) u96 96)⟩,⟨Z993,(R u45 Z2332 45),Z3762,(R Z5497 u86 86)⟩,⟨(R u60 Z1417 60),(R u113 Z2617 113),(R (R Z4326 u86 86) u96 96),(R Z5719 u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z3047 u124 124),Z4584,(R Z6812 u68 68)⟩⟩,⟨⟨⟨Z524,Z7554,Z524,Z524⟩,Z2152,Z3512,(R Z5297 u79 79)⟩,⟨Z1161,(R u45 Z2395 45),Z3877,(R Z5530 u87 87)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R u120 Z2763 120),(R Z4400 u87 87),(R Z5774 u112 112)⟩,⟨Z1815,(R u109 (R u93 Z3147 93) 109),Z4668,(R (R (R Z6856 u68 68) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z7021 u64 64) u70 70) u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1838,Z3258,(R (R Z5213 u79 79) u86 86)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z7722 u64 64),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R Z2236 u108 108),Z3618,(R (R Z5424 u86 86) u87 87)⟩,⟨Z1348,(R u113 Z2512 113),(R Z4217 u79 79),(R Z5571 u87 87)⟩,⟨(R u93 Z1533 93),Z2946,Z4491,Z6426⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7493 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1936,Z3337,(R (R Z5236 u79 79) u96 96)⟩,⟨⟨Z936,(R (R Z7797 u104 104) u108 108),Z936,Z936⟩,(R u45 (R Z2312 u13 13) 45),Z3716,(R (R Z5463 u86 86) u96 96)⟩,⟨Z1393,(R u49 Z2576 49),(R Z4252 u79 79),(R Z5654 u96 96)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z2998 u124 124),(R Z4546 u96 96),(R (R (R Z6747 u64 64) u68 68) u71 71)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z7537,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u39 Z2032 39),Z3452,(R Z5271 u79 79)⟩,⟨Z1003,(R u45 (R u14 Z2336 14) 45),Z3773,(R Z5511 u87 87)⟩,⟨Z1424,(R u120 Z2660 120),(R Z4364 u86 86),(R Z5732 u96 96)⟩,⟨Z1753,(R u60 Z3060 60),Z4599,(R Z6830 u68 68)⟩⟩,⟨⟨⟨(R Z534 u12 12),Z7561,(R Z534 u12 12),(R Z534 u12 12)⟩,Z2182,Z3536,(R (R Z5305 u79 79) u112 112)⟩,⟨(R Z1172 u24 24),(R u109 Z2420 109),Z3881,(R (R Z5536 u87 87) u96 96)⟩,⟨(R u93 Z1487 93),(R Z2785 u86 86),(R Z4413 u87 87),(R Z5810 u112 112)⟩,⟨Z1821,(R Z3180 u64 64),Z4688,(R (R Z6863 u68 68) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7090 u71 71),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1865 u104 104) u108 108),Z3263,(R (R Z5220 u79 79) u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7735,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2241,Z3642,(R Z5434 u86 86)⟩,⟨Z1355,(R u49 Z2523 49),(R Z4225 u79 79),(R (R Z5579 u87 87) u112 112)⟩,⟨(R u29 Z1555 29),(R u60 Z2962 60),Z4511,(R Z6599 u64 64)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7498,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1971 u104 104),Z3352,(R (R Z5242 u79 79) u112 112)⟩,⟨⟨Z954,(R Z7808 u104 104),Z954,Z954⟩,(R u109 Z2316 109),Z3735,(R Z5475 u86 86)⟩,⟨Z1407,(R u113 Z2603 113),(R (R Z4271 u84 84) u96 96),(R Z5688 u112 112)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R u60 Z3008 60),Z4556,(R (R Z6798 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u14 Z466 14),(R Z7541 u104 104),(R u14 Z466 14),(R u14 Z466 14)⟩,(R u45 Z2084 45),Z3460,(R Z5278 u79 79)⟩,⟨(R Z1011 u24 24),(R u109 Z2360 109),Z3860,(R (R Z5516 u87 87) u112 112)⟩,⟨(R u76 Z1442 76),(R u113 Z2713 113),(R (R Z4378 u87 87) u96 96),(R (R Z5738 u96 96) u112 112)⟩,⟨Z1763,(R u60 Z3068 60),(R Z4604 u112 112),(R (R Z6840 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u76 Z546 76),(R Z7607 u104 104),(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z2186 u108 108),Z3566,(R (R (R Z5335 u84 84) u87 87) u112 112)⟩,⟨(R u29 Z1266 29),(R (R Z2459 u16 16) u64 64),(R (R Z4190 u79 79) u84 84),(R Z5545 u87 87)⟩,⟨(R u93 Z1493 93),(R u120 Z2818 120),Z4424,(R Z5855 u112 112)⟩,⟨Z1825,Z3195,(R Z4706 u112 112),(R Z6874 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z6963 u70 70) u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1830,Z3209,(R (R (R Z5203 u79 79) u84 84) u112 112)⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z7626 u64 64),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,Z2198,Z3591,(R (R Z5385 u84 84) u112 112)⟩,⟨(R u93 Z1293 93),(R u49 Z2498 49),(R Z4207 u79 79),(R Z5553 u87 87)⟩,⟨(R u29 Z1504 29),(R u120 (R u88 Z2881 88) 120),(R Z4451 u112 112),(R Z6006 u68 68)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7147 u71 71) u104 104),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1870 u68 68) u104 104) u108 108),Z3319,(R (R Z5225 u79 79) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7749 u108 108),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u60 Z2254 60),Z3696,(R (R Z5449 u86 86) u112 112)⟩,⟨Z1370,(R u113 Z2552 113),(R (R Z4235 u79 79) u112 112),(R Z5599 u96 96)⟩,⟨(R u29 Z1566 29),Z2990,(R Z4520 u96 96),(R Z6671 u64 64)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z7518,(R u14 Z267 14),(R u14 Z267 14)⟩,(R (R Z1976 u70 70) u104 104),Z3413,(R (R Z5258 u79 79) u96 96)⟩,⟨(R Z986 u84 84),(R u109 Z2328 109),Z3759,(R Z5492 u86 86)⟩,⟨Z1412,(R u113 Z2614 113),(R (R Z4314 u86 86) u87 87),(R Z5715 u96 96)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3042,Z4568,(R (R Z6805 u64 64) u68 68)⟩⟩,⟨⟨⟨(R u76 Z500 76),(R Z7546 u108 108),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u109 Z2116 109),Z3467,(R Z5292 u79 79)⟩,⟨(R Z1116 u24 24),(R u45 Z2385 45),Z3874,(R Z5525 u87 87)⟩,⟨(R u29 Z1476 29),Z2743,(R Z4393 u87 87),(R Z5752 u96 96)⟩,⟨(R Z1812 u103 103),(R u45 (R u29 Z3115 29) 45),(R Z4654 u112 112),(R (R Z6849 u68 68) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7010 u70 70) u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1835,Z3237,(R (R Z5210 u79 79) u86 86)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z7699,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,Z2211,Z3615,(R (R Z5418 u86 86) u87 87)⟩,⟨Z1323,(R u113 Z2509 113),(R Z4214 u79 79),(R Z5566 u87 87)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R u113 Z2921 113),(R Z4471 u96 96),Z6378⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z7313 u108 108),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u109 Z1906 109),Z3328,(R (R (R Z5230 u79 79) u87 87) u112 112)⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R (R Z7775 u64 64) u104 104),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,(R u45 Z2300 45),Z3710,(R (R Z5458 u86 86) u96 96)⟩,⟨Z1384,(R u113 Z2556 113),(R Z4248 u79 79),(R Z5633 u112 112)⟩,⟨(R u93 Z1592 93),(R Z2994 u124 124),(R (R Z4534 u96 96) u112 112),(R (R Z6737 u68 68) u71 71)⟩⟩,⟨⟨⟨(R u39 Z320 39),(R Z7531 u104 104),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u39 Z1990 39),Z3424,(R (R (R Z5263 u79 79) u96 96) u112 112)⟩,⟨Z997,(R u45 (R u14 Z2333 14) 45),Z3763,(R (R Z5501 u86 86) u112 112)⟩,⟨Z1418,Z2628,(R Z4347 u86 86),(R (R Z5720 u96 96) u112 112)⟩,⟨Z1712,(R Z3049 u124 124),Z4587,(R Z6813 u68 68)⟩⟩,⟨⟨⟨Z525,(R Z7556 u64 64),Z525,Z525⟩,Z2157,Z3527,(R (R Z5298 u79 79) u112 112)⟩,⟨Z1167,(R u45 (R u39 Z2396 39) 45),Z3878,(R (R Z5532 u87 87) u96 96)⟩,⟨(R u93 Z1484 93),(R u120 Z2771 120),(R (R Z4401 u87 87) u112 112),(R Z5781 u112 112)⟩,⟨(R Z1817 u103 103),(R u109 (R u93 Z3150 93) 109),Z4671,(R (R Z6857 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7084 u71 71),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1839,Z3259,(R (R Z5215 u79 79) u86 86)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z7726 u64 64),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R Z2238 u108 108),Z3619,(R (R (R Z5426 u86 86) u87 87) u112 112)⟩,⟨Z1349,(R u113 Z2518 113),(R Z4218 u79 79),(R (R Z5572 u87 87) u112 112)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R u60 Z2947 60),(R Z4493 u112 112),(R Z6543 u108 108)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7494 u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1937,Z3339,(R Z5237 u79 79)⟩,⟨⟨Z941,(R (R Z7798 u104 104) u108 108),Z941,Z941⟩,(R u109 Z2313 109),Z3719,(R (R Z5468 u86 86) u112 112)⟩,⟨Z1394,(R u49 Z2578 49),(R (R Z4254 u84 84) u86 86),(R Z5656 u96 96)⟩,⟨(R (R Z1629 u16 16) u64 64),Z2999,(R Z4547 u96 96),(R Z6765 u68 68)⟩⟩,⟨⟨⟨Z455,(R Z7538 u64 64),Z455,Z455⟩,(R u39 Z2035 39),Z3454,(R (R Z5272 u79 79) u112 112)⟩,⟨Z1004,(R u45 Z2337 45),Z3800,(R Z5512 u87 87)⟩,⟨(R u60 Z1426 60),(R u120 Z2666 120),(R Z4367 u86 86),(R (R Z5733 u96 96) u112 112)⟩,⟨Z1755,(R u60 Z3062 60),Z4600,(R Z6833 u68 68)⟩⟩,⟨⟨⟨(R Z536 u12 12),(R Z7563 u64 64),(R Z536 u12 12),(R Z536 u12 12)⟩,(R Z2183 u108 108),Z3540,(R (R Z5306 u79 79) u112 112)⟩,⟨Z1254,(R Z2456 u64 64),Z3882,(R (R (R Z5537 u87 87) u96 96) u112 112)⟩,⟨(R u93 Z1489 93),Z2787,(R Z4414 u87 87),(R Z5838 u112 112)⟩,⟨Z1822,(R Z3181 u64 64),Z4691,(R (R (R Z6868 u64 64) u68 68) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7092 u71 71),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1866 u68 68) u104 104) u108 108),(R u120 Z3292 120),(R (R Z5221 u79 79) u86 86)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7740 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2243,Z3651,(R Z5436 u86 86)⟩,⟨Z1356,(R u49 Z2525 49),(R Z4226 u79 79),(R (R Z5580 u87 87) u112 112)⟩,⟨(R u29 Z1556 29),Z2965,(R Z4515 u96 96),(R Z6615 u104 104)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z7500 u64 64),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,(R (R Z1972 u70 70) u104 104),Z3355,(R Z5246 u79 79)⟩,⟨Z960,(R u109 Z2318 109),Z3739,(R (R Z5476 u86 86) u112 112)⟩,⟨Z1408,(R u113 Z2604 113),(R (R Z4294 u84 84) u112 112),(R Z5693 u112 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u60 Z3009 60),Z4562,(R (R Z6799 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u14 Z476 14),(R Z7542 u104 104),(R u14 Z476 14),(R u14 Z476 14)⟩,(R u45 Z2096 45),Z3462,(R Z5279 u79 79)⟩,⟨(R u29 Z1044 29),(R u109 Z2361 109),Z3861,(R Z5519 u87 87)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R u113 Z2714 113),(R Z4382 u87 87),(R Z5741 u96 96)⟩,⟨(R u39 Z1770 39),(R u60 Z3072 60),Z4615,(R (R Z6841 u68 68) u108 108)⟩⟩,⟨⟨⟨(R u76 Z548 76),(R (R Z7611 u64 64) u104 104),(R u76 Z548 76),(R u76 Z548 76)⟩,Z2187,Z3569,(R (R Z5347 u84 84) u112 112)⟩,⟨(R u93 Z1281 93),(R (R Z2460 u16 16) u64 64),(R (R Z4194 u79 79) u86 86),(R (R Z5546 u87 87) u112 112)⟩,⟨(R u93 Z1499 93),(R u120 (R u88 Z2870 88) 120),(R Z4427 u96 96),(R Z5868 u112 112)⟩,⟨Z1826,Z3205,(R Z4707 u112 112),(R (R Z6880 u64 64) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6991 u64 64) u70 70),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1831,(R Z3233 u64 64),(R (R Z5206 u79 79) u84 84)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z7629 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2199,Z3596,(R (R Z5398 u84 84) u112 112)⟩,⟨Z1307,(R u49 Z2505 49),(R (R Z4209 u79 79) u96 96),(R (R Z5554 u87 87) u112 112)⟩,⟨(R u29 Z1505 29),(R u120 (R u88 Z2884 88) 120),Z4463,(R (R Z6027 u64 64) u68 68)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7207 u104 104),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1871,Z3320,(R (R Z5226 u79 79) u87 87)⟩,⟨⟨Z883,(R Z7758 u64 64),Z883,Z883⟩,(R u60 Z2259 60),Z3706,(R Z5452 u86 86)⟩,⟨Z1376,(R u113 Z2553 113),(R (R Z4236 u79 79) u112 112),(R (R Z5603 u96 96) u112 112)⟩,⟨(R u29 Z1567 29),Z2991,(R Z4527 u96 96),(R Z6698 u64 64)⟩⟩,⟨⟨⟨Z314,(R Z7521 u64 64),Z314,Z314⟩,(R u39 Z1983 39),Z3417,(R (R Z5259 u79 79) u96 96)⟩,⟨Z991,(R u45 Z2330 45),Z3760,(R Z5493 u86 86)⟩,⟨Z1413,(R u113 Z2615 113),(R Z4320 u86 86),(R Z5716 u96 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3043,(R Z4572 u112 112),(R Z6807 u68 68)⟩⟩,⟨⟨⟨(R u76 Z501 76),(R Z7550 u108 108),(R u76 Z501 76),(R u76 Z501 76)⟩,Z2136,Z3498,(R (R Z5293 u79 79) u112 112)⟩,⟨(R Z1117 u24 24),(R u45 Z2386 45),Z3875,(R Z5526 u87 87)⟩,⟨(R u29 Z1477 29),Z2754,(R Z4394 u87 87),(R Z5756 u112 112)⟩,⟨(R Z1813 u103 103),(R u45 (R u29 Z3121 29) 45),(R Z4655 u112 112),(R Z6850 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7012 u70 70) u104 104),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1836,Z3242,(R (R (R Z5211 u79 79) u86 86) u96 96)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z7711 u64 64) u104 104),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,Z2212,Z3616,(R (R Z5419 u86 86) u87 87)⟩,⟨Z1327,(R u113 Z2510 113),(R Z4215 u79 79),(R (R Z5567 u87 87) u112 112)⟩,⟨(R u29 Z1509 29),(R u113 Z2928 113),Z4487,Z6379⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7318,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u109 Z1917 109),Z3331,(R (R Z5233 u79 79) u87 87)⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z7776 u108 108),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,(R u45 Z2302 45),Z3713,(R (R (R Z5459 u86 86) u96 96) u112 112)⟩,⟨Z1385,(R u113 Z2557 113),(R Z4250 u79 79),(R Z5645 u112 112)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z2995 u124 124),(R (R Z4535 u96 96) u112 112),(R (R Z6742 u68 68) u71 71)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z7532 u108 108),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u39 Z1996 39),Z3427,(R (R Z5266 u79 79) u96 96)⟩,⟨Z998,(R u45 Z2334 45),Z3764,(R (R Z5502 u86 86) u112 112)⟩,⟨(R u60 Z1420 60),(R u60 Z2648 60),(R Z4348 u86 86),(R Z5723 u96 96)⟩,⟨Z1736,(R u60 Z3055 60),Z4588,(R (R Z6817 u64 64) u68 68)⟩⟩,⟨⟨⟨Z531,Z7557,Z531,Z531⟩,Z2159,Z3528,(R Z5301 u79 79)⟩,⟨(R Z1169 u24 24),(R u45 (R u39 Z2397 39) 45),Z3879,(R (R Z5533 u87 87) u96 96)⟩,⟨(R u93 Z1485 93),(R u120 Z2772 120),(R (R Z4402 u87 87) u112 112),(R Z5797 u112 112)⟩,⟨Z1819,(R u109 (R u93 Z3151 93) 109),(R Z4675 u112 112),(R (R Z6858 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7087 u71 71) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1840,Z3260,(R (R Z5216 u79 79) u86 86)⟩,⟨⟨(R Z750 u13 13),(R Z7733 u104 104),(R Z750 u13 13),(R Z750 u13 13)⟩,(R Z2239 u108 108),Z3620,(R (R Z5429 u86 86) u87 87)⟩,⟨Z1351,(R u113 Z2519 113),(R Z4219 u79 79),(R Z5575 u87 87)⟩,⟨Z1553,(R u60 Z2958 60),(R Z4495 u112 112),(R Z6567 u64 64)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z7495,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,Z1940,Z3341,(R Z5238 u79 79)⟩,⟨⟨Z942,(R (R (R Z7802 u64 64) u104 104) u108 108),Z942,Z942⟩,(R u109 Z2314 109),Z3724,(R Z5471 u86 86)⟩,⟨Z1395,(R u49 Z2579 49),(R (R Z4258 u84 84) u87 87),(R (R Z5658 u96 96) u112 112)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R u60 Z3005 60),(R Z4550 u96 96),(R Z6793 u68 68)⟩⟩,⟨⟨⟨Z459,(R (R Z7539 u104 104) u108 108),Z459,Z459⟩,Z2041,Z3456,(R Z5275 u79 79)⟩,⟨Z1005,(R u45 (R u14 Z2338 14) 45),Z3823,(R Z5514 u87 87)⟩,⟨(R u60 Z1428 60),(R (R Z2678 u84 84) u124 124),(R Z4369 u87 87),(R Z5736 u96 96)⟩,⟨Z1756,(R u60 Z3066 60),(R Z4601 u112 112),(R (R Z6838 u64 64) u68 68)⟩⟩,⟨⟨⟨(R u76 Z541 76),Z7582,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z2184 u108 108),Z3542,(R (R (R Z5322 u84 84) u86 86) u112 112)⟩,⟨(R u29 Z1255 29),(R Z2457 u16 16),Z3885,(R (R Z5540 u87 87) u96 96)⟩,⟨(R u93 Z1490 93),(R u39 Z2807 39),(R Z4415 u87 87),(R Z5845 u112 112)⟩,⟨Z1823,(R Z3182 u64 64),(R Z4702 u112 112),(R Z6869 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7094 u64 64) u71 71),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1867 u68 68) u104 104),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z5222 u79 79) u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7741 u104 104) u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u60 Z2245 60),Z3656,(R (R Z5438 u86 86) u112 112)⟩,⟨Z1357,(R u49 Z2527 49),(R Z4227 u79 79),(R Z5586 u87 87)⟩,⟨(R u29 Z1557 29),Z2978,(R Z4516 u96 96),(R (R Z6626 u64 64) u104 104)⟩⟩,⟨⟨⟨(R u14 Z255 14),Z7513,(R u14 Z255 14),(R u14 Z255 14)⟩,(R (R Z1973 u70 70) u104 104),Z3357,(R Z5249 u79 79)⟩,⟨Z962,(R u109 Z2319 109),Z3741,(R Z5480 u86 86)⟩,⟨Z1409,(R u113 Z2605 113),(R (R Z4295 u84 84) u112 112),(R Z5700 u112 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3018,Z4563,(R Z6800 u68 68)⟩⟩,⟨⟨⟨(R u14 Z478 14),(R Z7543 u104 104),(R u14 Z478 14),(R u14 Z478 14)⟩,Z2107,Z3463,(R (R Z5280 u79 79) u112 112)⟩,⟨(R (R Z1091 u86 86) u87 87),(R u109 Z2363 109),Z3866,(R (R Z5521 u87 87) u96 96)⟩,⟨(R u29 Z1468 29),(R u113 Z2719 113),(R Z4385 u87 87),(R Z5742 u96 96)⟩,⟨Z1789,(R (R u60 Z3074 60) u64 64),Z4616,(R Z6842 u68 68)⟩⟩,⟨⟨⟨(R u76 Z594 76),(R Z7612 u108 108),(R u76 Z594 76),(R u76 Z594 76)⟩,(R Z2188 u108 108),Z3572,(R (R Z5358 u84 84) u112 112)⟩,⟨(R u93 Z1286 93),(R (R Z2461 u16 16) u64 64),(R (R Z4196 u79 79) u86 86),(R Z5549 u87 87)⟩,⟨(R u29 Z1501 29),(R u120 (R u88 Z2873 88) 120),Z4443,(R Z5974 u68 68)⟩,⟨Z1827,Z3206,(R (R (R Z5194 u79 79) u84 84) u87 87),(R (R (R Z6893 u70 70) u71 71) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14243 ok14243)
