import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s33240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619861864464) (lf 140751447720016) (lf 57349)) (node (lf 1080961229026328720) (lf 9372080975723843518480) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8389369941) (lf 8855392028460266979400) (lf 8389369941) (lf 8389369941)) (node (lf 134705544077493) (lf 1130538762373087342) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11476787339) (lf 1116987276527599660) (lf 11476787339) (lf 11476787339)) (node (lf 2621505) (lf 9371909846634584522782) (lf 2621505) (lf 2621505)) (node (lf 7315693637) (lf 96767426265100) (lf 7315693637) (lf 7315693637)) (node (lf 141304224719069) (lf 140753998102536) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10256777044238822162438) (lf 123151745310784) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 128107132035269) (lf 1080958476085624876) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150634525732254580904) (lf 882795697320525860) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162391) (lf 108863462883350) (lf 3162391) (lf 3162391))) (node (node (lf 15637749927) (lf 1135043458626453624) (lf 15637749927) (lf 15637749927)) (node (lf 8929188018558074372242) (lf 1008905279020466228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577312605488510992464) (lf 1130533261996294212) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3490139) (lf 9076861025044543668262) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 89620801388574) (lf 9003074085033454960744) (lf 1335435)) (node (lf 12148170917) (lf 783713200876404766) (lf 12148170917) (lf 12148170917)) (node (lf 1843423) (lf 9150666041026793046100) (lf 1843423) (lf 1843423)) (node (lf 136905775538391) (lf 96768029392904) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1171471) (lf 1080959575597277230) (lf 1171471) (lf 1171471)) (node (lf 15369576645) (lf 6715425583125804515368) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 138000521609230) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 1153035863212032012) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 303139) (lf 963880282359513160) (lf 303139) (lf 303139)) (node (lf 129756332327052) (lf 810743594733699118) (lf 129756332327052) (lf 129756332327052)) (node (lf 13429734148749317144620) (lf 140754334023716) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211559) (lf 882802294994272292) (lf 3211559) (lf 3211559))) (node (node (lf 164933992292364) (lf 9371657637358869921808) (lf 164933992292364) (lf 164933992292364)) (node (lf 134154714497220) (lf 9372062981116543303732) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507057856721) (lf 1130533262130511942) (lf 132507057856721) (lf 132507057856721)) (node (lf 3211625) (lf 1071965574777389126) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221601413) (lf 1116979577060089886) (lf 13221601413) (lf 13221601413)) (node (lf 1499305) (lf 9371756724247253647390) (lf 1499305) (lf 1499305)) (node (lf 17248821471) (lf 16844488712) (lf 17248821471) (lf 17248821471)) (node (lf 9150697582724241866934) (lf 11811880968) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 1008905283517022260) (lf 11745222791) (lf 11745222791)) (node (lf 13490512007) (lf 7896107275837910876200) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 137999849668628) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 1153011674090078222) (lf 3187075) (lf 3187075))) (node (node (lf 125906229502117) (lf 963886881576763476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712209) (lf 1008901980485582894) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 1130537658029604902) (lf 16980484269) (lf 16980484269)) (node (lf 3547567) (lf 8707800041680603316260) (lf 3547567) (lf 3547567))) (node (node (lf 8707709976289488486540) (lf 810727102059282448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287348821) (lf 9298167919530025418806) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662547) (lf 127553751547992) (lf 16443662547) (lf 16443662547)) (node (lf 3457393) (lf 1071984266475061352) (lf 3457393) (lf 3457393)))) (node (node (node (lf 108862792384647) (lf 1080956280485314600) (lf 108862792384647) (lf 108862792384647)) (node (lf 2056347) (lf 7822320294045380313118) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 16845045768) (lf 1925351) (lf 1925351)) (node (lf 16712130793) (lf 114355115524104) (lf 16712130793) (lf 16712130793))) (node (node (lf 114910844559501) (lf 1116992771199623222) (lf 114910844559501) (lf 114910844559501)) (node (lf 48933166964745) (lf 7379481350381815316524) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751456828358694338600) (lf 137999849668630) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260681) (lf 11811880980) (lf 3260681) (lf 3260681))) (node (node (lf 100617059360903) (lf 1117010368419266646) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174948497) (lf 9298122879135705120814) (lf 16174948497) (lf 16174948497)) (node (lf 17114734831) (lf 130853696135278) (lf 17114734831) (lf 17114734831)) (node (lf 3162443) (lf 882802295128490022) (lf 3162443) (lf 3162443))) (node (node (lf 1071953480082866318) (lf 1143993478645547024) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 778323) (lf 1008923970718318656) (lf 778323) (lf 778323)) (node (lf 68727329169461) (lf 1099005862830047336) (lf 68727329169461) (lf 68727329169461)) (node (lf 3416479) (lf 1044942872669519940) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 954870333050617872) (lf 9003074071839315427408) (lf 155659)) (node (lf 12148170899) (lf 9150341752166807830558) (lf 12148170899) (lf 12148170899)) (node (lf 1843421) (lf 8855446071655795523656) (lf 1843421) (lf 1843421)) (node (lf 9150688575524852891828) (lf 140754334695542) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3020005387) (lf 878300895061114926) (lf 3020005387) (lf 3020005387)) (node (lf 614467) (lf 9371954882630858309662) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 936833944040112140) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345131228) (lf 96766418665484) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269899) (lf 136350381572160) (lf 1269899) (lf 1269899)) (node (lf 127557309112518) (lf 7822320301741961707564) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449976939) (lf 1130517866685792292) (lf 7449976939) (lf 7449976939)) (node (lf 3391773) (lf 135251742343190) (lf 3391773) (lf 3391773))) (node (node (lf 15637815465) (lf 1144052856904466556) (lf 15637815465) (lf 15637815465)) (node (lf 48933972254741) (lf 1144013269854847028) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792527921232) (lf 1130537660042870852) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3408225) (lf 936856486444400708) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 900827138461597726) (lf 9076870070726705397868) (lf 1089541)) (node (lf 1098981675319574692) (lf 8264925058224903012382) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967038111) (lf 9371954913417183887446) (lf 14967038111) (lf 14967038111)) (node (lf 136905775440087) (lf 90165859352584) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 9961448974183116652550) (lf 1144009973803499566) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 15369674949) (lf 9297969753449839362088) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 1044920335231418382) (lf 7047274535) (lf 7047274535)) (node (lf 141304358969569) (lf 78066802130958) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1400995) (lf 1080973869248479299) (lf 1400995) (lf 1400995)) (node (lf 16040730823) (lf 8855247898978539700270) (lf 16040730823) (lf 16040730823)) (node (lf 16980484331) (lf 1130511269750145062) (lf 16980484331) (lf 16980484331)) (node (lf 3326247) (lf 1044931881579905060) (lf 3326247) (lf 3326247))) (node (node (lf 130303739125901) (lf 9150341744470226436112) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426915254343) (lf 963870381587300406) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057660081) (lf 1130538759688732742) (lf 132507057660081) (lf 132507057660081)) (node (lf 3178861) (lf 1044949474571255888) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1543577607) (lf 1135014319085289502) (lf 1543577607) (lf 1543577607)) (node (lf 2039989) (lf 8264961087021922041886) (lf 2039989) (lf 2039989)) (node (lf 1153045214564942032) (lf 137999715434504) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 66528440393833) (lf 134152230699016) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9346855575561) (lf 1135006073083625524) (lf 9346855575561) (lf 9346855575561)) (node (lf 14430036103) (lf 9298059825442386935848) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 138001997414420) (lf 15503777959) (lf 15503777959)) (node (lf 3260675) (lf 96766553423886) (lf 3260675) (lf 3260675))) (node (node (lf 8412526037914533249156) (lf 1117009263874179139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62128917192721) (lf 1144009971319963694) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574767) (lf 107763951951940) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260741) (lf 1153035864822644772) (lf 3260741) (lf 3260741))) (node (node (lf 3154436111) (lf 9297969740255699828752) (lf 3154436111) (lf 3154436111)) (node (lf 66526963769431) (lf 963880277192015936) (lf 66526963769431) (lf 66526963769431)) (node (lf 9224480056519836713138) (lf 130852286480472) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342709) (lf 140753327489132) (lf 3342709) (lf 3342709)))) (node (node (node (lf 22541129293829) (lf 1144006675268616232) (lf 22541129293829) (lf 22541129293829)) (node (lf 16980091053) (lf 9150485867354883948574) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 138004547862536) (lf 1990891) (lf 1990891)) (node (lf 17249018089) (lf 140751447654408) (lf 17249018089) (lf 17249018089))) (node (node (lf 1543675923) (lf 1144014371850010678) (lf 1543675923) (lf 1543675923)) (node (lf 44535120437257) (lf 9150368781461153497132) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 10402594838) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244301) (lf 1044949469739221012) (lf 3244301) (lf 3244301))) (node (node (lf 8486322021408760414342) (lf 1144031961552699459) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16174948497) (lf 9298167915131978907694) (lf 16174948497) (lf 16174948497)) (node (lf 140203773485231) (lf 135251742646390) (lf 140203773485231) (lf 140203773485231)) (node (lf 3391829) (lf 1044931881714122790) (lf 3391829) (lf 3391829))) (node (node (lf 97318524526737) (lf 8265096187314162008080) (lf 97318524526737) (lf 97318524526737)) (node (lf 2056413) (lf 1144031961552699456) (lf 2056413) (lf 2056413)) (node (lf 136905641320661) (lf 140753058881640) (lf 136905641320661) (lf 136905641320661)) (node (lf 3539325) (lf 1153055658179723332) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 1144021517400522768) (lf 9076897076931306881104) (lf 1204357)) (node (lf 16308920467) (lf 774706001621647390) (lf 16308920467) (lf 16308920467)) (node (lf 2072797) (lf 9298239987019668127816) (lf 2072797) (lf 2072797)) (node (lf 66528440377399) (lf 1107962482066030600) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 95117487743115) (lf 95662008434734) (lf 95117487743115) (lf 95117487743115)) (node (lf 1728707) (lf 9298275992726942973982) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1071941932861472780) (lf 15638241445) (lf 15638241445)) (node (lf 9335178535360133824700) (lf 792724803277864972) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 138551552344128) (lf 1302559) (lf 1302559)) (node (lf 14027366541) (lf 8265096202707324796972) (lf 14027366541) (lf 14027366541)) (node (lf 15906726059) (lf 1062939682415673380) (lf 15906726059) (lf 15906726059)) (node (lf 3522845) (lf 1044949469739221014) (lf 3522845) (lf 3522845))) (node (node (lf 15772000427) (lf 711647910256951312) (lf 15772000427) (lf 15772000427)) (node (lf 102762089264516544363790356) (lf 8855392017465150701620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 140754334285892) (lf 132507192107185) (lf 132507192107185)) (node (lf 3514795) (lf 1071964475265761348) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 963857187447791646) (lf 4630585349) (lf 4630585349)) (node (lf 12282388647) (lf 9371729702649489375262) (lf 12282388647) (lf 12282388647)) (node (lf 1843297) (lf 9298276029010826690656) (lf 1843297) (lf 1843297)) (node (lf 135805995245751) (lf 936839987327189000) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 96217938927759) (lf 98966985769012) (lf 96217938927759) (lf 96217938927759)) (node (lf 1630279) (lf 954855485616947240) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1071941932995690510) (lf 7986798663) (lf 7986798663)) (node (lf 141304224686305) (lf 891790796242731022) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88253503491431971867082756) (lf 1117002671837872200) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966907023) (lf 819750793988456494) (lf 14966907023) (lf 14966907023)) (node (lf 16175177957) (lf 137999850078246) (lf 16175177957) (lf 16175177957)) (node (lf 3424565) (lf 1107982276363206692) (lf 3424565) (lf 3424565))) (node (node (lf 103915728511117) (lf 6715398548333900709904) (lf 103915728511117) (lf 103915728511117)) (node (lf 103367511432038939215151174) (lf 1135007169977516086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419117745) (lf 138002668650576) (lf 141303419117745) (lf 141303419117745)) (node (lf 3309933) (lf 1107999869354557520) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2617368583) (lf 774711505823563816) (lf 2617368583) (lf 2617368583)) (node (lf 1548459) (lf 900806791725056030) (lf 1548459) (lf 1548459)) (node (lf 827427) (lf 16845766664) (lf 827427) (lf 827427)) (node (lf 1693419988264583272) (lf 936856480001851400) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1225023080250851340) (lf 100066497396790) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 44535120453701) (lf 9150548923247225389096) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139051561) (lf 138004547862548) (lf 57731139051561) (lf 57731139051561)) (node (lf 3416479) (lf 936826793724870670) (lf 3416479) (lf 3416479))) (node (node (lf 56628003266567) (lf 1144030864524427348) (lf 56628003266567) (lf 56628003266567)) (node (lf 1843409) (lf 8265096203806836424750) (lf 1843409) (lf 1843409)) (node (lf 13503521126143666995246) (lf 114361021718608) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3211591) (lf 9003056033251550101540) (lf 3211591) (lf 3211591))) (node (node (lf 97318524477583) (lf 9371765723749927010320) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526426865737) (lf 1135017065582231616) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528306159669) (lf 135250333057112) (lf 66528306159669) (lf 66528306159669)) (node (lf 3342711) (lf 7674737355146901635140) (lf 3342711) (lf 3342711)))) (node (node (node (lf 79791760605864921497911300) (lf 810742501865848876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 532511) (lf 8265096195010743402526) (lf 532511) (lf 532511)) (node (lf 1990819) (lf 135250333057032) (lf 1990819) (lf 1990819)) (node (lf 2056435) (lf 17180590088) (lf 2056435) (lf 2056435))) (node (node (lf 5704425491) (lf 109964249595968) (lf 5704425491) (lf 5704425491)) (node (lf 57730333810761) (lf 7896017206044386557996) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835899561) (lf 138004547862550) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408145) (lf 1108015258624950292) (lf 3408145) (lf 3408145))) (node (node (lf 57727112241189) (lf 1117015865977405536) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 9372026949020989390894) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 891820488761327684) (lf 16040911023) (lf 16040911023)) (node (lf 3408215) (lf 1153030367398641702) (lf 3408215) (lf 3408215))) (node (node (lf 132503030849681) (lf 8855401004873196158992) (lf 132503030849681) (lf 132503030849681)) (node (lf 1826971) (lf 1144037459110920256) (lf 1826971) (lf 1826971)) (node (lf 139104933028069) (lf 1130537662727225452) (lf 139104933028069) (lf 139104933028069)) (node (lf 117660831105059) (lf 1044943972181147718) (lf 117660831105059) (lf 117660831105059))))) (node (node (node (node (lf 1204359) (lf 810737553727979550) (lf 1099008059235991640) (lf 1204359)) (node (lf 169328347742228) (lf 9150359766565317345310) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338079) (lf 8855446078252865290324) (lf 6510338079) (lf 6510338079)) (node (lf 69826975260727) (lf 91262015406088) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9731940485) (lf 954858784151855150) (lf 9731940485) (lf 9731940485)) (node (lf 11953940559313576148996) (lf 7379472340983537303592) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 738675560569667598) (lf 16443547845) (lf 16443547845)) (node (lf 1153061709118619886) (lf 96766419206156) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1843359) (lf 954873077803057187) (lf 1843359) (lf 1843359)) (node (lf 14832672909) (lf 9150666019036560490540) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930667) (lf 1130537657895387172) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260709) (lf 7674593222366639472676) (lf 3260709) (lf 3260709))) (node (node (lf 8633859947400709554314) (lf 8264852992934283558928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007206597) (lf 8855446060660679245876) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363537) (lf 138001997561926) (lf 141303419363537) (lf 141303419363537)) (node (lf 3228003) (lf 936857585956028486) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2483200005) (lf 1008913529518686238) (lf 2483200005) (lf 2483200005)) (node (lf 135252212596902) (lf 7896017198347805163550) (lf 135252212596902) (lf 135252212596902)) (node (lf 1585320401457348688) (lf 85221546491912) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 135805189939383) (lf 140748628738056) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671480971) (lf 954862087988478004) (lf 10671480971) (lf 10671480971)) (node (lf 98531217821732469624815622) (lf 1116985074618204200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1130538755930636302) (lf 16577798375) (lf 16577798375)) (node (lf 1157564759124345056) (lf 1071934784021905422) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 99517413531813) (lf 1144024269602144328) (lf 99517413531813) (lf 99517413531813)) (node (lf 122059750949006) (lf 9371765740242601426990) (lf 122059750949006) (lf 122059750949006)) (node (lf 16175177901) (lf 1130533259983028262) (lf 16175177901) (lf 16175177901)) (node (lf 3440961) (lf 7674737337554715590692) (lf 3440961) (lf 3440961))) (node (node (lf 130303739076749) (lf 8264925050528321617936) (lf 130303739076749) (lf 130303739076749)) (node (lf 122060220809414) (lf 8265096208204882935862) (lf 122060220809414) (lf 122060220809414)) (node (lf 9445818464107209818288) (lf 1130533262801600592) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3285391) (lf 130853695766616) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 900812289283219496) (lf 4765048839) (lf 4765048839)) (node (lf 1466523) (lf 1080950779504230430) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 138001997414408) (lf 1925349) (lf 1925349)) (node (lf 136905775554793) (lf 936857579513495560) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11879456911) (lf 963870386754863158) (lf 11879456911) (lf 11879456911)) (node (lf 48933703852103) (lf 9150666016837537234984) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500509225) (lf 135250333057044) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 1153049057485979662) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 1008923977362178134) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174948553) (lf 9371900848231422787630) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090799) (lf 127555161251944) (lf 132507192090799) (lf 132507192090799)) (node (lf 3342663) (lf 1153051257985663012) (lf 3342663) (lf 3342663))) (node (node (lf 131403384971431) (lf 1008885487811166224) (lf 131403384971431) (lf 131403384971431)) (node (lf 12691900403601495457864) (lf 1080980466318344256) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68727597867093) (lf 1062977065811017832) (lf 68727597867093) (lf 68727597867093)) (node (lf 3187075) (lf 936856480538820676) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138699) (lf 954870334929666092) (lf 1138699) (lf 1138699)) (node (lf 1040439) (lf 9371900839435329765406) (lf 1040439) (lf 1040439)) (node (lf 7852597349) (lf 698136016963354636) (lf 7852597349) (lf 7852597349)) (node (lf 208915598835804) (lf 1108015258624950280) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 47830836371475) (lf 117658683621440) (lf 47830836371475) (lf 47830836371475)) (node (lf 99135754527527676485877828) (lf 900814488306450476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 747687708499165220) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522833) (lf 891803990382395414) (lf 3522833) (lf 3522833))) (node (node (lf 97318121824421) (lf 1144037463741677664) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295916691) (lf 8264961099116549947444) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 107762542116932) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277145) (lf 140748629147686) (lf 3277145) (lf 3277145))) (node (node (lf 132503030800529) (lf 9371954874934276915216) (lf 132503030800529) (lf 132503030800529)) (node (lf 1810525) (lf 1135043453861691456) (lf 1810525) (lf 1810525)) (node (lf 136905641074869) (lf 140754334613612) (lf 136905641074869) (lf 136905641074869)) (node (lf 756694357259911184) (lf 1153055658313941062) (lf 756694357259911184) (lf 756694357259911184)))))) (node (node (node (node (node (lf 155653) (lf 79169334018064) (lf 9003056057440805912656) (lf 155653)) (node (lf 1080961229026295952) (lf 756691603112132638) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 761941) (lf 9150539933640156676168) (lf 761941) (lf 761941)) (node (lf 9298276040563618513108) (lf 140754334629998) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 765696608578928779) (lf 1135014320024813612) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1597507) (lf 8855446048566051340318) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 138000521592844) (lf 7315693605) (lf 7315693605)) (node (lf 141304224719037) (lf 792711609138135052) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10256777044239291965446) (lf 123158389325888) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1044949476249747652) (lf 1116987273641459756) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150666052579047833768) (lf 891802896575283236) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277079) (lf 114361021104150) (lf 3277079) (lf 3277079))) (node (node (lf 11879653541) (lf 1144050655733727352) (lf 11879653541) (lf 11879653541)) (node (lf 1744981) (lf 1080962874132135988) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171752) (lf 1071964473856475204) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539291) (lf 1153055656166457382) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597579) (lf 86865915412510) (lf 9076861061328427384936) (lf 1597579)) (node (lf 12685058213) (lf 7379481342685233922078) (lf 12685058213) (lf 12685058213)) (node (lf 17114603743) (lf 9372026969911710318676) (lf 17114603743) (lf 17114603743)) (node (lf 140204444672231) (lf 882795691481792520) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 25839664226311) (lf 1116988373153112110) (lf 25839664226311) (lf 25839664226311)) (node (lf 13490495621) (lf 810740296198815784) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 882790748645785614) (lf 7449944167) (lf 7449944167)) (node (lf 141304359002353) (lf 1153049057351761932) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 319523) (lf 963880284506996808) (lf 319523) (lf 319523)) (node (lf 129757137731724) (lf 7822230230848925761582) (lf 129757137731724) (lf 129757137731724)) (node (lf 139104396091627) (lf 96768164585510) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227943) (lf 891809494249029668) (lf 3227943) (lf 3227943))) (node (node (lf 97318390292645) (lf 6715371526736136437776) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098999269653364932) (lf 9372080995515052818484) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057856689) (lf 1071965573368102982) (lf 132507057856689) (lf 132507057856689)) (node (lf 3228009) (lf 1107994371796418630) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221798021) (lf 1116999920575774750) (lf 13221798021) (lf 13221798021)) (node (lf 2039991) (lf 819741997895434270) (lf 2039991) (lf 2039991)) (node (lf 15101305041) (lf 10402054152) (lf 15101305041) (lf 15101305041)) (node (lf 9372063017957162926262) (lf 127555160834056) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11745353871) (lf 1008913530995081268) (lf 11745353871) (lf 11745353871)) (node (lf 127008023060679) (lf 8265042157312772997160) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 11812429844) (lf 16040911015) (lf 16040911015)) (node (lf 3195139) (lf 1153012773601722382) (lf 3195139) (lf 3195139))) (node (node (lf 6641602578041397330052) (lf 1008922875703066708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 62128917192777) (lf 1080959575597252654) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167084) (lf 1130538757541249062) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3178821) (lf 8781587017975575740452) (lf 3178821) (lf 3178821))) (node (node (lf 8707709974640019669132) (lf 7822230214356251344912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106603593) (lf 9371954895824997842998) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880275) (lf 138004279394392) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 140753059053672) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541129293831) (lf 1080956277062393896) (lf 22541129293831) (lf 22541129293831)) (node (lf 1126003272882405530) (lf 7896107270340352737310) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1990887) (lf 127553751547912) (lf 1990887) (lf 1990887)) (node (lf 141303956283625) (lf 1044949469739221000) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14027202705) (lf 1135007172595253302) (lf 14027202705) (lf 14027202705)) (node (lf 57729259986953) (lf 7822203208151649861676) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 11812429846) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293449) (lf 127555160834068) (lf 3293449) (lf 3293449))) (node (node (lf 6715398561535624495238) (lf 1135024764781297750) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15101206729) (lf 9371909855430677545006) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735727) (lf 138004682637422) (lf 140203907735727) (lf 140203907735727)) (node (lf 3244363) (lf 891809494383247398) (lf 3244363) (lf 3244363))) (node (node (lf 1071953480082833550) (lf 7822320286348798918672) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1558297154291384394) (lf 1080981565829988416) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 112434676557187077582389332) (lf 1130537662458789992) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3441021) (lf 140750642413636) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895936393117712) (lf 9076861048134287851600) (lf 77978150488493595035746308)) (node (lf 16308936883) (lf 9297915704756752678942) (lf 16308936883) (lf 16308936883)) (node (lf 16980386013) (lf 9150593976835685220424) (lf 16980386013) (lf 16980386013)) (node (lf 9298262528114529304756) (lf 76967290437640) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1140957189) (lf 819750800632234030) (lf 1140957189) (lf 1140957189)) (node (lf 680003) (lf 9150666011339979096094) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 85221547114508) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345131196) (lf 792723703766220812) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 19059081228) (lf 136347495456832) (lf 19059081228) (lf 19059081228)) (node (lf 127557309112516) (lf 9298059827641410191404) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315742795) (lf 90170356072484) (lf 7315742795) (lf 7315742795)) (node (lf 3440925) (lf 17181310998) (lf 3440925) (lf 3440925))) (node (node (lf 1044931881915957412) (lf 6346391609265000529936) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 64327403610133) (lf 8265042163909842763828) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 1107993270875504708) (lf 132507192107241) (lf 132507192107241)) (node (lf 3440993) (lf 107763951403076) (lf 3440993) (lf 3440993)))) (node (node (node (lf 872488965) (lf 954852741804097566) (lf 1153052362329145452) (lf 872488965)) (node (lf 1499191) (lf 8855220868584682405918) (lf 1499191) (lf 1499191)) (node (lf 2089183) (lf 9372026971011221946454) (lf 2089183) (lf 2089183)) (node (lf 136905775308983) (lf 1098968476816801800) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9731956875) (lf 1144009971319988270) (lf 9731956875) (lf 9731956875)) (node (lf 14295801989) (lf 819747495453573160) (lf 14295801989) (lf 14295801989)) (node (lf 7986864231) (lf 1130531059349127182) (lf 7986864231) (lf 7986864231)) (node (lf 141304358904033) (lf 747675606019391502) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1466531) (lf 1080973874818842696) (lf 1466531) (lf 1466531)) (node (lf 14027382927) (lf 9150395804158429397038) (lf 14027382927) (lf 14027382927)) (node (lf 139104127639725) (lf 1130512369261789222) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457321) (lf 1062946280089419812) (lf 3457321) (lf 3457321))) (node (node (lf 103915728511141) (lf 9371702673355143708688) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106488855) (lf 1008906378532094006) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419314385) (lf 140750777180230) (lf 141303419314385) (lf 141303419314385)) (node (lf 3195245) (lf 1062963873080770640) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617319431) (lf 1144003926154002462) (lf 2617319431) (lf 2617319431)) (node (lf 2039977) (lf 8855256897381701435422) (lf 2039977) (lf 2039977)) (node (lf 843877) (lf 91269867290632) (lf 843877) (lf 843877)) (node (lf 66528440393817) (lf 135251742343176) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 44531361898509) (lf 1135014320561684532) (lf 44531361898509) (lf 44531361898509)) (node (lf 15503777927) (lf 9371846801737359360040) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 10402594836) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 1044931880103510030) (lf 3318163) (lf 3318163))) (node (node (lf 8412526040113556504708) (lf 1117009268907638868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1513271053890756680) (lf 8265042160611307880494) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826438324271) (lf 138001864065092) (lf 69826438324271) (lf 69826438324271)) (node (lf 3293509) (lf 1044925280483475492) (lf 3293509) (lf 3293509))) (node (node (lf 61026049777679) (lf 9371756716550672252944) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526426882121) (lf 1008916274136809536) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007157) (lf 138004682096728) (lf 2007157) (lf 2007157)) (node (lf 3252619) (lf 1108016362028974190) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926016521) (lf 1144006672785104936) (lf 40134926016521) (lf 40134926016521)) (node (lf 138551150149804) (lf 9298059819944828796958) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925315) (lf 130852286480392) (lf 1925315) (lf 1925315)) (node (lf 1153058410315284712) (lf 127550328864776) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161436819) (lf 1144014369366499382) (lf 14161436819) (lf 14161436819)) (node (lf 57730333745221) (lf 9297942734051098345516) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803301) (lf 127553751547926) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162383) (lf 1107999865461932052) (lf 3162383) (lf 3162383))) (node (node (lf 8486322024707295297670) (lf 1144031966183538774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353737) (lf 9371954891426951331886) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943791) (lf 138005219508342) (lf 16040943791) (lf 16040943791)) (node (lf 3424597) (lf 1098975077242667046) (lf 3424597) (lf 3424597))) (node (node (lf 132503030849709) (lf 9150539902853831098384) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810587) (lf 1080987063388209216) (lf 1810587) (lf 1810587)) (node (lf 136905641320629) (lf 140754334580840) (lf 136905641320629) (lf 136905641320629)) (node (lf 3383707) (lf 936857580050448454) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 756694358199435294) (lf 1153055658985029712) (lf 1335429)) (node (lf 8929043885775664726162) (lf 7379472335485979164702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826911) (lf 9372062992111659581512) (lf 1826911) (lf 1826911)) (node (lf 69827109511255) (lf 140746883694600) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9731940491) (lf 900815593925050414) (lf 9731940491) (lf 9731940491)) (node (lf 1613893) (lf 9372062969021915398174) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1098963530625744908) (lf 16443613413) (lf 16443613413)) (node (lf 2089087) (lf 1153012773467504652) (lf 2089087) (lf 2089087))) (node (node (lf 2080563215) (lf 139646432968739) (lf 2080563215) (lf 2080563215)) (node (lf 14832771213) (lf 9150539918246993887276) (lf 14832771213) (lf 14832771213)) (node (lf 16040943787) (lf 1130533259848810532) (lf 16040943787) (lf 16040943787)) (node (lf 3178789) (lf 1107999865461932054) (lf 3178789) (lf 3178789))) (node (node (lf 11745452171) (lf 7379409277394614468624) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400632852) (lf 9150539922645040398388) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 936857584546742342) (lf 141303419363561) (lf 141303419363561)) (node (lf 3539297) (lf 1098986073030033476) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 963877533244899358) (lf 1409392645) (lf 1409392645)) (node (lf 16577388723) (lf 810734798640676894) (lf 16577388723) (lf 16577388723)) (node (lf 12986944728738600517712) (lf 9372063005305799114848) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310323415) (lf 91265370996744) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671497359) (lf 98960543318068) (lf 10671497359) (lf 10671497359)) (node (lf 12027736550504451858498) (lf 963862685005905960) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798631) (lf 1130534357884059662) (lf 7986798631) (lf 7986798631)) (node (lf 141303956250849) (lf 936826793187524622) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 88255274378863047984037892) (lf 1135017065582231619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040648847) (lf 7896026214343152943150) (lf 16040648847) (lf 16040648847)) (node (lf 132507057823917) (lf 1044926383417786406) (lf 132507057823917) (lf 132507057823917)) (node (lf 3350935) (lf 140749300858916) (lf 3350935) (lf 3350935))) (node (node (lf 130304812916909) (lf 783705504295010320) (lf 130304812916909) (lf 130304812916909)) (node (lf 135804116164807) (lf 1144014369366474806) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445818464107210014928) (lf 1044949473161969744) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3162479) (lf 140751448440912) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4764852231) (lf 783718705078321192) (lf 4764852231) (lf 4764852231)) (node (lf 1548443) (lf 954849988058808350) (lf 1548443) (lf 1548443)) (node (lf 942147) (lf 107762541953032) (lf 942147) (lf 942147)) (node (lf 1693419988264583256) (lf 107758045659144) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731956877) (lf 100060054945846) (lf 9731956877) (lf 9731956877)) (node (lf 48933166964805) (lf 8855446054063609479208) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 130852286480404) (lf 66528037642313) (lf 66528037642313)) (node (lf 3449251) (lf 1153035863346249742) (lf 3449251) (lf 3449251))) (node (node (lf 88859811084653856798556166) (lf 1144030862041055299) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1974481) (lf 8855392014166615818286) (lf 1974481) (lf 1974481)) (node (lf 13503584176538450182190) (lf 138002669371472) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3227975) (lf 9076843009546522525732) (lf 3227975) (lf 3227975))) (node (node (lf 131403519221927) (lf 900799095143661584) (lf 131403519221927) (lf 131403519221927)) (node (lf 66526963769417) (lf 1144024264971190336) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329415253) (lf 138005219033176) (lf 68727329415253) (lf 68727329415253)) (node (lf 3424633) (lf 891820484265033796) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205152082650513412) (lf 819749701120606252) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1040449) (lf 8855392005370522796062) (lf 1040449) (lf 1040449)) (node (lf 8929278100447367282850) (lf 138005219033096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056427) (lf 1099005860212703240) (lf 2056427) (lf 2056427))) (node (node (lf 5704687637) (lf 116559171977280) (lf 5704687637) (lf 5704687637)) (node (lf 48933703852041) (lf 9371756731943835041836) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108474212521) (lf 134150821412886) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440913) (lf 96768029392918) (lf 3440913) (lf 3440913))) (node (node (lf 57727112241161) (lf 1135030262339436640) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 9298276001523035996206) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 1130512371275055172) (lf 17114718383) (lf 17114718383)) (node (lf 3473751) (lf 8560226090190170095654) (lf 3473751) (lf 3473751))) (node (node (lf 97318390276241) (lf 8855446040869469945872) (lf 97318390276241) (lf 97318390276241)) (node (lf 2056403) (lf 1117024657037197376) (lf 2056403) (lf 2056403)) (node (lf 139104933028053) (lf 1108015261108060268) (lf 139104933028053) (lf 139104933028053)) (node (lf 734173610343907344) (lf 140750776631366) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1335431) (lf 810734798842003486) (lf 1108015258624950360) (lf 1335431)) (node (lf 169332575739940) (lf 9371720695450234617886) (lf 169332575739940) (lf 169332575739940)) (node (lf 6376054815) (lf 9150593983432754987092) (lf 6376054815) (lf 6376054815)) (node (lf 69826975031351) (lf 11811323912) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11611021453) (lf 963865983540813870) (lf 11611021453) (lf 11611021453)) (node (lf 97926681115941660810297348) (lf 783718698434543656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 747682759824424974) (lf 16443547813) (lf 16443547813)) (node (lf 1153061709118619870) (lf 1098975075497836556) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1843345) (lf 954873083104755784) (lf 1843345) (lf 1843345)) (node (lf 15906414733) (lf 9372062976718496792620) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930661) (lf 1107975678689460260) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309861) (lf 747687704002871332) (lf 3309861) (lf 3309861))) (node (node (lf 1417261) (lf 8855148803294062952464) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364932) (lf 9150593965840568942644) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363505) (lf 1044943975603830854) (lf 141303419363505) (lf 141303419363505)) (node (lf 3309923) (lf 108863463030854) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630683653) (lf 1080950779504255006) (lf 4630683653) (lf 4630683653)) (node (lf 12282405033) (lf 8264952079822667284510) (lf 12282405033) (lf 12282405033)) (node (lf 1585320401457315920) (lf 85221680726024) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9372063017957968363734) (lf 107763951239176) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11745222795) (lf 954870335466537012) (lf 11745222795) (lf 11745222795)) (node (lf 12027736550504384708614) (lf 1134999473396121640) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 10402054164) (lf 15638257863) (lf 15638257863)) (node (lf 1157564758855909600) (lf 1107963581577740302) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 95119098552453) (lf 963886874261880867) (lf 95119098552453) (lf 95119098552453)) (node (lf 130855843971214) (lf 900815587818078254) (lf 130855843971214) (lf 130855843971214)) (node (lf 16980484325) (lf 1071947981182058534) (lf 16980484325) (lf 16980484325)) (node (lf 3473729) (lf 1153030367264423972) (lf 3473729) (lf 3473729))) (node (node (lf 6936768500368374268044) (lf 9150368766067990708240) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135254830145746) (lf 8265105215404137693238) (lf 135254830145746) (lf 135254830145746)) (node (lf 1990771) (lf 1130537660848177232) (lf 1990771) (lf 1990771)) (node (lf 3309935) (lf 134152230699096) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11208351879) (lf 954870334661230632) (lf 11208351879) (lf 11208351879)) (node (lf 2056371) (lf 1116979577060065310) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 114359611817992) (lf 1990885) (lf 1990885)) (node (lf 16712130805) (lf 108857557303304) (lf 16712130805) (lf 16712130805))) (node (node (lf 14026940559) (lf 963870381587324982) (lf 14026940559) (lf 14026940559)) (node (lf 57729796874311) (lf 9298275998224501112872) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820872) (lf 17181925396) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178761) (lf 9076861011850404134926) (lf 3178761) (lf 3178761))) (node (node (lf 96218610196615) (lf 1080981571400237142) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027399313) (lf 8265105211006091182126) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735783) (lf 138004279984232) (lf 140203907735783) (lf 140203907735783)) (node (lf 3408201) (lf 1153052357497307172) (lf 3408201) (lf 3408201))) (node (node (lf 131403384938639) (lf 1080943082922835984) (lf 131403384938639) (lf 131403384938639)) (node (lf 12691900407449987498056) (lf 1117009263874179136) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727597867061) (lf 1130533264412213352) (lf 68727597867061) (lf 68727597867061)) (node (lf 3219847) (lf 8560226106682844512324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006739467) (lf 963864889196724268) (lf 1006739467) (lf 1006739467)) (node (lf 385055) (lf 8855401012569777553438) (lf 385055) (lf 385055)) (node (lf 7047258181) (lf 85221546557452) (lf 7047258181) (lf 7047258181)) (node (lf 208915598770268) (lf 140753326931976) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 47832447049751) (lf 117653516083264) (lf 47832447049751) (lf 47832447049751)) (node (lf 114912455614661) (lf 954857684640202796) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063176) (lf 1130494776941264932) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178773) (lf 936839987327189014) (lf 3178773) (lf 3178773))) (node (node (lf 11342766245) (lf 1117024659922944112) (lf 11342766245) (lf 11342766245)) (node (lf 16309215443) (lf 900818886352961588) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 138001863344196) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342681) (lf 9003056034351061729318) (lf 3342681) (lf 3342681))) (node (node (lf 797232803100295312) (lf 9150666003643397701648) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6510321749) (lf 1144050653250650176) (lf 6510321749) (lf 6510321749)) (node (lf 139104664461525) (lf 1099009161364930670) (lf 139104664461525) (lf 139104664461525)) (node (lf 774708755769425936) (lf 1044949469739286608) (lf 774708755769425936) (lf 774708755769425936)))))) (node (node (node (node (node (lf 90119) (lf 900799095143686160) (lf 9076843033735778336848) (lf 90119)) (node (lf 1080961228892078224) (lf 7379454321087469649950) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1024093) (lf 9298113886230101524552) (lf 1024093) (lf 1024093)) (node (lf 9298276040563618513076) (lf 1130538762775740532) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1155085) (lf 1144008874291871788) (lf 1155085) (lf 1155085)) (node (lf 565315) (lf 9150593953745941037086) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 882790748511567884) (lf 7852564549) (lf 7852564549)) (node (lf 141304224653501) (lf 1152999579327774732) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1302683) (lf 131952334995520) (lf 1302683) (lf 1302683)) (node (lf 114362699792580) (lf 1135001672419377196) (lf 114362699792580) (lf 114362699792580)) (node (lf 9150666052578913616040) (lf 1130512369127571492) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326231) (lf 11811880982) (lf 3326231) (lf 3326231))) (node (node (lf 128104984289445) (lf 1144050653250650179) (lf 128104984289445) (lf 128104984289445)) (node (lf 64327135158341) (lf 1116991671687970868) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657386792662171728) (lf 1130534361507938372) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3318163) (lf 1153056755678101542) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 900809546275553310) (lf 1153052362060709992) (lf 1335443)) (node (lf 16443220149) (lf 7822203200455068467230) (lf 16443220149) (lf 16443220149)) (node (lf 1827031) (lf 9372062998708729348180) (lf 1827031) (lf 1827031)) (node (lf 140204444672215) (lf 891802890870751240) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 25840603766799) (lf 1135002771931029550) (lf 25840603766799) (lf 25840603766799)) (node (lf 117111478853765) (lf 7822230227550390878248) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 936833944174329870) (lf 7986815079) (lf 7986815079)) (node (lf 141304359002337) (lf 9076861010750892507148) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1351843) (lf 1008916278633300040) (lf 1351843) (lf 1351843)) (node (lf 129757137633420) (lf 7896017207143898185774) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175177963) (lf 138000521805862) (lf 16175177963) (lf 16175177963)) (node (lf 3260711) (lf 936845490522816548) (lf 3260711) (lf 3260711))) (node (node (lf 97318390292621) (lf 756683906530738192) (lf 97318390292621) (lf 97318390292621)) (node (lf 134155184283844) (lf 900819985864589366) (lf 134155184283844) (lf 134155184283844)) (node (lf 141303419347153) (lf 1130534361642156102) (lf 141303419347153) (lf 141303419347153)) (node (lf 3309929) (lf 140750777352262) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 1134996726899245086) (lf 1105927) (lf 1105927)) (node (lf 1482921) (lf 7379517371482252951582) (lf 1482921) (lf 1482921)) (node (lf 17248821469) (lf 16844505096) (lf 17248821469) (lf 17248821469)) (node (lf 9372058511608756486326) (lf 129754184122376) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6420178585566483398790) (lf 1116991674574110772) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 118210990497927) (lf 8855337967672552390696) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 16845766676) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 882802293517877262) (lf 3219847) (lf 3219847))) (node (node (lf 8412526040113757855906) (lf 1008922877850550356) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 53331750363153) (lf 1116988373153087534) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 140748629696550) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 9002947946860493013028) (lf 3195205) (lf 3195205))) (node (node (lf 8707709976289488437388) (lf 8264952072126085890064) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882133) (lf 9372026953419035902006) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880243) (lf 129752774836312) (lf 16577880243) (lf 16577880243)) (node (lf 3277173) (lf 1071986465498316908) (lf 3277173) (lf 3277173)))) (node (node (node (lf 40133315338247) (lf 1116985074618228776) (lf 40133315338247) (lf 40133315338247)) (node (lf 12685058221) (lf 8265042151815214858270) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 138004279394312) (lf 1892547) (lf 1892547)) (node (lf 17249018101) (lf 1098992666072973320) (lf 17249018101) (lf 17249018101))) (node (node (lf 936845489248256140) (lf 1135007169977540662) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 48933703852101) (lf 7895990184446622285868) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751488355205353373736) (lf 107762541953046) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326217) (lf 129754184122388) (lf 3326217) (lf 3326217))) (node (node (lf 8486322024707362447522) (lf 1135024762163740739) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16174948553) (lf 8855446057362144362542) (lf 16174948553) (lf 16174948553)) (node (lf 16175194287) (lf 134152231018612) (lf 16175194287) (lf 16175194287)) (node (lf 3293515) (lf 936845490657034278) (lf 3293515) (lf 3293515))) (node (node (lf 1071952929991475342) (lf 7896107262643771342864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1827037) (lf 1117010363385823296) (lf 1827037) (lf 1827037)) (node (lf 112434528969722038816768052) (lf 1108013062084804712) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3473789) (lf 1153049061109858372) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 1008913528579162128) (lf 1153051260938453072) (lf 1106053)) (node (lf 12282388627) (lf 6420241643651337650206) (lf 12282388627) (lf 12282388627)) (node (lf 1810645) (lf 9298167929425630068808) (lf 1810645) (lf 1810645)) (node (lf 9298276040562678857908) (lf 96766418583560) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3020038157) (lf 819750794189783086) (lf 3020038157) (lf 3020038157)) (node (lf 1614019) (lf 9298239963929923944478) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 1044920335097200652) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345000124) (lf 7674584201973245181964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 19059671060) (lf 138549404860480) (lf 19059671060) (lf 19059671060)) (node (lf 1486246156182241290) (lf 9371846803936382615596) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7449960523) (lf 1044925283906158628) (lf 7449960523) (lf 7449960523)) (node (lf 3473693) (lf 936857579513495574) (lf 3473693) (lf 3473693))) (node (node (lf 11745468587) (lf 6420178585559972954128) (lf 11745468587) (lf 11745468587)) (node (lf 64327135043605) (lf 9371846808334429126708) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1130538759554515012) (lf 141303419363565) (lf 141303419363565)) (node (lf 3473761) (lf 1044942877501489220) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409359877) (lf 954849988058832926) (lf 9076897092324469669996) (lf 1409359877)) (node (lf 7986405415) (lf 9150368773764572102686) (lf 7986405415) (lf 7986405415)) (node (lf 1826975) (lf 9150666047623862812768) (lf 1826975) (lf 1826975)) (node (lf 140204310421719) (lf 140748494503944) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 96216999387271) (lf 819754099167117364) (lf 96216999387271) (lf 96216999387271)) (node (lf 15369543813) (lf 8264961092519480180776) (lf 15369543813) (lf 15369543813)) (node (lf 7449927751) (lf 1062934733740933134) (lf 7449927751) (lf 7449927751)) (node (lf 141304224751857) (lf 96766552883214) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1351717) (lf 1117002669690388552) (lf 1351717) (lf 1351717)) (node (lf 16040730767) (lf 9297969756748374245422) (lf 16040730767) (lf 16040730767)) (node (lf 15906726061) (lf 1130517866820010022) (lf 15906726061) (lf 15906726061)) (node (lf 3457325) (lf 1071953479344177188) (lf 3457325) (lf 3457325))) (node (node (lf 97318390243469) (lf 774698305040252944) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426915254295) (lf 1080963973643763766) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419314353) (lf 140754334302278) (lf 141303419314353) (lf 141303419314353)) (node (lf 3244397) (lf 1071971072335528016) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764803079) (lf 1144001175226966046) (lf 4764803079) (lf 4764803079)) (node (lf 136351657132200) (lf 9150404802561591132190) (lf 136351657132200) (lf 136351657132200)) (node (lf 942181) (lf 137999849668616) (lf 942181) (lf 942181)) (node (lf 66528440295513) (lf 17181310984) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 44531361898505) (lf 1144013272338382900) (lf 44531361898505) (lf 44531361898505)) (node (lf 8486466154191170060422) (lf 9150539916047970631720) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 127553751547924) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326211) (lf 1098975075632054286) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 1135023665269669972) (lf 1368103) (lf 1368103)) (node (lf 1513262256791027728) (lf 9298059828740921819182) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 13503584177088541573222) (lf 108863463579718) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3342661) (lf 1062939679261392932) (lf 3342661) (lf 3342661))) (node (node (lf 1360147563759845390) (lf 819734301314039824) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 53332287332425) (lf 1080973869248479296) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727597867123) (lf 134150821412952) (lf 68727597867123) (lf 68727597867123)) (node (lf 3277175) (lf 140753864360052) (lf 3277175) (lf 3277175)))) (node (node (node (lf 9740061023700435124228) (lf 783720904101576748) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 532535) (lf 9371846796239801221150) (lf 532535) (lf 532535)) (node (lf 1925283) (lf 138004682096648) (lf 1925283) (lf 1925283)) (node (lf 2072827) (lf 134148203937800) (lf 2072827) (lf 2072827))) (node (node (lf 115460667555987) (lf 109962102112320) (lf 115460667555987) (lf 115460667555987)) (node (lf 48933166948361) (lf 9371729710346070769708) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388489) (lf 138004279394326) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244303) (lf 140751447654420) (lf 3244303) (lf 3244303))) (node (node (lf 1384489) (lf 1080987068958376032) (lf 1384489) (lf 1384489)) (node (lf 123709085524113) (lf 9150666020136072118318) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718439) (lf 17181311131) (lf 17114718439) (lf 17114718439)) (node (lf 3539285) (lf 140749300875302) (lf 3539285) (lf 3539285))) (node (node (lf 97318524493969) (lf 9298113855443775946768) (lf 97318524493969) (lf 97318524493969)) (node (lf 1827027) (lf 1117015860944044096) (lf 1827027) (lf 1827027)) (node (lf 139104664576213) (lf 1071986464089030764) (lf 139104664576213) (lf 139104664576213)) (node (lf 92369916026920) (lf 8560226107782356140102) (lf 92369916026920) (lf 92369916026920))))) (node (node (node (node (lf 1597573) (lf 774708756708950046) (lf 1108013059601662040) (lf 1597573)) (node (lf 1482805) (lf 7822194193255813709854) (lf 1482805) (lf 1482805)) (node (lf 6510338135) (lf 9372081006510169096264) (lf 6510338135) (lf 6510338135)) (node (lf 69827109511223) (lf 96766552817672) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11610988683) (lf 900815587818102830) (lf 11610988683) (lf 11610988683)) (node (lf 11953940565910847266882) (lf 9372080983420424912926) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676933) (lf 1107970729880502284) (lf 15906676933) (lf 15906676933)) (node (lf 141304358953199) (lf 891809492638416908) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 122056462254222) (lf 139648916504640) (lf 122056462254222) (lf 122056462254222)) (node (lf 15906513037) (lf 9150593961442522431532) (lf 15906513037) (lf 15906513037)) (node (lf 1126030764565946538) (lf 1071946881670430756) (lf 1126030764565946538) (lf 1126030764565946538)) (node (lf 3195173) (lf 1108015258624950294) (lf 3195173) (lf 3195173))) (node (node (lf 15772016811) (lf 7822131135164449013776) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726246480931749908) (lf 9298113875234985246772) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074449) (lf 1130517868967493702) (lf 132507192074449) (lf 132507192074449)) (node (lf 3162467) (lf 1107993272284790852) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483134469) (lf 1008895937332641822) (lf 2483134469) (lf 2483134469)) (node (lf 16577388711) (lf 7379508364282998194206) (lf 16577388711) (lf 16577388711)) (node (lf 12986944728738600517712) (lf 9372081019704308629600) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310323383) (lf 1044926379994693640) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11745239183) (lf 107214463828020) (lf 11745239183) (lf 11745239183)) (node (lf 12027664485213765386246) (lf 1008898681950699560) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6912794663) (lf 1098963530759962638) (lf 6912794663) (lf 6912794663)) (node (lf 1157564759124410608) (lf 78071231332366) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 88255274414891845003001860) (lf 1135017070347386952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040845455) (lf 8264961095818015064110) (lf 16040845455) (lf 16040845455)) (node (lf 16980517101) (lf 1130531060959739942) (lf 16980517101) (lf 16980517101)) (node (lf 3375425) (lf 7674728330355460833316) (lf 3375425) (lf 3375425))) (node (node (lf 130304007577741) (lf 7822203192758487072784) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804653068487) (lf 7896107283534492270646) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445818464107210014896) (lf 1130531063778312272) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3211631) (lf 127555160834136) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2617434119) (lf 92369916002344) (lf 2617434119) (lf 2617434119)) (node (lf 2056381) (lf 963857187447767070) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 138001863180296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1693419988264484952) (lf 1044942872669356040) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 97316511015053) (lf 954863187500105782) (lf 97316511015053) (lf 97316511015053)) (node (lf 57729259987013) (lf 9150593959243499175976) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 138004682096660) (lf 66528037642281) (lf 66528037642281)) (node (lf 3482023) (lf 1044913185855569934) (lf 3482023) (lf 3482023))) (node (node (lf 88859811120682653817520134) (lf 1144030866671910996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712273) (lf 9150539919346505515054) (lf 1712273) (lf 1712273)) (node (lf 140203907735787) (lf 11812429912) (lf 140203907735787) (lf 140203907735787)) (node (lf 3260743) (lf 1153049058962374692) (lf 3260743) (lf 3260743))) (node (node (lf 131403519221903) (lf 954842291477413904) (lf 131403519221903) (lf 131403519221903)) (node (lf 12691792317210438565960) (lf 963886874261880896) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329415221) (lf 17181139032) (lf 68727329415221) (lf 68727329415221)) (node (lf 3449251) (lf 8560181070686570725444) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152083120300038) (lf 94568939257900) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 450607) (lf 9150539910550412492830) (lf 450607) (lf 450607)) (node (lf 1876069) (lf 17181138952) (lf 1876069) (lf 1876069)) (node (lf 2072701) (lf 1108013059601661960) (lf 2072701) (lf 2072701))) (node (node (lf 10182981059645083369476) (lf 116553870237760) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729796874249) (lf 819749694476828716) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803273) (lf 135250333057046) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457297) (lf 936838887815544854) (lf 3457297) (lf 3457297))) (node (node (lf 57727112224777) (lf 1135030264486920288) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430150867) (lf 9372062977818008420398) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 936856485035114564) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3178841) (lf 9002947947960004640806) (lf 3178841) (lf 3178841))) (node (node (lf 132503030833321) (lf 9150593946049359642640) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728667) (lf 1135039055815114816) (lf 1728667) (lf 1728667)) (node (lf 139104933028021) (lf 1130538762238869612) (lf 139104933028021) (lf 139104933028021)) (node (lf 711647910458277904) (lf 1153049061244076102) (lf 711647910458277904) (lf 711647910458277904))))) (node (node (node (node (lf 1597575) (lf 819744752982736926) (lf 140753461166168) (lf 1597575)) (node (lf 169332575739924) (lf 6641611579735509680158) (lf 169332575739924) (lf 169332575739924)) (node (lf 8523603999) (lf 9298167936022699835476) (lf 8523603999) (lf 8523603999)) (node (lf 113038991888536552793096246) (lf 11811340296) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11610988677) (lf 1008901984982138926) (lf 11610988677) (lf 11610988677)) (node (lf 11953940565910645915652) (lf 7379481348182792060968) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 1130494775464869902) (lf 15369543845) (lf 15369543845)) (node (lf 1153061709118554334) (lf 1107982274752593932) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 15033680016) (lf 954873077803057219) (lf 15033680016) (lf 15033680016)) (node (lf 129757137731780) (lf 9372080991117006307372) (lf 129757137731780) (lf 129757137731780)) (node (lf 68727060930605) (lf 1130538757407031332) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326245) (lf 9002758795676143108132) (lf 3326245) (lf 3326245))) (node (node (lf 59926403915789) (lf 9150296708473952649232) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960574963908) (lf 9298167918430513791028) (lf 120960574963908) (lf 120960574963908)) (node (lf 132507191877809) (lf 1130531063107223622) (lf 132507191877809) (lf 132507191877809)) (node (lf 3342691) (lf 1044943977013116998) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630814725) (lf 1080971123556745246) (lf 4630814725) (lf 4630814725)) (node (lf 1499317) (lf 8855247890182446678046) (lf 1499317) (lf 1499317)) (node (lf 1585320401323098192) (lf 137998238859272) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9372063017957968363702) (lf 108863462883336) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 96217938911367) (lf 963869287243235380) (lf 96217938911367) (lf 96217938911367)) (node (lf 14430052551) (lf 1144006672785080360) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 90170355646484) (lf 15638257831) (lf 15638257831)) (node (lf 1157563659344281824) (lf 792723703900438542) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 125905692598437) (lf 963886879429279828) (lf 125905692598437) (lf 125905692598437)) (node (lf 130856783577230) (lf 954858784151830574) (lf 130856783577230) (lf 130856783577230)) (node (lf 139104127590573) (lf 1130534359494672422) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506497) (lf 936838888352776228) (lf 3506497) (lf 3506497))) (node (node (lf 8707709976289488486564) (lf 9297942718657935556624) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 135254360342726) (lf 8855446061760190873654) (lf 135254360342726) (lf 135254360342726)) (node (lf 7986913395) (lf 140751448268880) (lf 7986913395) (lf 7986913395)) (node (lf 3342703) (lf 135251742343256) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13355835527) (lf 963862690173468712) (lf 13355835527) (lf 13355835527)) (node (lf 1400987) (lf 1134993975837982750) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 138002668584968) (lf 1876163) (lf 1876163)) (node (lf 141303956300009) (lf 1044943972181000200) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 114910844559503) (lf 1008906383028650038) (lf 114910844559503) (lf 114910844559503)) (node (lf 44535120453641) (lf 6641611587432091074604) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487820840) (lf 90170355646486) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211529) (lf 96768029392916) (lf 3211529) (lf 3211529))) (node (node (lf 127005338443943) (lf 1117010366271782998) (lf 127005338443943) (lf 127005338443943)) (node (lf 16175079633) (lf 8855401021365870575662) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 129754184507500) (lf 16175194343) (lf 16175194343)) (node (lf 3424585) (lf 1153055656032239652) (lf 3424585) (lf 3424585))) (node (node (lf 792729753094504590) (lf 1116971880478670864) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12691900407449987481672) (lf 1135023662652096576) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528306044981) (lf 1071984265065775208) (lf 66528306044981) (lf 66528306044981)) (node (lf 3375485) (lf 9076734940747651481668) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9597722763) (lf 1008900885470511148) (lf 9597722763) (lf 9597722763)) (node (lf 1040431) (lf 9150548917749667250206) (lf 1040431) (lf 1040431)) (node (lf 7047258149) (lf 137998104690700) (lf 7047258149) (lf 7047258149)) (node (lf 1711436585663037532) (lf 140753461166088) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10256632915856606773254) (lf 117660831105088) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 128106595147973) (lf 963864884029161516) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 96768030367780) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195157) (lf 1044926379994693654) (lf 3195157) (lf 3195157))) (node (node (lf 11879653543) (lf 1135043456478969976) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 954862082686713908) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 1044942876092203076) (lf 62129856913489) (lf 62129856913489)) (node (lf 3359067) (lf 9076843010646034153510) (lf 3359067) (lf 3359067))) (node (node (lf 1080961229026328744) (lf 9298275985030361579536) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8389402717) (lf 1144052852273938496) (lf 8389402717) (lf 8389402717)) (node (lf 139104664461493) (lf 1130537662861443182) (lf 139104664461493) (lf 139104664461493)) (node (lf 783715955024183312) (lf 1098992666073038928) (lf 783715955024183312) (lf 783715955024183312)))))) (node (node (node (node (node (lf 548871) (lf 900827137522073616) (lf 1153049061915164752) (lf 548871)) (node (lf 12282405043) (lf 8264898036627138740254) (lf 12282405043) (lf 12282405043)) (node (lf 15101305045) (lf 9371900862525073948744) (lf 15101305045) (lf 15101305045)) (node (lf 9298276040563618382004) (lf 140754334679156) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1140957195) (lf 1144021519279570988) (lf 1140957195) (lf 1140957195)) (node (lf 581699) (lf 9298167906335885885470) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1130512367516958732) (lf 7852564517) (lf 7852564517)) (node (lf 141304224522429) (lf 96766418649100) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269907) (lf 131948912074816) (lf 1269907) (lf 1269907)) (node (lf 127556839325892) (lf 1144008871808335916) (lf 127556839325892) (lf 127556839325892)) (node (lf 1925227) (lf 936838892849070116) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 127555160834070) (lf 3375389) (lf 3375389))) (node (node (lf 15637749925) (lf 1144052854756982908) (lf 15637749925) (lf 15637749925)) (node (lf 64327403610181) (lf 1135006070465888308) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657386792662138960) (lf 1098986071620747332) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3375457) (lf 891820490170613828) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7158066364012550996100) (lf 900806791725080606) (lf 1153055660595642472) (lf 7158066364012550996100)) (node (lf 16443154597) (lf 7895990176750040891422) (lf 16443154597) (lf 16443154597)) (node (lf 17114587351) (lf 9150593984532266614870) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672183) (lf 936838887815544840) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9961376916589078724614) (lf 1135014320159031342) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 125907571875973) (lf 9150395800859894513704) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 85221681332238) (lf 7047274567) (lf 7047274567)) (node (lf 141304358969585) (lf 1153051256375050252) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1368227) (lf 1008916280780783688) (lf 1368227) (lf 1368227)) (node (lf 14966988999) (lf 8264952088618760306734) (lf 14966988999) (lf 14966988999)) (node (lf 132507057873069) (lf 882796796832153638) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309863) (lf 96768029818916) (lf 3309863) (lf 3309863))) (node (node (lf 95119232770189) (lf 7379454313390888255504) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 954863182198341686) (lf 1761367) (lf 1761367)) (node (lf 141303419347121) (lf 1130537660177088582) (lf 141303419347121) (lf 141303419347121)) (node (lf 3342697) (lf 114361021169744) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1006706695) (lf 1134993975838007326) (lf 1006706695) (lf 1006706695)) (node (lf 16711590057) (lf 7896026205547059920926) (lf 16711590057) (lf 16711590057)) (node (lf 17248821457) (lf 90170355646472) (lf 17248821457) (lf 17248821457)) (node (lf 2039929) (lf 130853695766536) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1116991671687995444) (lf 1187857) (lf 1187857)) (node (lf 15503909063) (lf 9150485872852442087464) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 107762541953044) (lf 16577781927) (lf 16577781927)) (node (lf 3227907) (lf 936845489046421518) (lf 3227907) (lf 3227907))) (node (node (lf 8412490009117514285188) (lf 1117009266760155220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62127843385361) (lf 1135002771931004974) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856897071) (lf 140754334040102) (lf 62129856897071) (lf 62129856897071)) (node (lf 3227973) (lf 9076734923155465437220) (lf 3227973) (lf 3227973))) (node (node (lf 1433647) (lf 9150395787665754980368) (lf 1433647) (lf 1433647)) (node (lf 53332287348809) (lf 954873077803057216) (lf 53332287348809) (lf 53332287348809)) (node (lf 16309182643) (lf 138004547862616) (lf 16309182643) (lf 16309182643)) (node (lf 3309941) (lf 1108015262517346412) (lf 3309941) (lf 3309941)))) (node (node (node (lf 40134925950983) (lf 1134999476013858856) (lf 40134925950983) (lf 40134925950983)) (node (lf 16980091061) (lf 8855337962174994251806) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 129752774836232) (lf 1892515) (lf 1892515)) (node (lf 16712114409) (lf 1107999865461932040) (lf 16712114409) (lf 16712114409))) (node (node (lf 1204243) (lf 1135014320695902262) (lf 1204243) (lf 1204243)) (node (lf 57729796874309) (lf 8855220876281263800364) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 138001863180310) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195149) (lf 17181310996) (lf 3195149) (lf 3195149))) (node (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399313) (lf 9150593962542034059310) (lf 14027399313) (lf 14027399313)) (node (lf 17114718443) (lf 138005085290612) (lf 17114718443) (lf 17114718443)) (node (lf 3244369) (lf 96768164036646) (lf 3244369) (lf 3244369))) (node (node (lf 97318524526761) (lf 9150485859658302554128) (lf 97318524526761) (lf 97318524526761)) (node (lf 1810643) (lf 1135024762163740736) (lf 1810643) (lf 1810643)) (node (lf 139104933028083) (lf 1130538761970434152) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506557) (lf 9076861041537218084932) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 1135014318145765392) (lf 1153052360450097232) (lf 1138821)) (node (lf 16308953267) (lf 6715389548831227346974) (lf 16308953267) (lf 16308953267)) (node (lf 16980353237) (lf 9371954905720602493000) (lf 16980353237) (lf 16980353237)) (node (lf 2023543) (lf 76971719622664) (lf 2023543) (lf 2023543))) (node (node (lf 9887652990688889487364) (lf 95668450885678) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1630403) (lf 9372026940224896368670) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 1062934733606715404) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513899808129212) (lf 1153011673955860492) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 19059671052) (lf 138546787147840) (lf 19059671052) (lf 19059671052)) (node (lf 15906513093) (lf 7896161321232462676012) (lf 15906513093) (lf 15906513093)) (node (lf 16040960235) (lf 1130531060825522212) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 140750776483862) (lf 3490077) (lf 3490077))) (node (node (lf 11611234443) (lf 6715326490739862650896) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632900) (lf 8265096207105371308084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 140750642962500) (lf 132507192107217) (lf 132507192107217)) (node (lf 3490145) (lf 1062957276011003972) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 963857187447529502) (lf 1153056760375722092) (lf 2483101701)) (node (lf 65424633159703) (lf 9297942726354516951070) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587295) (lf 9372026976508780085344) (lf 17114587295) (lf 17114587295)) (node (lf 140204310421687) (lf 96768163627016) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9731956871) (lf 98960341893155) (lf 9731956871) (lf 9731956871)) (node (lf 8412670170696942895236) (lf 900812289283194920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1130533258372415502) (lf 7449927719) (lf 7449927719)) (node (lf 141304224751841) (lf 882783596853772302) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 29140078370853) (lf 1117002666804314179) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040845511) (lf 9371756733043346669614) (lf 16040845511) (lf 16040845511)) (node (lf 139104396091621) (lf 91269867700262) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359023) (lf 1098975077108449316) (lf 3359023) (lf 3359023))) (node (node (lf 130304007577765) (lf 6641611572038928285712) (lf 130304007577765) (lf 130304007577765)) (node (lf 65426780905495) (lf 1116992771199598646) (lf 65426780905495) (lf 65426780905495)) (node (lf 132506789224625) (lf 114359611883600) (lf 132506789224625) (lf 132506789224625)) (node (lf 3260781) (lf 1098992670099800144) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1543626759) (lf 1144021518340046878) (lf 1543626759) (lf 1543626759)) (node (lf 1548467) (lf 9371765731446508404766) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 11812429832) (lf 827459) (lf 827459)) (node (lf 66528306077785) (lf 891820483057057800) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 44531361882121) (lf 1144021519816441908) (lf 44531361882121) (lf 44531361882121)) (node (lf 1646665) (lf 9298113868637915480104) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 138004279394324) (lf 66527500738633) (lf 66527500738633)) (node (lf 3350935) (lf 140749300678670) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 1135023667417153620) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712329) (lf 7896161322331974303790) (lf 1712329) (lf 1712329)) (node (lf 110621361578709332567834670) (lf 138001998282822) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3162439) (lf 140748494929956) (lf 3162439) (lf 3162439))) (node (node (lf 97318524510375) (lf 8264961079325340647440) (lf 97318524510375) (lf 97318524510375)) (node (lf 66526963769429) (lf 1117002666804314176) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306159701) (lf 138005084799064) (lf 66528306159701) (lf 66528306159701)) (node (lf 3309943) (lf 140753998577782) (lf 3309943) (lf 3309943)))) (node (node (node (lf 9740205138888510980100) (lf 878297596391964716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 532527) (lf 7896161313535881281566) (lf 532527) (lf 532527)) (node (lf 1990851) (lf 138005084798984) (lf 1990851) (lf 1990851)) (node (lf 2089211) (lf 135247849783304) (lf 2089211) (lf 2089211))) (node (node (lf 3556941843) (lf 109955995164736) (lf 3556941843) (lf 3556941843)) (node (lf 57729259970569) (lf 810742495222071340) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 129752774836246) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260687) (lf 134148203937812) (lf 3260687) (lf 3260687))) (node (node (lf 22542605918217) (lf 1117015863829921888) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178546321) (lf 9298239972726016966702) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773452463) (lf 17181925552) (lf 140203773452463) (lf 140203773452463)) (node (lf 3359063) (lf 1153029267886997542) (lf 3359063) (lf 3359063))) (node (node (lf 132503030849705) (lf 9371900831738748370960) (lf 132503030849705) (lf 132503030849705)) (node (lf 2056415) (lf 1135030259721961536) (lf 2056415) (lf 2056415)) (node (lf 139104664576181) (lf 1130534364192292972) (lf 139104664576181) (lf 139104664576181)) (node (lf 10939293760) (lf 1153035867104346182) (lf 10939293760) (lf 10939293760))))) (node (node (node (node (lf 1138823) (lf 878296495940796446) (lf 140753058463832) (lf 1138823)) (node (lf 64324987297813) (lf 7895981169550786134046) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523620447) (lf 9150548947436481200212) (lf 8523620447) (lf 8523620447)) (node (lf 66528440148023) (lf 140747017928712) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95117487743109) (lf 900827139535339566) (lf 95117487743109) (lf 95117487743109)) (node (lf 11953868501719538221060) (lf 774711499179786280) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676901) (lf 85221680775182) (lf 15906676901) (lf 15906676901)) (node (lf 9445881521099734106334) (lf 936845488912203788) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302673) (lf 139646432993344) (lf 1302673) (lf 1302673)) (node (lf 15906611397) (lf 9371954890327439704108) (lf 15906611397) (lf 15906611397)) (node (lf 1941613) (lf 1130534359360454692) (lf 1941613) (lf 1941613)) (node (lf 3227941) (lf 792724804888477732) (lf 3227941) (lf 3227941))) (node (node (lf 15771984011) (lf 7895918111459421437968) (lf 15771984011) (lf 15771984011)) (node (lf 134704470319301) (lf 9371900851529957670964) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074417) (lf 108862053744710) (lf 132507192074417) (lf 132507192074417)) (node (lf 3195235) (lf 140750643134532) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630618117) (lf 1008893184392585246) (lf 4630618117) (lf 4630618117)) (node (lf 135801968418983) (lf 7822230222052832739358) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401457348696) (lf 9372081032898448162936) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204310192311) (lf 1098969576328445960) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 96217938911371) (lf 900827139937992756) (lf 96217938911371) (lf 96217938911371)) (node (lf 12027736542807803314182) (lf 1080956277062369320) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 1130537656418992142) (lf 16040927463) (lf 16040927463)) (node (lf 1157564759124410592) (lf 1044913185855029262) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 88255274414894044026257412) (lf 1144024264971190339) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130856783577286) (lf 9150404811357684154414) (lf 130856783577286) (lf 130856783577286)) (node (lf 139104396091565) (lf 1062940781927301158) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408193) (lf 1153029267752779812) (lf 3408193) (lf 3408193))) (node (node (lf 103915460010125) (lf 7895990169053459496976) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951430) (lf 8265042165009354391606) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8892402629997261095088) (lf 1062963871671484496) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3244399) (lf 129754184122456) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4764917767) (lf 900812295390167080) (lf 4764917767) (lf 4764917767)) (node (lf 1466539) (lf 1008893184392560670) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 108862053597192) (lf 1892581) (lf 1892581)) (node (lf 141303956300021) (lf 140750642249736) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 114908697059469) (lf 954863182198366262) (lf 114908697059469) (lf 114908697059469)) (node (lf 40136939708425) (lf 9371954888128416448552) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 134150821412884) (lf 62129453998121) (lf 62129453998121)) (node (lf 3514795) (lf 140747018534926) (lf 3514795) (lf 3514795))) (node (node (lf 88859811120685952352403462) (lf 1008923975214694486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101206729) (lf 9298113871936450363438) (lf 15101206729) (lf 15101206729)) (node (lf 16175194347) (lf 16845766744) (lf 16175194347) (lf 16175194347)) (node (lf 3293511) (lf 9076861023945032040484) (lf 3293511) (lf 3293511))) (node (node (lf 96218744414351) (lf 963849490866372624) (lf 96218744414351) (lf 96218744414351)) (node (lf 12691900407449987498068) (lf 1008922871206674496) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 64329148440629) (lf 17181925464) (lf 64329148440629) (lf 64329148440629)) (node (lf 3539321) (lf 1153030369411907652) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9740205152083120300036) (lf 954857689941966892) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 450591) (lf 9298113863140357341214) (lf 450591) (lf 450591)) (node (lf 7315726437) (lf 17181925384) (lf 7315726437) (lf 7315726437)) (node (lf 1711436585663037532) (lf 140753058463752) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 30238650327059) (lf 116561319460928) (lf 30238650327059) (lf 30238650327059)) (node (lf 57730333745161) (lf 9371765739143089799212) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789159081) (lf 17181925398) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490065) (lf 1044925280483049494) (lf 3490065) (lf 3490065))) (node (node (lf 1333122667058069512) (lf 1144037461594194016) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 16309199059) (lf 9372080992216517935150) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 1130517868833275972) (lf 1974385) (lf 1974385)) (node (lf 3211609) (lf 1044926379995103270) (lf 3211609) (lf 3211609))) (node (node (lf 132503030833297) (lf 9298167898639304491024) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967398977690) (lf 1144046255204073536) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 136905641205973) (lf 140753327317100) (lf 136905641205973) (lf 136905641205973)) (node (lf 878288798419763216) (lf 9076861042636729712710) (lf 878288798419763216) (lf 878288798419763216))))) (node (node (node (node (lf 1204363) (lf 819741998096760862) (lf 140753863868504) (lf 1204363)) (node (lf 1387172460461588500) (lf 6715398556030482104350) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101321431) (lf 9371954912317672259668) (lf 15101321431) (lf 15101321431)) (node (lf 140204444672243) (lf 127550328324104) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 774698310208405636) (lf 1008901980485607470) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 14295834821) (lf 8264925063722461151272) (lf 14295834821) (lf 14295834821)) (node (lf 9003074085041038983332) (lf 96767426281486) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1148555360443678942) (lf 140749300662284) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1335331) (lf 954873085252239432) (lf 1335331) (lf 1335331)) (node (lf 120960239304844) (lf 6715425586424339398702) (lf 120960239304844) (lf 120960239304844)) (node (lf 13429788193594314408036) (lf 140748495478820) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162407) (lf 1153012775078117412) (lf 3162407) (lf 3162407))) (node (node (lf 164929764360204) (lf 9297870661063897497616) (lf 164929764360204) (lf 164929764360204)) (node (lf 134155184283858) (lf 9371954894725486215220) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419347177) (lf 1062958374113345606) (lf 141303419347177) (lf 141303419347177)) (node (lf 3178857) (lf 1062958375522631750) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074117765) (lf 1116982328389730334) (lf 11074117765) (lf 11074117765)) (node (lf 16711606453) (lf 9297969747952281223198) (lf 16711606453) (lf 16711606453)) (node (lf 15101321425) (lf 10402037768) (lf 15101321425) (lf 15101321425)) (node (lf 9372063017957968232630) (lf 114361021104136) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10671480967) (lf 963877534721294388) (lf 10671480967) (lf 10671480967)) (node (lf 15503794375) (lf 7822320299542938452008) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 91269867290644) (lf 16577847527) (lf 16577847527)) (node (lf 3162371) (lf 7674584203072756809742) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499013) (lf 963886874261880899) (lf 99517413499013) (lf 99517413499013)) (node (lf 130856783495310) (lf 963865983540789294) (lf 130856783495310) (lf 130856783495310)) (node (lf 15906676909) (lf 1098969578946330662) (lf 15906676909) (lf 15906676909)) (node (lf 3522881) (lf 8560226089090658467876) (lf 3522881) (lf 3522881))) (node (node (lf 8707655931444491223180) (lf 9371729694952907980816) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135254830145734) (lf 9150593966940080570422) (lf 135254830145734) (lf 135254830145734)) (node (lf 16577896691) (lf 140754334384208) (lf 16577896691) (lf 16577896691)) (node (lf 3408241) (lf 17181311064) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13356032135) (lf 1008898686447255592) (lf 13356032135) (lf 13356032135)) (node (lf 2056363) (lf 1144001175226941470) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 10402594824) (lf 1876131) (lf 1876131)) (node (lf 17249018103) (lf 140750776483848) (lf 17249018103) (lf 17249018103))) (node (node (lf 11879456909) (lf 1116992774085738550) (lf 11879456909) (lf 11879456909)) (node (lf 57730333745223) (lf 783720897457799212) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807456308923179341512744) (lf 91269867290646) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227913) (lf 936838887815544852) (lf 3227913) (lf 3227913))) (node (node (lf 100616656707719) (lf 1117010363385823299) (lf 100616656707719) (lf 100616656707719)) (node (lf 15101206673) (lf 9150548926545760272430) (lf 15101206673) (lf 15101206673)) (node (lf 132507192058031) (lf 138004548419692) (lf 132507192058031) (lf 132507192058031)) (node (lf 3457353) (lf 1153056755543883812) (lf 3457353) (lf 3457353))) (node (node (lf 1071953480082866342) (lf 1134986279256588304) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 778333) (lf 1144030862041055296) (lf 778333) (lf 778333)) (node (lf 66528305913909) (lf 1130534363923857512) (lf 66528305913909) (lf 66528305913909)) (node (lf 3391869) (lf 1153035866970128452) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11476770955) (lf 1008913530458210348) (lf 11476770955) (lf 11476770955)) (node (lf 1040415) (lf 9298122870339612098590) (lf 1040415) (lf 1040415)) (node (lf 7852630117) (lf 738675560435449868) (lf 7852630117) (lf 7852630117)) (node (lf 141304224719085) (lf 140753863868424) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10256777031044682629126) (lf 123156241842240) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 128107132035271) (lf 1008900880973955116) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 138000521789476) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277077) (lf 107763951239190) (lf 3277077) (lf 3277077))) (node (node (lf 128104984289447) (lf 1135043453861691459) (lf 128104984289447) (lf 128104984289447)) (node (lf 16309182611) (lf 963869282075672628) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 1130531062973005892) (lf 62129722695761) (lf 62129722695761)) (node (lf 3391835) (lf 1153049059096592422) (lf 3391835) (lf 3391835))) (node (node (lf 8855234388183685070992) (lf 9372062961325334003728) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 794717) (lf 8265096218100487585864) (lf 794717) (lf 794717)) (node (lf 139104664330421) (lf 1108016360619688046) (lf 139104664330421) (lf 139104664330421)) (node (lf 819744752043212816) (lf 1107999865461997648) (lf 819744752043212816) (lf 819744752043212816)))))))
set_option maxRecDepth 524288 in
private def p33240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c27084df0c8e15dc2bc8f4322d23d228bdd1751e72129c0229179a2a601ca8bbc7d90db601ca8bac02d1dbd42fe79a8e2705de01148ba805f1e3205cc018828500e63cf476f90bf0db906960d881a504c545d679c84a71e6a389c1778031008a3bd48b9c2851e7a3b7c1d5838905720a6c8b8d07d0ea145be3c28726a2db1c848b5c7db0e8a0a628b4c12302aa450c0a9822b1e8e071c25f869521f6459e2348574a2cb0c6c79a80310531458e23b8f4108f6458618d8f34a2bf11dc270515d89c2456e867879ea2b3150c2348602a2af0a142428387053545560bf8f24a2a71b948a8c7330eb20ada8a7c28705690efe10a8608877b0ef41f683bea29b0dd41dd514b8b7e1264239514987120a6a81ec28d2079451e0248101000601ca8a2c03100e5450e1179130a28300bc0158e8ca27f0a1c15c80ff227b44943aa513b89620ebc15c5117a22e013489cc7a500e644de3c286e2a26b12343338500a267013c03d800aa263048c895512f8e461bb63e586eca25b43a4039512b895201540aa51298b7e196c32051278e4a44963dc8702a247109415e83b6a0f7017c83d512188520eea88fc42b0ac21a5a88ec301091e13ea88dc3e907ca1a6a306c125007e050a303c60d08b6181a396c7c30e5944662ed85df17b9445e25384e0a22b12740a5511380fa027a888c5bf0c09443e2df84990c0944361198262a21711c4013510988ae11642ba51078e661e9a882c49520c5440e3ec874f056d04ce0908035033a04ca880c5bf21f543fe03e80c4a1fb19bc33686b68c8716fc304463f8c7e118c321416b824e131c0b550fb897e1a5431e50f9877218ea87bc3770b9143d6094818f004d437e02690dea1e7006c23950f1896a0ade14382b6a1df0a1c02c82b8a1db1c643e2c7b90f8943ae09384c308e543a639f86daa1cf094c1fb50e588420ce24e1d0e5139217644e150e58bb6177c4f6471580e21c54871c7db0db9438639f879ea1bf0a1c15b90dd80e2436e3a787d90db5436617a82db18b1435e1c787e30ed71f543b550d588e619c42e183f68fbf12dc27e46d18fbe1b44869c789086d1f4e3f186530da71b4c3e950d1850a0a62867c7d90e9d43361f5831ea197048409950a78ce2429a85ec28508f60b9c14c46e98dd21c5a853c5c107ed3c3e23d82eb09c13c362ff868c9df710a408a4ef9885e1a7275dc40d053e0c7a75cc66f084e18dc34d4eb78bf617b42394eb587f60f342194eb38cda103c2f986909d6310dc1c5810c8d1f10443474eaf8ce610ac2b3869c9d5b19b4346868f0b7e124c23946c580161b143614eab8ef21b8238ec47d026501960248065009a012c77c8f01008e3ac40e880cf1e1a031c38e8f0f0b62080a38ec04900ca01340258ef902fa3c02032c0cf0092012c023804500ca3c0c77d8eb3024e132438e40658092012c0238eab00ca0124023832b06523ae2032c4c9024e011475680650e3b05f40b340659d5a0124023804503a20194323871d02b23aa475b82351d76193475a4ea98b5e0bfc28140659d5a074403180650092011c85e81591d6a08d41218ebb1d522b1c25582ff05f63adc7578389214d3ab6024804d008e3ab21ccc39707320fda864c4310239431e09384bd02fe059a226c61d089a1382862c48d09f9429e0038001214d430e1078262a183103419150bf87121b143a2829a8d3f19bc34f50bd809201340238045024e13240b4817d1d5942de14690b6a1770a340928043004d42e61ba83f6a16f0d3c15750b58b563e92659c40d07ed1f1e3ed86fc8f671f643d946cb8d961f1a658ccb319620fda859c7850e9540fe2d7903e9d570cac75550b1888e0472857c7db0e291c7609384c902fa05a2367c6cf0e3942b601380838212020a855c0c7023942a60e78262a10f421c14d50a788f61384834829a8ef31ee43bc4fcb894612947e54eb39d66074477d50a58cfe1af2851c40906a20c7a850c32b21413ab6780832b1d59428619481e0a13f19bc0b584c3098e1a7a84ec12702d5426e06181e0a13310341ce5097a0e610e284ac66f085615cc34e5093824e13240b5509188120d8c18f508f8a8241ba846c6a317dd422e35486a117dd42261ba83a28e8f1d1c374c7cb0dd1421e07a90858e92420e3dc86fe8f5b1f2c3d650818b7e180a83fc66d0d1d41f63ed8744a0f713240b450798f5a1f2c3a350778f0e1dbe3f5876ea0eb1bdc3c45073a06e1e22838c74b0f0a1c6a837c411064941b63a287db0eed41ae39887d50e151a663378698a0d31d143ed87a0a0cf09cc13e8b3aa0cb13540978f28a0c7143c2a150618e621f543f1505f831a077a82ec4b909f5141622b863c8a07140c22b8504a0b71c3c3f35059897e18f23e0c2ab07491b5636a87c0a0af04a40958262a0ab06340e0471f8e3e1f643a150538cda09a42a08690a0a31014827c5db0cf11c2639b86f78fc21c2236bc73d01a21b5c37b504d85220fda81cd0390b11412e2e5839ea093101428e867aa08f081c822c18d04ca098a821c405021941062028678a07f0624101503d89320aba3cac7130e7f1f6438f46d98db21cfa360c6c10f2a1152397c7eb0e5d40ee1ba839e8b0b161433d90398f7e40de3f087dea06b09940de470f8dae1c3a819c08d021e10f606887090fc21bc221dc3ff02190f7e21e83df087540c628a825d07ed) (ReplayFast.packedGroup 6 0x8ac8bb81c702ae1c843ed87452331421e142824d042a3cf476f8ef501d20e248435177a35a080a37fc23702da1e5c8de8f35050a12ec0e78f191e4a01a403180c71a12341c8dc8f411e7a466c3a587490f0a1ee43cd87270f761bfc8df8ebf0a9e13f4102848d1e8a0e1c8bf824d042a3b7c8bb8ef4a2ff08cc0d2454f824615dc2cb8f43095e072c284917f02ae153c11591d6a37f031c8df51d78d2618f28dfcf3d237a3cd40918d091a0e46fc0e381d51e8612bc0ab822b049a085476f8ef501d20e2407a51bf897643fc10181fb066616b40d28ef9046645ce2e2863c8f2f08dc0e7806900c63ce478c84b5050e3c94091816d1e7a3b7c77a80e9075645cc15c8f350ea21d5c3aa848f0fb61e143dc87970e8a1eec3818101045608bc8b28f471e8212e48bf84fd236618f28c6c0e9020145de07480f4839f08dc0b680c7024e12f40b381691e4a073c6848d070462098c0d891ad040945ae8b48f43097a049c0b68167038e3ce48df918d095a475c7a051418f76154211bc2370096011c8bb8f18a25b06248d68502846f08dc7a391411e323bd48ba84b3024608bc8968154a28345d48a0916b1e71476606491779e4a458475f516b9e4a01cc0bf91bd1e6a0a148b586dca2c307448635141a3b245dc01891612281477623291db88ce009a8ecc04d046e3d1c7a091d91e323bd48c0c287045e44ec8c5916fa2de1d5a8bbc2371e8e01348bb9180a3b308dc7a384b1009a0ac425e8f25218e05fc8b481c7231a3d0c8ebc7570a121e143dd85510aee467e27e8503091e0c128c0c4b1056d08de11b8f1923023ce48cf828f09723424683803122823cd417e82cd07660ed48eac31907ed467e79e804b233d46ae24791aaa3a70ecc1fb519fa33e01ca8c0c2371e32012c8c0804b238b45d40395197884a0fda8c7d0f122ef45dc3a75155871a3d1211bc4b91a12341c09391971e723cf48aa816702d246f411b8f351dea0a14018804900e61b743ed8745231e455c14d8f4507063c9424685bf0c06099c8545197824e12e4026915502d208ac77a91c500e6000c79e83ab02021c0c3dc8755232d471602686e50e661d648cbcf25231b45a47a19185895a0ada228c7db0e8a455a15acf3f056a46548c2816d08ea3c9422884bb237a13f479a85a309023d02228d197230a463478c8f2502da114479c5151a2a21ca2228cf47009611d4228844b235e12dc7a18f3d22fa1d5c3c2872723a646b48e251d39e8e47461178ef4a32f46148c68f19009605b423a844f089612e48dc85011e8211fc2408f451e6a0bf479e8f39232e44a41d391a5a34a0ae28c6d185097a463479e5185a32a46128e7c61f08e54736026917ca39310ac34f5185a39201dc8c251cb846e098a8e4cf4109023cd48c291c7a33a46f28c2cf39009a3cf403a844f08961b94399875905720eac77a42b59e7e461415a51bb85fa13fa8c2d1952309468e02491baa30b4614245816d238e12ec8d151c7a30a46e47a3816d1e72013479285a30a063cf4182917d0e9e1f6436d806f063645028e2c157038e072c75f91c381b2080a8e0c7db0f2e11528dfc48b02da468a8dcc48b02da12e48d151b1824e05a28c2d1952309178e018838722ae178c365c6cb0e9546168c284bb02da3cf48de8f35006246fc78c804b236213f424691b91e8946fe8c28f3d097646328dec4bb05fa123c280518d824e05b40b38f2503a23afc023918d091e123479a8f45237700c48dcd157236f438c037518da31a3d228dac503236346b47925185a32a3ce48c284b91e8e013479e917d234b1d3c3ec86db236946167a08f3d02da3c9402691b1234a3c6425a9197024601348c291b5a2ea01ba8d9c6930aee165c7a185090a99461614386dd0dca1f6c39987970eb245fc8c282b8a32f08ac8cb8ef4a3633d1c8be874f0fb21b6c03780311e6a123c8d75197809a0a1c1d59197057146be27e91ad8b5a3d228bfc45b0b7613f422a859722fd46960268287024e12f40b48ef5045608d47a3913b075e465e3a787550fb21ee436d870300de000c0804077a32e12ec24591a480eb01d40008076a3570bf427d51a9846a05a28d3c28500620a6a8d2d19d09f9468e8cb84fca34316fc33f8602a32f167c7a442b59e7e0ad479e91971e32012c03a9195233f467c36e87db0e8a46848ce8ac6a33f1b743ed8745233e468617e919b1e69467e25d864723363cd42478501233b0624792519b850a00c48ccc29b07123b7a8cbcf3d0976049c0c08ef502d20124115823500ea3d1c36d83ad0fb21c0408080e91dbd46563348f48a327065413150e3a1c61d128c8c03122ad463e018829b22ae0e0c7a2848d0c85463625e817f0b5a13f28c5c123096a05528c4c4b121bd461e1438123096a055415c822b230b0e9c32051838eae45bc0a951818dca1ccc3ac90f0a2ff14247a14ad184862b4215acf39009a3cf403a86e50e661d6415a8ef4a2fb0a1c25883a905710ad614383ab056945a60e990c6a17f389c85f8f41018e45a40b6817300d63c9478c917d00be3ce425382871dea011400d801d1a123cf41d582b90eae1e143d284db0c8e19343278f471e8a3d242df84c7046a43ec0b2914b039e14528bec5770af2080c0e98f42a2d345a48bdc2f71e7945a67a0804522f6017c78c8ef509523b7c01680730dca1b8c39987850f4e)) (q (ReplayFast.packedGroup 6 0x193477a83ad05ee3c9409384c9094a41ec1158d071a1205a48c687970e0a3cd4399877b0fa21f3c1ec861d1e8a0e0c2dd8499044a182c3418f488e03071c05446fd824e08d426381648d873bd43618ede8dc710b419b4169824e05a40b3823121511b0e0018e271e7201e40b98f19024e05b479286c300b61b8c7a38235098e466c0b246e38006389c03c81731e32016c75f82e3050e44ec1d7875122da1f6c0648745217e3a32361ce2701d2000c79c82e3050e01e40b98f19024e05b4792844f1e8e44ec1d787550f721c0c080822b233205a2227c1271e7d01e6713800322f601e2226c7e10ed101e6713844d1e32012c76f8ef51e4a389c79e8ad10e9e113478c86fd000612a48d48f3522aa1b9439987a709c20e9c8af8f4106363a3409186e30f0a1c9c0a981c7089e1b6c3ec87010dba1f6c361802d01d2002c07f913300f2044475f805d01b2031237ec3a70006191c326864f1e8e3d147a48ef50dfa3b7a226c74f15a20e9c79e8f251c4e05f422646fd8b7e000c016915522ea03a436e86e504561f6c39990fb0e8a1bf43d38f430946452479a91a11e8211dc2bc84dea34312648d0867f0706443c10a80f4a2930a1423d91488e9f2b441d38e2700063ce414384a7009a0ae43a787d90db647128d6c11102392b4677a8ad11e3246bc7138f3d0092471400184a90dca1b8c39987850f4e1c9c270914308f23d1c8d68f4495a33cf47928003099605f45688f3906120eac56051af9e7a389c77a80030c9a3d1c3278f4523563c6402591c5235b000c8d58f1909521b9437187330f0a1d643939131045644a42628f39225b0a1c89651ab898e08d489451a9806244e478751a5885a04728d1c1230396054a8cfc38d05370a1414d519d824605528cdc1d3067546660b184c303a20cea8c1c123230a072c8c15195894e454a8b2c6950c75458e0648070a17f389c001916322ca42fa8bfc4932341451e25382b6889b000c17b812720f608ac2268ef50e661b943829146889b1f443d38003045608d47a384a50c9a11328bac04922aa01848c64ad18006049c83d82351e8e19341d68ad0a2ab00b403940bb8176009a896c3ab0571441e093823520f5421e0248ef49e7f131c8d447bd8dca441c26f47b7a20e1b923dac5730d3d1eae871807280073cfc8ca8002876b0ed48e9400380063cfc3d582cf23691eae8ce8f3e86630cc41fb474b881a0e7a004c00901511c963ed87aa8dd712141c685e48a9f02a4119c7d90dd5040e3e587b680c7154439487330f79018638187b90dc1000e79f8063008a018402f805d1e323bd47138ebf024608cc32386610cce3cf47a38f45045e12cc1d685bd0c3a1f343e887b90e661c94370870502ae04040818003014a01ba119c05d1d7e389c77a805f1e3212ec0228f3d1e4a06248de8f35225a0b141198f47045e0eb48d7828508ea073c76f4233850a062411985a31e8212048cd874b0e8a1f6c3c287210f6a1e6c2a742338312342468384fd08b6421c32080c7019208cc74681a50409450625d91aaa27f03a41c4803b01e91f3e1c583d880c33cfc03080628eaf108422446ff8b7e18ea030cf39227e3c6425a8e2700c2191c33086671e7a3d1c7a291cd075216f43ab87850f9e474430e4061a27e3c64022800d1dea01848ba80c71c4e3ce425a82871e7a0eac15c874f0fb21b6c8aa87550f721c0c3a887db0dfa048c6848edf005a03a4080822b045e3c947a384b90dfe09348cf8e8d042a16b42d180f507060e2c8a091131e8a06c43479080a2eb389c79c84b5050e3cf41d591a4a2ab05b48e25141891e12348aa8f34a27f011402d913e856b0ad48c2513f9dea389c79c913f0c8e19843338f3d1e8e3d141d591cd0e9e1f643ba83d907163b7a89fcebf1dea060425e8f391e7a467c1d5857722ea3c942cb85a31e863d0476f84ad230a14240748757227e1e140529140a2eb3bd47138f3d07563b7c8b6c02d22d701bc37287330eb2453a843c48f091a3cd48d18f4480c7018c71343a5824e41ea1d0c3a107ce0e923ddc6cb0bc91e5e074838902020f6438287330ef51d4e31583bc855f0a3415746ed856e0ad605486ed0ea508de25c84fc839f00ec1c480e9053604043a180778fb21c02031cf3f056a08dc25d806308ea01dc3338f4508fe12147a08f3505fa3c940c481ce80ef08dc03180771e8212048e38f34846f465411b87971e323ce40268f3d0f763d1c8be83a90eaa3b7c77a87b901d208bc38181008f773c940b6804d00c611d4227844b097246e427e8f4108fe3d142df8ef507560ae43ab87550f0a1ee43dd87031dea12e48d98edf0c7a03a41158100a0f3071c2a847979e7208dc792804d22d508de79c9175009a018c225917880c7465403141cf8b4613fa034c74507121f6c3bb83dc80c7031c11b816d00c601a40e78e8d019247647928ebf1e32048c3cb91bd1e6a3cf41429087045646647a384b320f2071c8b68156a0f30a1410185a31e820a6483c917ea333048c0b691b923363d043a587850f621c9c8bf81c703aa055c2578f42a2ff080c0fd85770b2e066c7a191778a1214823cbc1cf1d1a08dc8ec8f19024601a40318f39096a1bfe1438f3d1dbe3bd41d580e905721d443ed86c3010e002a0e7c23700d2018c0b680c7039e3c943cb86ff1e7a3c647a384b3237a3cd41428123210e) (ReplayFast.packedGroup 6 0x1b7424d907d233e40b2033c16d205239e46fa8df321523a9437380671eae1bbc811817305c63e047e392091fed1bbe0338f57092205b47e380e7a0360b3c73c82e105e63fdc80584bb237d019e73c806700d60b3c752816d1bea37cc0ba816f20463e047e38127097a3b7c76d8f1500f647ec7fb828f00be0e940b481670fc208ac12881c7074e02a437791250202039c85651fb9cf20b8480d46e79cf200ac0b68df51be648047fb91fb1db6011c064806f0dba1b6c3738233240e408c0b981751f023f1c7ab920980be13240b481438356088c0a152079cf2032403d8047240e3d5c0b78f811f8e017c38090c6a40f39e4015816d0922051c0cd808ea3f748148fd9022a05f19a4817520580ba05b473c81731f023f1c0e892038992059a900c16d1cf237d46f991f91db647ec811817302ea3e047e38f5700b607440b181670462115c8ffc149028e088c8fec1a304c547ee0b68e791bea37cc7e38edf1f0205bc7ab84910292051c0d581a30443088413151f9805603248f651f7895a013401580cf23eb47ac15b50a982da40a473c8df51be642a47ab817502de00bc8118f811f8e3b7c25e8edb23ea066c0d8816900be3fdc8e88f3d0ea241f485791ed018e033480585af040605848fb84fd049a11d410a8136a3ef4744333901b205a455c8e651d19cf20b7416b91d0a3db011c8f651f59cf242a47ab8fc702ea408c0b691f381be08148f8c5ad205d47be07085af040942a60b68e7921523e040b98fc7204606b48f050a982da37d46f98fc7036f06dc0d681470c1a115c22c822102d242a400b819904c547b679e91eba1b601ba0dbc223036d47a615b917121a1479e24d8148a3cb0f941dd51e384ca41528f0c491028d477e1ba9196a3b31d343678134a3a70e2414d41b7836e050a8e8d00b239b0c447f344e5896e13928e3d1b102ce05248238146a38b12740a451bf8b5e13fa8dcc49d028d46d61d5901aa36703a403d803300f30a1c03c8056801700ec14280e9001644fa8d7d0af02691c668418718a35300f423e84df0f4241f486847478e8e023a8d0c4a902e6054a8cdc04b02e645528ccc5390b6d462e18f916d87ca0cda896c1db09864272786c1db1e191e0e1bf85c501d9015e02b912c8c3b16f48ab861d0f061d220d4c1a90a2245b28c3c437230b1d8c3c451838afa3cb28c0c20f1e3145fe0ca8472a2f70fb419e516f87e20ce28b6c07f0331459683484daa2c312dc245858b09f9457e24584fca2bb0e241ec51598b2e1f7a8a5d07d229300ec1c48296a27b123425c865909f944ee2cd8202a26745f41d487550ef20f6a034c0690f0944be203839ca257449c79640f981f21b12112c2b70afa0892893c5bf0cae1d1288fd0cf1df10a568368294a22f102418e5115806e42f287cc485053543de79383ad1e6143c62168114a17f12e4330850089cb164c27d44e38972196437f444b89ca112c271509f892a0c8a849c42f022942366818d0507ed421e245858b09fd41ee23d84dea0a713041665031a2de3ce27a2cf451df13d261f683389e8f02a489781529e8b1d6439481529e87074c786c4c302cd3ac61f283388017420c00547eb89920b323f0c4bb05991f6e32b91a08fb301648c347d587fe3ac23e6c4c721f105a60be81688bc70bb42f147cb85c6445a14cc28505311f0e25691828f83049c84f47b98ce640c23cec28d22951e6e02c91808f330a1c89d471d82421c723cbc66d1e191e46355908c8f1f10343e04137824204da098c121026104d60908134852b0a1414a4297850a0a5a14ec2850539055e091815685730a1c15c41538246054a15dc28705751e1617587968e83195c8bf47118e821c4237cc7410df11d963c887648e671e443c746cd8e661b32372c7330dc91b263c286c88ebf1f0c3af472b8f861caa37ac7c30de91d763ea875c8e631f5439847638fc21d8a3bec7eb0ef91e0e3dc87cc861b1f2c18647678f961d9a373c7db0dcd1d863ec87608d7f1f6435f44558f3a11523c0c79b08a91dfe3cc845487c71e0c1f1477d8efa0f8a3b2c78107c51d8e3bf83e2861b1d8c18647618ec20c32364c7650619002e364800a8d8f1b1c00546bf8d7e002a366c6cd00153d0633f849322b13cfe23485429e7b014c8c24f3980b2462a79ac2e123993c9609291149e3319c487b4133890604ca77dc66f223d3be602c90f09deb041477d468f8cda1a3a076c10701d9172633885c8833304a40cc46978cde1a5a34dc66f0d351a76337869c82cf049c0b34165824e05920a5c125029505260928148828b04940a24147824a051a0b1c12702c5145633985148d1b19b4346468b8cda1a2a344c66d0d110b3614782cc842704ac109438185220e020a1c1250285045608281148d2319b434847b588561ed276fc05b22c13afe3378ef89d1b017c8494e278822414a159c4a7050e4574159470385d61c0a0e2c6bb0be61ae20aac4a902461b0c0aa41bf837e09440e24d098aca16da683c57909b52b4602a8123231a449c89547d185d645223d3c42506791e5e01d91488ed3129436191428e531ccc394474f8462098a14cc037053103f608882b7227a03f23a2c4bf22c91c16213869e8e0700ec787906922911b0e87084e0844b456c26f40798d8a1d42001ce27210e3b7c03c816d1c4e000c0b98f190d86017c2278f471e7a))) (q (q (ReplayFast.packedGroup 6 0x3f9c0178231227607f4063819b034a3a9403d87470a9d1ef603381d3098605b40b3800d02ca39e46fa8df302ea3d5c118814323fa07f20bfc06703a6130c0b68167001a059473c8df51be605fc81181751eae08c48ff417f82da019c0bcd02f0fbd039e03384c31db6039c811916902fe165c02f8ff71e2a1c040bc86db219e3fdc73c8edb008e46d48a747019cf20b3c16b903f09fd039e0338edb1cf2039c0bc82f505c6402c1948ff682f339e402380a91d4a05e47ab8225805e01ca0bcce7902f206b401f8147093a45147f340e79cf23b6c02380e6836f11a422c860881cf39e436d90cf00ce074c261817d02ce017c7fb82e3228d019e0338f14815300ac023916280cb019403a4067844a39e40db8ea50056019c024807301523d5c07390230dba41f40db8ea50e02402c88a8fe7008639e48148067044a01243de8479205a11d4113814903063f1a863c183044e0522380c7011f8d1c6602182ae8e031b6c11990cf0e7e02a47ab8e79009208940db8ea500ce40a48638edb1e7a01ec06481311fee3e0438c84c902f21c040b350c78db6433c112902901ce408c251832b056e3fda054ce79009208940db8ea52052039c81184a300ce11f43de900b01523fdc8a98067044a39e40db8ea5009200ac03947bd8056128c067857d0ddf1ef403840a99cf206dc75286ef01ce408c23e8e79009208940db8ea5005640a4251806700e21b7436d9137215e08cc3d2871d09be066c7e3857706563b6c03d80a9038e038c10042259cf2039c11290228e33039c81190291cf2017c02e8f8122063b6a377c0c90ddd06de07390231cf206dc112c2f7203503d607a8134836f39e40db80491e2906de0739023036e3d5c23e90c72052128c0338e7900e61b7436d9137215e1cfc3d2871d09be066c2bb857d1f8e402c07082250e323e02112c0e7204639e48d081c7040106de86380671cf2089476d804700e6089476d81b71f8d0896069803f044906de73c8047007e039c81190290db61cfc0db8f812207072c8d050c79cf242a60168ef08e3305f410241b79bea37cc0bc81b6844b444c0d68fc683ff128c11240e781ce3f1a0d5c48d0cc613ea098c4af005603240d540e7831204c47528e7901ce402c0ff901b05e60c84247902923ee3fdc25d91f109fd039e073901a82d30b5c15b40e79cf205a473c81311d4a00ac38c806701ce3f9c24790a9094212ec8bc8ff681cf39e40988ea500561c6403387ab01ce3d5c244813105323a920ffc0e71eae431c0ff900aa18f0b3c73c81311d4a00ac38c80672052033c03886dd20fa153c8a48fe68a9f122486841ff859e039c7ab81311d4a1c64814830105fe3f9c7fb8489095a440c3a1829881cf39e40988ea50056019c07381ff094212ec7fb871922f239e20ffc49103fe402c2d784ff03fe402c0738e7902623a94015871900ce40a417f8ff7095a45e20ffc1ff02620d0419041ff81ce07fc24881311d4a019c8148e790a9e42a480580cf218e452617e8ff70e4f12b439350c789fe07dc4d350a98b5e3aa618084fe8a9f1244021814901ce04c475280671cf2128425d8ff70e4e402c180854e8e4f00ac06790de8a9f16bc124850281cf124407341ff892239e40988ea50056051c00681ff1f02039c2a741ff8922051c0219029095e3f9c0988ea50e32019c39386db0e7e054c0e381cb1db60c842d780dd03fd1c9e73c802b00e601b417482d70192402c3778ff68e3339e402580471f023b7c76d41859cf205a607382ed207d04c67788169026216bc07082051e2a06b47ab819b1cf200b480d8067030a03a4333902d090e0e2c10b90cb01eb1c6407a41859cf2012409881690b5e019c8148ea90a063fdc16784ad00e6436c02b4169a05205fc7c084af1cf2012c0c28f57005e04c4033816902a6072c76d832b1fee47448c741699cf200bc393913700e6406c17691cc8263062480590a9205239e46fa8df323e606b40d88f57005e04c47c084bd1dbe05a476d8ff7019a47b2098ce79201642a48f981ad1eae00bc0cd80672052012c25780731cf2012c01786dd0db642bc39f90cb026246742438215045640b4333824ca15b12ec17e913482d3017c0b450a99cf20ba4073903f891e3f9a373c4af009603340d5c1cb00e203f6874815280cf40a473c8df51be605b4033800d005203f481186e703563a94020803f1fce3d5c778816f09123e047e384bd1dbe05a476d81b1008e47bc80580cd00de1b7483e91d320351b9e7e3903f0dce3f9a81fc16d091e039a373ce7905da406a0d5cfc701fa408c014800d1cf2153c7c0816f095e3d5c0218fe71de21b9c7fb81ab0a9e3e043738ff7095e39e402591f4835739e40b78f5700863f9c248804b005200440b68df51be6031c067900b0b5e40fc10281c7031a04fc0d582632152118c109822b22a2055a854c4fd0cce406c81691570e86433c02b8f148dcf39e437380cf0192402c377c32b1db51b9e73c804b00de1b7483e91492035153e73c8edf218e3b6c0e3804700f60324037854f0db503f6014800d001e05b473c8173094605d47c08fc71eae010c01f8fe71de23a9417786e71fee3c5473c804d01d247dc8fc900b1db6074406e8163018a08ac07e46e788f639e417781751eae3f1c0b98f8102da37d46f9920509923b6c0b48047019206ac111806f028a) (ReplayFast.packedGroup 6 0x3554640812519fa00d4093817f056a059c54c816d0e8e0b3c7548d51219a48846a68c4f009a2bc406786db00e13aa6167812519fa0c0417f8d491a9a1224578874321a11d1e092825304ba06ec236848b07d61d1c2d0854309f619a4333868c8e8f0494129825d037611b424583eb0e8e150c27d90cd055e17cc334868c95332a646274af1824e348c25a90cf00ae338a54ccc81024a33f401a81271a46094c12e81bb02fe0ad40b3816f0096214454c808d059e1fe403883670db6433486782fd1df2353215ac107021247720bfc167190205fc754816d056a2bc2587d1eb1e690ad66278d491aaa0bb415a47fb85da1b7436d907d219e464479a8d650cb235a215ac5a109160ad41a784fe856b097425b84bd0976358469181df1a9a012c58787fb193e01ec0e582b48bc712142f1514b809a0bb436e86db20fa433c8c8917d1aca16fc6b44ea982fe35246aa8c4f05da00a46408cc300ca452c36e4af1a19a05fe0b3804319fa313c661817f15e12c3e0848105018e03240628c9e95e3313c0148d5505462bc425e84bb0972348c6a68d69075237d2578c48b1ada167c33484fa9533122c27f87478b3e35b20bfc3f107ea05b40b78d23089e12f48d88d6919c608ac0248d5507760eb48c691250eaa3cd46a682fd0fc1059e12e825303821d1c6ae8c81244e3524627804319fa00a412e8d5515320b8417982f71a9a35446ac832b0976428464f8047019205fc0b6816f02ce348a54ccc4f198635540218cfd033a00a41f883f51d5205b40ba816f15323564691844f097a35a41dd8ce323620eb458780f3047a2bc2754cea902652a66627804319fa0fac1fa82a5073e2a640ba816f1ab2348c25e9134a44f0fac1498324a44b0bb46aa5223809201b238dc2cf00e905fe099817f0e353aa638d913700c9314e6298d9305e6365a629c2dd05c236ba437cc530086311a40ac04923191d1e91187468ff7042408287fa8e8f1d1c129825d0382041c1f58109020a35746408d6119fa06741918325051a009c09381df1a4621bc0e58c9f0ff70d54062474784a609740e0810707d604246ae8c81244633f40ce8323064a0a3401381271a463aa40b687470266353438984b500b21cfc0a98105102a0cb41aa8c9f014a1fea754c1271a46119c22f885102e235642ca8ea8a447041c1f5810921760c923a3c3eb0e8d488617e818a90df041c084886f10da009a3cbc40f04ce1e5a22cc4c900be116290fc2270289279e1e683cf13cd4876292853108e5486e148828f0771486624a84930735485e33983f6a42b17e41d05213853e0c72908c3750739064e0c981e0a41f0a3418e520d8a5e148c239520b8bde17f42395209882a105c5f4520788c6115c30452058a6a0c92900c3ff23d947fe1ff91ed20ea10da8fec3ff23da41d421c46f987be034437c8792a3f7139c1618302a3eb0dd48f9c42523e30af41dc51ef86a60cf28f6c08d021d474620b841914bd473617482e71ced471e7ef8e5705ea3f92874d0e9233946fe31284270d3546ee21283baa36b1a9c3128efaa33f18943da518f80ba0b328bcc535063945a635591678ac61a728b1c6071f9905962638164a2a30df4076514987ce0eea0b1c05b02c5451e1d2833aa07f40fc3f1421f825e087a896c497028d43e62319166a1c7170c1c050db892e051276fc5e11dbd42a61b08565016a0cf2830c5f50d1940fe3b583928a6702ac04145278a66149c239502f8bc219e204bc097205d40e60c681e9016a15cc0f0502f8122009a816c495055d3b7e76f8678a053130c0b2502386f203b27b4c16f1ed1406e388876c8faf1b643eb500b89aa162233bd0390ced3fde20285170cf53f9e1ba83b89f8f0b241de4f818a6e41fa7abc7e70e6610ca78ac3c907bd3c3685386089dbf418410e4edb8bb2410273cc491028937d602582e1096a01cc86d82b88cc7123c8dd4179891a198a073c24b09f5019e73c90a900ce039c1998ff71cf20cb480582dd1f8e3b6c0738edf1f0237d40bc80671cf20ccc8c78ff69beb019c0738df51cf13b6e07380671cf23b6c6fac04d1be93b6e07380671bea39e48548e7920460b8c25391531db53bc602d912c9db705e40398e789d4b1b6c39f8ea480cb01940394ea58952012c8d082752339198e25b85930cc613f26fac3331fed1eae3d591568fa300b48aa90e30fa11f3e32787ce9be70e3487c417981ce019c73c816d0f7a3e040b781791ead1ef602d8f0c82f305b40338e7902e6408c7e3849102f1072602381c88e8f0ca41914185805a0bb48e940e79de2061481180e71f023b6c73c804720360bdc8cd81c98db61cfc0e491a08e33127438c47018b2a44720c2c0e71f0239e43a38f5702de00b476d80470e0201cc7e3818903091c0638081891f8d1c067e38701030b061480d470180ce165c36d90cf0dba41f40738f810e023be47fb4701a03639e401687bd08ea123c38047bd80ce12dc3ef84ff0cce0bf481691571fcd1d1e0338491030e3f1c0bcc59702f11c068e98fe688b3127402191c682ff44dc03640e781ce3f1a0a1c02b21bd039e03384c31db639e46fa8df303a6039c0b6816702ca005c006817f0b2e408c0ba8f570462050c13181a30a2606620bfc06703a6130c0b6816700be3fdc0b28e791bea37cc0bf84590aea10ac34d87bd20461c04248848f1eae)) (q (ReplayFast.packedGroup 6 0x15f462d49a7934e016c6804c7f818e31fc61d805b1a6d31fe063816d18fe06d469d8c7498ff0284063923318a5315e006805f1a22315c91a8c39094e46cc61f40099a6636dc63f8009001a016c6e28c89018e03246888c8c991334cc6db8c7f1b82002402f8d9b07560b84686802f009245aa004c16d1a6636dc63f8d0d005e370402483f107ea113c6f283bb1912002436d806f059e0b843f58d9a80130eb4024816d219e08cc03b8f351b3637741d281c703a208ac6e28009020132266998db718fe031c69b8dc50192033464683151b6531fe0ba8d0b1a66337417b816d07e20fd465e800d0082113c7a18c7f0776322464c8d031bba1fac0e882fb067932668fb91f900063264680c0dd1a6d32f602481751a1634cc66e8cbd005a0a3417b8127020e0fc41f583f50212492c013908d00b6129c6e280570eb21b9403780c70192344463f4cdd82ea342c6998d01197a0bdc0ba816d07e20fac1fa878507121d0c3a490cf0ef2337468d844f0dfa017c02d81d3211a371479e8c8899bb0bdc32683d9075a337269dc5a7040934460848d109a2b34ec0b78d149a8b347c0b78d449a6734cc6cf8c628dd718dc11c46cb8d961baa6e2cca902ea32626dbcceb02ea3372699cdb71a6605bc6864db782e605d467c4d9f989605c46234d5d8b4612f49184d37821204140e880c49a2306d404f4147892e06e40a342378cc208da677c539013d32b60d7912c991f126c86340f5890e085c07a41c99aba07246db80e3216237da633c79521950ad60268743219e05a20e4cc672482367c1469243191e01046e2924b1a6e319c6778d5d056a32b402380cd248e344401780710dce07246f68dd90982165c0c48662a497041c084812700be009a6e2c2b507e20d0419c4d9f86820fac18e4cef82da0ad49238d1106820fc40b78d5d1a6e017c7a1833c8e2b122401e871521950ad61a083eb19de0ad418e4cefa486323c6ae80d5248e34441a0924b18ce016c69b816f1b3e319c9238d11005e33bc9168dc4a4970fc40848105018a075419b42b5a486323c020828d0682357406a9249248e34440838109020a01740628027056a07540e881eb03ce37b469b86631bb205c42be8860a4930fac084809f00820c72923d243191e0d049249247035a3572924c1831ab9491e01f83eb23720c724d3c1d100b63d0c4d3524582de01c2921c34107d60214191524185e637127a3c1cb095e3d1a91fc2cf00dd44c60b99130a47311dc0b984de934f0fc46ee83368b1f05c400140db934e04142c780db2471163e4d3858f00ca0174321523d880a19ea91bcd5905c635324d3c9a7020a48dc91cc35d023948de1b089a6a4070bbc17b8d789bbb017c9014c899a2a05d46ee4c5398a6322406480cb18b5322661c80cd1911314e61d8c79019e32924d3c58f24711646082811c8b1f269c2c8858d0b1e0fc41f581050892039408e49a78b2201e4032858b0b1e017402d8c4f24760c246299237134d48ee69181731ab148de2c7923700c948e61f8833ca46f02bc072523598ae0b7c62f523398ea42c608290b0a1bb130c86e5231891613fa917c625076d48b61d58df4a45700b463d407980ca320403c8c9f0192313a03cc04500ba016c6278d4d1a46338c0158123096a3554170808700f203a46615229851e0cda913c59f09f947ae2b281dea31b09740848105018a0ccc0ef515d816a0392885cd8319a637cc90f8dfaa1bb049c0c0848b04b20fd4287916108e6199c33085c88dd337cc8c88cca811f1ba404750bba1760b8416b8d78a17735c41768d968fdb00bc0158c7e8fb700542394741809a437479a46ed8dba01b2321c3f1066d014e02986ec82ff013415c41678a1e43aa044c28d051e0c1a032c06502fe35640b38d550c86442c67181070212313c661804901d20224013828d051e353418383ab124502266408c4f0056356412e8253024a047c09381bb19fa348c0c58171233621443f6808880cb32040bf8d5902ce3554321910b19c60974083825307e2042490d8027024a047c09381bb19fa348c01a817100aa313c0c58cc300ca21443f680e901131b7404486c48c8735540bf8d591902059c1f883f50e82348c3218d6919c60eec3ed82cf05be1fac6a647db875a19343ed8c4f15e2041c084817519fa42ec6a48cc3030a41b48ae47db95e24634754464395e200a42638c4f05ee190c6a487db19c51d063a08ce2a2170bac17887699a920c3c6a847418e820bdc6274741a21612a45788c8107d60fd43b48d69231a13843278d651ada1d048eec2ab0739463601487a5226e019462747698c9a1da2885c173189d190e227816d02f6019467e86dd20fa42bc8ab829b026a35941c182150926196c32147db80920bdc578802900260fc40218cfd198605d407491550dba44dc3e390af0f4a04d410b8d651d5235a432d85bf046a1f6c3ce863d0a1e1a72754c4a50c9a13823ccd1eb0f312bc623d847d1a92010c67e4a998092338a3a3c107021211bc885417f820e0fac084817f0e8e009c146831f19020424083817f0e8e009c1468d49006e0a3c6a6846f056a059c24585a11aaa0b4c54c8cfd091243443a1873f219e313c79a8d690cc213f40b681810fb2348a54cca99030e13f254ccd55051e35341468d4907e20fac1fa86670cc235941cd8d69076e0e1c1d489408e8f) (q (ReplayFast.packedGroup 6 0x348c0258123001204140a38079190201d4015807b02621b746b0832901ca0b2416089e51326201407c4147825a0a3c06b924b04ba01740ee801b1a46012c08984bb0392122c00483f102860c6c0398d490dba1b6c83e873f22ae08fc6b28d610a1e162c2ba8473058216fc0d5869a825b0a3c06b924b1a46012c00481c9020e0424032802702860c6c0928d4919fa489403986dd20fa153a06bc00d00ca01046a49225022607240a380d71a9a00340328029022600240e4812d1a4635443658d610dce1bec64f46cb89760034032825d0d960ccc0ee40d7801a01940e48113001201340a38d2301ae12dc36581c70c85035e69182b11ac2035c3e18c9e828f12f40c081468c8712d47a240d784ba077c0328109020a190c06b80c48df7034c8c646cb80260054245825307d6143c2c584730aea1bec04e8542825b12ec24585a105fe039c91841138392044c096831b0d9504b60968d588e3b049401f8026825b04b40898d51062a0722096c1130f7624ec096804100123524661871d193e011c3e88d548e3b00240e483331ac2128c2be907b0fda1e82096c93b0f760a3c08980090392492c38e812d10de041c08480450096009c0928cf8825b044c49d871d0f760a3c9258009025a062c4178071008e269a38ec1c90212031c04f871d20e21f3a4d3c9a700e120be41781c8934f041c08480450096009c64d80d30ff124ee089814303911eee08980090392353402687bb028621be038882f8dba1fb683e87cf862a0c6c6a890bd1a911c7600481c9033606e438e8cfc8f7701340e48143018e00240e481090f760c5404f831b1aa2066c0dc8d49217a33f43a686cf0e391eee0208d4915e2129c8f4414380620c6c6a4411380ca050c02d8d23022648dc6ac87bb095201e400490df1a991eee0158c808287044c0a18d4c8df706143668eac830b0fc412c83f50b9219fc34d414380ca011403c80091ab20b8c2538143094e0b8c0048c7922a60612374c47b21a11b3628786950b1a15d2365cd5905de352211fc4af02a6072c64f411380ca017402f8045001207240898329061e35846a48d23193e356464082ef0261061603880a92455044e032805d04ba017c0ee801b001207246918c9f1ab232046718d51095200ac17a86e70152358436e86db226e143c260907d0e7e1e9488a91431a9235a43ce8d6508f2137c2bb85750d2a35b206dd0970cf500260e4816d0012036c627923b030a0514032805f022506166ac817519f9044e62780db02da48dc6a68d59153205d42538cfd056e05143ac807919021b94015806e81ef0d3c19c40db81ee05b42458113028a036c11b40f781ee0fc425b869f030a044c0b6848b028a01940068149044e47846b6859f1c4e1ad20c2c6691ad9051e0708d6c828b00fc0a341138226013a070c48b01c1044e25e80f7891605b46b680e18cd2489a027cd2319fa05bc62740098392013c00440dd8cfe1ad2027c04f01c203746a280f707e2061425d81130a8a0cdc2d1866907e203dc08985450d3e05120c2c04f01c203742d1848b02da13f43348d4481bb03dc089854501c2168c0b6825d195a06bc01f800b040a07f40f280dd2199051622386ba8227168c245816d04a60fc41f581130a1e12dc8b092310cce19a434d868d0aea150c0ea834f036a0ce417e831e82270384027848b02da34546e48dff195a06bc0058cd3005205146c1921f042a0bb46fd910b0b7a192c36540e182da0fc44d38d5d0d9a03dc08980e081ef05b424585a3046d038607b816d0d9a368c6ae80e11b92269c1f583f107ea32c4167804f030a1fb411f46cd9e86007486e423f808e32446ff80c9161d061624585a3097a13f465681af001a051411f91b081ef0fc42a2816d1aba269c07b811385fe0cf207bc16d134e044a070c0f701c20c6c182411387e2151419f40f79a22010418a8304809f168c245816d01ee12f402784fc81ef168c2458c4318be312c0b683f104b20fd40828237077608e4638822f075a291c1388ba8809f19a463a400b808632b2004c1c902da00240968497195a06bc90f80290086051410a800b009e21bc6318c5f187e11ec17591d30e92420c89f8c42809f03dc0278ceb02e6337a07bcdc102e634ba027c04f199a37846be84850225013e0b99203197e34fc07b8d2680170724004849702da06bc0a28215243e32b402183a10052003401f812d07e20fd44d3844f0776013c0c2800b1952329c64b8cb51946480c07bc0f7232106166758ce5197633a467a8cf30c9a11ec0c283890b7a1eea35fc7c50bc9002e023800b1b8235e46458dcd240603248db86e88017002c1d68de51b16336423d8113830a03de842913e801704140058113105d002e07b8cd90016325207bc0470742041435f8ccd19ae331c63d9203094a19348c883870c3a0a1403d874d14de03dc36646bf801632346498c85240619348c885bd0d95002e02380c900f6002c6be8d8724061f3c755806e809f0fc41fa83bb005221bc62f8c3f1872310c61d8c71050a44fc1c480e900f6013c1d686fb12761afa004c16d07e234cc0048c4718c6048463f89a713e2315c7a180e30679315e699800918c6311c0908c7f13e205b44d3805f01c645ba4f8c16d1886269c61d804f18be315c0b68c5f18860fc41fa844f1e8631c41dd8c6b075a31d42d390b113e2) (ReplayFast.packedGroup 6 0x3db40b78f32a40738840b88e2ea3f3130c2ba51f788561a7434d856719f147a62b6920aa3c7166c19e45eb86f618842f58d609adb149c6b641e58ae607928f0cebf1a06197c35e51d9818607925ddcbbf0c262eea8e9c33307791f6620287d8a39f053c717467d8fd219f286fd0df1c9946ee3e090f09d07385474180cf1d8d032e70a8e0d019638fa8dcc4b90d3d03de15e80f6a36f0cdc6a291b3857a4682896d12d1c71468621283369c6b01ac71a519f8f7a424a8cdc4fd0fbe12e434c518d897218f2846c545211946261c083f68f7710ac31187bb0d3945fe3e0820904c53ede7dc8fb50af23eda8b5c2cf09c14596313893aa13707ac0c6909aa297109431b90e682c740a40b14e35a29638d28a9cf490771058e74681630675452e71882f11c6544b671681711ced44563538d1aa217103481d50eda1da1792881c42f00b543ce31b869ea1cf158434f509b8aca426a86fce9f01923b3a86ec359061543463509094a18f13d418450bd8a7206fa858c2bf0609427e0ca8514a12f0af419b508d8c1e1a7a842c5670a2941ee15e8304a0b708f482d46818d0241349055071a09a3ab282dcdd91a2941162ff8cbca05f1aec3e149a78406269a7bac709021d3d1e8de83209e8b10ac8f74f3d8a6a1a3a792c60f1a053aae40285391bff0d4c6cd4dfb85fa0cea6fbc2bd067537b621685651bd937ce1f383249bdb030c8f74de5825635726ecc0c71ae1371681b86f7080a201433d80850a2e478a6dbc3e50645368e21687c10679367e1a083368f8302fc3e04d9b810a430261fd1ef017e30fa672cce515e102ee06080ba9b2f041c10490449b2710146c5810c817b0ccc1968302816f02f405b4d8ba0b641026c3c72d0e19360e05090929afb0a7c9084d798386169c0dd4d7198860472276c4ed0b6d35b628a84729ad309bc6b2c27114511f0605c802680b71f0402d90929a6f095c128825d1a6d02de05b80269ac3082c2e4487f90fa21fc2394d5d8412009a6acc265208a415c10584728fa310143e88cbe99f318d467c4d558b8619026a6c0850dee20126a2c4c50c8134fe337869f07ee13142e183b30c8134ee1f59249064534de82b917f04c52926138826d1491349e01f91e09a4700fc8894d1584de3452384c7090501346e2b0842b0d3934561368b349a23082c1314d0d88b6115c3204cb5996a08a238bc7ad0e2d341e1319057032211ca2c7cf750b1e400a0ccc5c308e5020604081989a0710bc34f4d018ade11ca67cc62f08e533d6206921299e70ddc1cd4ceb869e0c82672c6270f69338e042880499bf0d3c75d4cdd869e0c8a66cc5690a29335e0c8851499a71cdc1404ccd86ca484a663c7e919871b641404cbf880a47b265ec29f074132ee824840520b647b265ac257038532c60df81c3031a080a656c5570aba11ca651c2bd0779327e2ac855f08e5279621089e482ff0b540bf46c385ee1b0a0dcc2db0371044e2438112993701447a340dd8b4e037264cc4a9247101a617580688c87128c321423788f208da0ffc48703fd05a60268168992f0df48dd4c95805a488a649c4112409324617b919a991b0b748fb4c8b8096440a01dc03b23a50c36144830c8d930a24364476185121d8262bc42118ad1fb621087ec8c4710ac31147fb88121fea366c4bf0d993226200902e8cc712ec3314c8585da4642640c03b1be5310e2168c4298ff0a3c9254c7b808646e23f5c05f0fd531e60218f2498e3439c83f4c6b88461a6a62bc3510679312e20487ce988f100c8f64c438186045261fc33707ee30ee26283b3059930e684f831e961f467c578c6bd21292a6620a83ff086d27c62b186a71d7d1fb620487ec93cb0d7419e49a78822389c2a0906f064606fc24c8043216e17fc0a4493b885e1a6a437c5f9073d20be2b08ebe900b101408746238ada188c34b47fb86a20c8a3f6c35108911f6608787d18e221fa433d47cf86ba11223e5c6ab08911da63b4833c8f87150434747bb8ace11ca3cdc35306451da687f805d066d1d062b186988e4f188c8e7471d862e0fda37dc49302cd05fe018847b094e01cc3e586dd0db641f4867829b078a05fa365c04b23411b0e23d91910c9e4592321c4771a0d153e01e848905350c5620691de847f041c084871c846f129432484e083ff085c09a41b980b207fa0afc4310d71054e14f830a828f1b0c0a94143831208da03cc079189d04c60988d971b260b946b84131826235e416c8d7482630b4c1688dae825b016432141139be6085c8ec40f9803a43ca06bc50f04a60fac0c286951d5901e60898009039203e46a6812d00f235440a1823f1ac2035c0328131028d035e0e4814301ae03e46a6812d00f20fc418d8d4902be034c19c415f80120724084809f033606e467e848902bd08fe0e4814300f2354406b80f91a9a04b40268009021212b439390df056e320406387510636027c83e8d490372153c67e41438056050c640415fa1a241c486541479ad2051c0668c9f00b6348c3cd8ce2828f46246b44131896e35b41f886cd01820ce203cc1c901f235340968113091600242d0830f1a920c546aa80311a9a01341f883f500ca01e403887410db61fec8a58d690e7e433c25c87d909fa348c0af83b90c8104b616b82dd0ed103e60e480f91aaa0bcc176876881f33554096805d193e0a3c06b924b19c6))))) (q (q (q (ReplayFast.packedGroup 6 0xfc061914b00b618b42629229022616dc90e81251ed2069e429826f10a9044e061842b0ac20cdc681803f0cde04146ae83f92296016c15e84c50d4e167c28091bd092212341908085222600a40898f7525f5044e97e8112807f158421583371a061314082805d24521a9c33782cd09da00fc132853920ae4c1496886411a22082c2df81a7045100fe2b0842b066e017468184c5059a13b4061810524521a9c337823d00b6118432084710b8616fc86a83f9007e167c38e84c500ba0c2c166403f859e16dc98284f7237a02148898029007e044c7ba92f7a5ee2f941e78bd482273d9c7dd8e411f163b84793816f022513b629884eca60b16dc19084f723794c0e166846307014c0610480ec9abb0ecc1984d4587fa19e2688c69f1a2235124f3d0571aba098a4f1c9e713d60f4c4f152ff84e209ec13b8b30a5fb3e9c72082e91f154bee97d8bdb079a2f3a97dc3d3079e2f1a8dbc359236d4be66618792a5ef0f241e08bdaa39f01ac8e752f58f82082481152f38e660f7a978c2090f814ba620a83b0a5b7026c1aa90c0a5970cf41fb83770ae13abe207842b1d5e1a2475b856d0d394a76207929ca59310ac75792c8951309cc1388a88a5934a9c34d460d98f6436c3068320a5070d5418f421981e60864940527b8dee40dc402923d010a4b22933c5df0439467e0ac80b503b9418e2459062a337126c3024b8f971e4b2c5ce4b8f8bb62e3a60fd2db250611ca0a5cc790296125c18e4a9f818e047454f816d24f6307c75f9267233e05b47b692051c9a466c0b98fc2a4cf307c54f8ebf127649ec8498661183e425419683330612499c5e5826f1695499e0359266a33712448cd527b953e05b460f80c724f6080a95bc01f003203120ccd04d03320fda946c34f063a0c841f581a4a50703e401180c4a4f749ec08e47db991e126c3ed45f18a7a17c4345468f820a19bc82b868e8b8b17141095233825e2ad2617c40f0735307e95b92e915ae48cc3e1905b173e2fc46178c3505023b7c39b873b183e1bdc81b872b250641042e58cbd181e135c0358176a467416c95b8b9f25d22b5c58b812f018e48cc102928ca56f031c08e8c4304e64ada977c1731ed94bb60b88e62971f17645c752eb9d0e3a2c10b8e9aa5d305b454f52e786f60fda972c62106f60eda933ce411c860b7c71e50d5898a43520f7c15903de499a971c26904c54b861968322a5074a0c82152df855a0c8296ec4990c11087610e9280a5b7008400d80c4a5b310ac96385670d3d4b5e30b83c50ca54b560428324a5a714ac29e8cf8a5a31a5466b8cf8a59f18948a652cd8c0a1d2a82fc57320bd4b2e2ef8c1ca593145c0df52c7885611cc67c856d0d3d4b1631b914ca587171c1be8212a50b40dc94252c187ca0cf282fc1e702b2417a95fcedf17ad4af61bf85c8a5770dfc07652b9869e054a817c269205d4ade13e8b40a56b0af418450b98822041421490b8a56719b4207837506620ee2958c6f725014abe0e28e268f8709a43e145d58baa470290fd21f0a414ab619690f0843b03cc10e413b827602740df52ab820a19b4216841107ee4134713854106f20e5c837809d23753766254919c953f376454f52a98a6a1a225e1c26d04e62f0a36bc6d705014a9e2ee8726a4ef0a3493b8c928bbb10442ee525f83a60cfc92f833ca54b16fc31e45dd8a7617c434445d18ba2177422a52a3897611ca950c4f702a54a7e20885350f35494e208853524a54a762f98688a5371a8c4174a9fa5362a7c5a082411a294a6e1378275156a09045d55299814243c294bc27d17e145963539164a4af021492b529583aa0802949c37906ee084a948c20d04c53c6624881488bd317a478c528f810a3aea946ce9f0c1a3cca945c51706414a26212914ca50f14e492a528586ea10348259040a507085c8205281880649fe079810c9b0702146c180d09dbf10140798edea4fb176c6c5527b9d7e075484951c58086471210cc70b0e62086293cc08506410876835821c8cfb0214202867d1009340601f91e698530a44146839a977730a45dd8bc29853340461986171851340630a861b184d15a62b48d00a4ef008c00a809ea4eb104466e82af20dd49ce13385ff081e1a42938c40d064949be2b291eea4db0b0c184526b8c1e328a934c2bd22a710948a952678186499a82dcdd920b5499e2b281e2a28f451c0f1446188d211843205265853e4262931c129024e077a0c9c0bb0325464e24b8542a0e319cc8c945718ad615c42394e8388c2150a0c9c1e3032605840134d118ce23442065c0cb1d0603240668e96a0b7416c11e8b4104ea2eaa347c4110d1e14a48384c3f9a0610bc3378c3ea4c30df41fb525f869e1faa92ec353067148c61a9833d0aae48c292dc4110a6a1a4292cc4110d21361e6c381a0a4af145c92ac3532181494e1919251863a493e0209112a49b1a8c79e524ba1fe00348895247881a0c72921c4d30b11490621691eea477131431e4d8b9b1632fa33ec7110cf948e613d827d151148de0408262a46b124c24685b2a467023458b523186a60cf42ae8473243a48ae24c831ca44f0f941ce522587e60fa41ce5223885e41328dcc4b72371480e0c681e7037947a62b391e89ed3480c7948f691c85480e901817302ea3c5a90fc7ad0f45484e216904ca0e319b449d8ebf085e12fc83852059c9a) (ReplayFast.packedGroup 6 0x395a98fd31f1fc60b44800531f85620b6499647b1a63e1ec2922c02f24894cc60d68c7a87b30eac1ec532f835a349a877c4b521dd4cb67ef82d31fdd4cae25686c0a653433c15d5327a12a080a09bc03d026d4c961e690009c4b0f0454c4e239c460b4c7125323883e3f9a990c3ed08914c7e859829c852b0a541ec531d881a0e6a98dc0e301be0c8298cd075086932d6203903a8273099409c8cb48fa71f4c33c53178bea379298ac53526293abe21781050cda3abc75f893b0a7614a42b68198a54f1a8494e893b0a524a9a964c6a125914c56356929ca62715b42158336a62314a428a530fa5f23c5295ec53b0bf61a42946c415079210da81fcc890bc240fa8add28d067544068ad82ef05c63e1a0bfc04d02fd037633280dc8be309a42f8509f8cae440266cc19519b107fe01c81fea053084495e456b8ad6427a752c25d00f2145c12981c09bf705cc752461d8c9618720e7c285039d035e23180d681b70ff406d4b3984f22cc248dcabd04fe280a2e1c27304de09b459c41139ca60b9c735408982260d8401f84311bf616342c9859b04921adc9398089261a0ccc18485c2811337ec2c68431049200fc35b92730aca091411e90290b36155c2ae859302260d8408b85c3041610440448c7b027e3da448d530d813603926fdc2491bf54c2e521827914bd4c268a589230782247a8a5c3c7079a25026fdc113007e10c435b8dfb0b4e104406f879a9bf710c401f86b70226452c1b08535041610443cd80990b6e123c0698dfb055d4c1e71f816f1ec946262479188a60b105c20c841515014bfe1f7833ca5fb10941dc4017802e003404f52f5899211ca978cb5707822d82968cbdd07822f9a946c7a705993dce0ba816f1ee5044e08990c8832f065c28a515b9f1a0b5c7ce41698c86456c0b44d6d88e606446b6522b9e963dd67298f751cd50b567218e3b05aa38f28a5d14b007e10c435b514b8a6a49ca6f2c2670d21044e08990f08b87099c2ab855d0822496c105922b0b860aba340d2f907bd0cd6092914a822710c408e8249020a37941328113066a155c2ae803f08621adc87e90570d02496a929cf690442356c62881731a4948a61f78336a3b70bbc7ec4113822600fc218922923b6092435b853724e548a62d2927304921ada8edc03f0862092492986b6a36f0ffc81951a58e3206b41904113849237941328113007e10c435b853706a6104492d820b064617f48c4c041055d45fe0df8085021d3d2e7a58fe105ae3fc28a5c12903793dde7a58e531eeb0b5472d4f4b85c60bbc7e94f47974a09e45e94de5849237927a2c719064138ce1be93009bcb10c401f86b71aab0d4c9294d07891e0aba502d1ff160d044e122811292bb25741e483cf14dd257653a83c114f9044e1ac81130862469419b492d925a0f241e7893c925b251c1e0895c8b87004c00a813f84ce482c34841138492170c2d685a7057e01741478359007e10c408e86b721fa041406180b904ce415c0fd813f0226279c6f28191241608a2089c26720ae0c2c13380410226070c0c8920a923721a413f88128b8709241ac803f08621adc2e185350b6d18067938f6702de39022e1c431007e1adc1ac859f237a082e208831c8413082412d820b231113b60928127031500fe122803e89cf15847a2405b97920f4c5f2403f8ac210ac02d8361007e0cf20a9c099004d00fe2b0805b06c210ac19b805b01b2016c069805b06c2158427385b7007e054c057866f085648a4055851700f2103418a831f06620b34155837923b5139e0a9856100b60d84215803f0d4e0cdc25d91bd0a0218041d041538ac2016c1b0842b066e016c1b0803f02a6016c2cf86a70b5a15841b080d31259016e218805b02390a96007800d0189016e1a9856108560cf42b0842b0d4e00fc02d83370ac202fc6818105081a281202dc05b007d02ce1328d0680b710ac2b092291a061a9c11e805b061646dc152847125e9016e35385610856139c19b82bd237a44a41d0403f848a00fc215856123de034c06c80af06c20cdc2e190a901661a9c496859f0ac210ac19b805b1aaa48a4276891b1c660b1c90e8f1b86f618b41dd4e33859a131434f44eda5fe3ed47b38fa71c820bd4276492d9e8e16da2e1c561007e0d84215833723de1a9c06c80d3260a167c2b08361085647bc06c833701a64c140578065047a1584215833723de19bc18583170b861a7a48dc92d07a60f3c48d492d925a0f344a34d5d84ee2eba6aac05b1d1934467f58ffb05c63982502c66f00b6170e19884c51aba3552276c173140900fe1a98561085647bc218803f0239088e67c869e8443088c11041a3882a10da01fc42b0ac200fc19b41418282068c0b881751c65068e71481731e3505067a58e6b02de3dda09fc10504ca415c0d1813f22fd044e1328041196900fe01f82450ac2340c26280c3020a169c21592290cde07ec13290570226050419087190386095c0c8879d04510506082826520ae027497881a482270414337826520ae158468185a7085648a435391b302260a8415192d10f8246dc68882090b7e068c1144113820a099482b8321251a0274978403f807e432202dc5610856452c16686350d3d00fe2b0842b066e1a9c68184c5007e0af402d91990a72044c1228500822709940a0848d037a095c114405b848a10ac2b083371a06)) (q (ReplayFast.packedGroup 6 0x32146b785190e86197c36085bd1ad505a666a84a702d237c415a8c6882d333541f983e90736114c1588307094e05a422a84e918dd11560e083e90cda0e1c60284550a3a323c5844455870e1b0c22a416999aa0fcc1f4839b08a60ac418381c10b3a05a46368c6f26b60e1c22ac455180105a61f983e90736129c0e08a9d02d237f254ec4a703821b0c1c385770af2300c3e28e030cbe2a722cec59d0f89131e338866f098e08d431e4d279afe333c6408743219e349c2638ef91a69349e338866f0c7618f41d3823521de34d266accd51aae16c46eb4cd59bae32be336866f088e1ae226ec64709b9323e0d683248f8b19cc33781d323f11ebe3d78c688f5b376c2d48d5a89d305cc6a044538f8a12442298c8f09d2305c1f983e907360fbc158860f076e352c6ab87ad1acd13a61f782b107e6183c1db8491030619cc338812509d211cc00a8f19242a352c6ab83a912820e246624c8f88a6323c3308d6a991f124422986730ce20fbc33781251ad612e431d921b08e50ad615a8c84982f19c433692250c052a760e08d851b9637bc70084811e6a1d4483e803b19a921be6c88dd72322381a3e2c45303061f1428186691add21ae5658ac50a922a723e2c5ab1add1ebe2d48c508f5b0e1c32583a9182d114e35f818307d216a499783248383114c16781c10e324d3235fc18307d20c7c0a2831c83831afc16781830f5a140c0e08d27035a1ebc18884531a9e1f1462e82d918c11f1616e82e11b611ebe35f8183059e1eb428181c1028a114c1f4831d0b564a8a0e0c18307d2070463d831f0b420c923d6c45303061eb48e2934c8f5b0fa41f9886e8383097c12a83e90a720c8c2d781c08d7f1afc2298c651b3a0b849a846bf88a61afc17193528d7f4d7462c45f9a1b231741718d948bcb168427f44cd899a17946cc82d11b61179617282d31b2913366b98d7705b235ea229c4cd08a513469b68d5a899f060c1f4800b26620c8a266c4cd26da4d5c6bf8183059e1c648e282271bc60fcc2e5874a899b4d5c16782f505ee133426884cf09ae05cc6bd828f030619cc13083ef07d204940218c7b093a47149a0871903364bd486a821509820e0c692935f1a8634f464791771a821ebc2de86be89a3191c6bd84d109bb19249b38dce89a30fbc147812507d219cc130849d21aa374a267c183024a35ec63d849d2682066c97a84a10982133c6e593410942060c268935526d2002c6e344d1830631ec0cd87a10f3e1c9439f8c8b09a214242bc852089a3060c2688db90016354a268c30f195d133e9af8d3d0a1215e490f9354899b4d5c6bd8183238a089c6dd4453a6ae4db4167818318ca315463d91c50e32114c268847708f213342678c6918de14e42fc8ad888a74db463293430f5a114c9ab8c552682130463683ef051e04941f4867304c2127486a8c7325ea31341678719070612840c191c5042a31ec9b68c6504be0954337830f06224dac0e087a90f5e1c949ad873f0f8a1e8426e84d90bca089c63744dd800e467426e861510d51eb6092935718aa127497a8c4d02464d042608c6d07de0a3c1f4867304c2435463984a1030631ec021936d18ca097c12a919518ba0c3c188936b038231a43d685090efe16f46478c6ea6d74d042608c6d030631ec0cd936d18ca097c12a830f06220704634935b22ed4d5e9b5935688ab16c463b4157824616f411784550e52055a9abd35726db04942489192a6af4d5c632536b85de0bac6304cb7865632da97ac6730ce20a3c97a53699abe0c3c6a9418382f6060a0c3c6710cde131c31d4183830634940c3818318a148ee338866f24754d9e338866d26cd4d0e62e919585e23182787c64f1e1d45569a0919522a936266c4864f1af5469e23d82ef234d466e6d386491b51465623c8d66a2ab354c17a934309bd061e0c3818322aa0bdc6ab4dbb88ee11e46f8830f1b7545560b68183030e45548a2c4a90096352c018847b232a359c8a284e10c9e355a8cac47b0ce219b4113849b0c16466c1c18647053641a499c5155830e060c0b686730ce209841f783e90cda0494146849d22aa324486a8d6b046e359c113919b0cca35ba648c04b1a9e46546628c911aad447e88f8d4ea2ab1e9489b804b22aa33129b3c2272335061e0c381831ab54d961228c78a6c7184c704534f888e36c2951d34f1b5940c681890eea32719cc338828f254516a62d49192a6c30a3c86a4c7d805600b463e51458f4a44dc8a24caf865632ba9afcd2d1a520c3c69c51938ce619b48c9534789824d049a3535d85be31829adc6730cda15dc2bc8c69232706bc8c95359865231b28a2c2ef22894d5e1768dc2a6ab11dc2bc84dca6a70bdc6cc53519b860b8c630534f9b220b5c63b534da69a31846cc82d71af54d369a68c5505c235ca9a6c2d305da31629a5cd5326930bc46ab5347865235da9a2cd630afa354a9a1c57d1a9e13046b153418ce619c4092828d093a11ca99fc4a7095234aa99ec47b08f23622261c4b70986062a99dc387090a179299cc4a909c14cde32c9110a66b15ec284819d0a414cce28e80daa65b00c4240829a9a03089c680531fa65a4ccc72f4e7fa03e39fc1708ff89fdf4c7c7f78ff305ba40027f7c2e105e63fba98fce711cd20b6472f4fd7a63e3fbc7eb82e51fe54cce7eb82ed1fe54cb69968e7105ae3f8a996c2d305c2) (ReplayFast.packedGroup 6 0x1f3604286bf0f5e16a41468fdf0cea0a3c190918b0b1a1af23d7c34f09b516a63d78447088616a23d7c28d1fbe35dc6ba86e88f33136c147828d0f321eb61ad83048f3319d422e846f051a2034381905b1dbe18141d089448c870d8c32146bf8d7e136a321c4090c851c0e406905b11851ba6220844520991b0e36187888d7f0d042cec28d051e0c1226ec9410792252a26dc28f0b3a249c35f880709b60d041a4892b0c8645b42b08565127209f444b44db8b3a249c202828f09ba0f7c21c84db0826105448f8fe712451afe2ce8927080a1afc26e84390832045c41444dd851a1e2481b90410b960e8448f8edb09ba24c235fc6bf06820a34361c6f7206e201491e808525151afe2ce8927051e0a443c486bf123e389497e89228d7f0d04274467d8ac20cda2cec28d0522102432184470b3a426448f459d8812190c2d485cf1baa375c2ce44dd9dbe092445b44db87060ff426d93090f12137421c4643851a483c18f85170c3b02143ec45cf870e0e246c945a9851a363c6c8859d887e4132274c28d052210341cd9247063e172c28b867c89bb104c90d44dba06e1bdc14690412086172c1c583a1123d1346147828d05e60b847e844cf8cce1812250c38d05390ebe7de83af1e091276167848b0972198427d406d819201b2038c047019a0bd4038449b82fa113a23dc47d09bd11661ba92271fcd1156024879885ab440416a43d98a3a0a661fe867a8383195c249867f2221060e0c18ad5185a135c605418383062b4c2698ac28307135426c8c0882ff00f414d415f898a1e7201bc043001631fc22c400b8016057c01b84cf1aa5057e0c18037238a089c0af4169875633da0afc037093a0fa41f9839f008642da033cd4f1ad60ea46ab400b80ce00dc0c1816902be05fc9b684d10016376a0bfc037030605fa0afc183006e05a4033815f02ff36840058d4e82bf0d0401b84cf024a00dc24e92f51a4a00dc9a08183238a0a64092849d25ea132c0af847b044e05a403383410942070402583d900e244dc3d2915482d30d0401b84cf05620d043398037051a19c424e816900ce00dc9a0818308aa05fc6af8d5b028a12dc6418c8d1ac505fe158834102fe319223dc0670306033c6af8145190511566288d250562070464843d9830600b463e814519a10a6622a8c5080cf145c1a0803726820f6422a84d100ce0c2414c44558682133c01b4067896e019a1ecc517068200dc9a084cb05320afc1844299806e060c1f483f30e320c8c680874a82bf097c130925280cf0d049144037806e0d0435f405783a24bfa01bc0670d7e00dc02b81c103060a646b98d9d050a1204248815f1992369c640874307b236b42d584538cd213f21ecc4a1096e12e425e8da51b5234ac28485bd02461b0214cc2990d7e4db40338deb056b16c46574299a6da356c033c05700ce0a646b993471b090a6603386bf05324d6402b8c588533019c35f80570532369401880571a9e1674695933f02e6015c0e0815f1b4e0ad46cc429980ce1afc0c1815f065237f414c8577195e380a14cc3d91a7a12a414c43d9874a08d470084a505331b0c6e540678d7e0a6425180370af214240e084550f421e7c83e873f0f660f640af845300ce31546378c811881114e0c190791bb9019e0af907d0382019c6458d291a8232046604067806e057c25185090382060c65b8067024605cc025919d0456114c83e84a30af214242e5847b2476197c437447b8b9611dc265847b0b7a470443288630b6219aa23dc32b1971114e83e803708ee0704323845326ce48ec6c68e05050a4cb42e791c087b3070462883d91a4a05cc8a24455806e11dc0e084db0c8e4d9c01b81c108a611543278dd3098e34c464c8c6088ab31bc7028c99098e3502229c64d09b90a6625180370af211dc02b81c11ae6316414c907d0f42326426d8d2b0c8e131c9b3919a853307040c18299190e34046d38c811991019e1958c9c806f015c01b8da10b52353a01bd36d0f5a0ca401b85a91b0237bc2518c690062019c6c081c11b8e0ad46f8845519a2191c38142b5a2ae41a478740678b52060c6348031038219cc338812502e634e426483a50fb608ac11a8cf11be2019c6e383ad0c3900de0c1825f006e0ad469281730f5d00de6a5803708f60a3c0e0867304c20fbc1f481251ac6357c251849709c243546b58ea909b900de0e081830f4241f46af8145190600dc37443d98306097c15ad0a11bb9015e02b86be82ff12dc9144169a1d648a202bc05702bf126c338866d02d1015e1ec84a702be33540e0933d02fe362402b84e082ff33541f983e907360f640af8453056207040c1817f056a0e1c63743d988a635fc0af8cd5056207040c19225199e0e2415ac307157d057e338866d056a13a4229815f1afe319466a81c11bc60e1c64287490ef20f6467644e988a6057c66a81c10c8e11546f1864b1a4e379a0afccd5056219c41f7866f07e6057c323864f0c9a11546378e0502e61f346a044558936305a0afc4a719aa07040af8c5502e634a46a5859d0b5236146c0864300af1e7c867805719cd057e338866d02be0ad624d8169844e4894305415f99aa129c0b485170b521ebc336866f1ace3314361857700d2057c6b7416999aa0fcc1f4839b08a60ac418384a7050e07040b48d671abe19b41c38c0312323014628847b0d86))) (q (q (ReplayFast.packedGroup 6 0x3fa23d7c3c109f119f61c685f5203d13e619f84f9003a3efc993828f051a21e2011c43f00450a4600289350522499219fc43f0d42008e488843f04da090c473401d80461a9c215801c804722d433e401da2ce0a3c00e8023067d19f621f83ff0cfa0a343ed87890dee043c04287af063e0c941b48539101e480444147af887e1ebc33e87db04da239c3c486f7081a253c940823d1195212601f8d1a8fb710fc1ff928d12ce109c424928d051a0a441ef83cf21321f6a45ac6a31a351d463a887c324ed19f645a86a3086220bc33e811c867f158419f867d105e03123f8c1050fe122d621f89808cfb0d8433e47af88561ebc444c00511e121fe0b88ed890930d0433e4839887e212233ec28f085619f2406c42b0aea0cea3f8c66f24451eb6147829110c9121613485370d150fe61348f8082170fe44818485021649dc3e186a304e625e23a8c36909b710443f843f9821600143a8892687274a0480d8392821725b426d846b08ca1174237828d120610fc4ba883912e21eb440682810e6e1bdc086810b07f2021404683250a8221fa3d6c9030502136c14687370e761bdc36a810d02160fe42018085128a0c9418f87ad0a2e0d049218926907320e44bc8273120520e6481843f12ea1a8454f880d022e09c441c487981c60c12437c56303c11c0e35d8a9e89b7001438184db12e91c0e42d894501e61c0a432c4290771218e1d0885b0c091c0e0028703124d216e14682910f9b103c1ce47538f1240dc64441a3800a068c147828d08720d0418241a392464c240d14459922211644a783cf13020f044b3828f0ea609b44734459851a116490a898088b30a3c14683c908b2259a274c01512060014274841112211d46147828d06de0c1200ac11b0ea21f341b58015051a008c204831d19de0c7a3f8c28d22f11d463a883570b391d463f8800508ca117427d87ed0d5e1d42403c40b08461a9422447f1851e0a343e6835706051f3600288f1000a04643ccc27110511d4621f8934875f0ebc7cd46e9883e0ee2361c28f05224bf235fcf9f1e46067474a45a9887e2442242c43f12e90e162058149883e1122002c149051a0a3c0028131090a0e12286d2f30fcd133693f88ce870b1174146828f000a04c423282cf070912162d5931e82633d2c17082f705da3f52002c149000a13342d5848502611336146828f263d12c621383f6890b0a3c14685a908870b4c16f8e54850717cc141414982921332098c28f051a3dd2002c2cf08ca0a3c14680050f9a3ddc3618e6a800b04c400283a70dd20b3c232845d051e0a347bb8e6b070b13ec334931e85070a341488c2e800b0a34147934d0f9a110c7368799100e2504002842b209a104421f8966800b1afc1c2813112b20fec4ad87f108ba1194167828d051e3ddc73584fb090a13341a08e5b050625ac20b86611d6a39bc3c3878d096216f43be86d5000a14342858580800b47043c087510d92001415d48078f9a0a341478f771cd6117423282cf09f60a3c1488425100d1ba63cc86e8900f19841db47cd88ba1194167828f0d7e0b4c1758e5d09f6092c27f46e9a29625641e189448d8706ac98f46bf851a38ec167845d08ca0a34729828f1c9e0b7c72a818909fd190e21586be8b53393c268c2eb1cb91336147828d099a394c72d82d11cc11336147828d09a20a3c1468fd905ae3faa221c28f051a42ec62f443f89b604e4098c5a9051e0a34221843f02620d04223880705a636aa221c5a9051e0a342668341088e1f341698dac887f0a3c14682910dd23f5c221843f07ed16a6147828d052216a41a08fd7088a1104266813107ed04e609c864309b605260a4828f051a1b0a404c22b0c79190e32184db10120b44174828f1cb52026321813909b60a3c7f582d71cc1190e14681391fb20a3c1468fd309b60b7432146c38d86393c16c8e508d870b941698e588c870a3472944d185d20b747e9414985da134209cc64302721b0c4a241398c860d04202828d06aa218c3c486f7206e2014820923d010a172c28b9271101232fc43c814910b604e443241498682190c43187890dee20140429037247a145c146927106aa202426d816d00d621bc4a5801509b61bdc81b904120861174147828d049222ec0a482171c4638a2437c16d09b60b3c232845d0c8e14041e984d91cd5219645d904f0496252a431c4db080a0f7c21c83d3078e104c20b86c31296250435f89548c870d5426d83531dbe04746218643111209bc45a46438cea0a3c14682490d7a4c7a26dc4db09d21b0c32189451dbe1c0e2e787028c87190c26d48079b5e111c6ea47cda69e375a3d6c28d081a0d9c18f46c3851a0a4484c46bf851e0a4491745cf851e0a343d644e98d861afc26d84050f9a0f7c21c85cf082610543ed834f09d11f6e1478291077225023e6c4db051a1e2437b9037100a48f4042851719d51ebe14783590cf91b0e26d834f0d851e662068c2889f30a3c14684f9060d1b0e3cc86bf0b52136c147828d05223f7c7e886c31fb20c0c32e8fdd0752448c4ac46c38d7e0a343cc84db080a1ebc36184388f5f0a3c14884130832105420b87af106648bc42747af851e0ce4061828f051a0c0c27c84f523863e223ccc6bf0b52101414687990f5e1f3440286f70e221e243f483df087248f420984150a2e491c3ed8edb243613723edd21b12c1) (ReplayFast.packedGroup 6 0x47e46af81db0df6125419c8ca11ace352c173803d02d231440b680711aae114436e405781f204dc02b93451ab504de07c813700af015c9144137a452002c67f81211ac6356c251847d026e049c33692f502d205b423d8c510f4242bc0be802f026a352c24c84951ace357c2db8509182224a42ea417d801646a467f416980be1fac1f783f3089e0eea02bc17d00ad04de09b817d00ae17e46da8c6505ba367202bc0571bb904de9a58d5a825b199430240f9800a00ec33986710cd203e409384bd0302131c239850301c244d423a848f0b2616b40058cff1ac6357c6a58d671ad6048401e8509050a12ac2de87812166128466240f9807619a4336866f025a04dc07c84bb0cd20fa40b491bd01c20c720b4c66902d103f607e924482d306240b6800b1aae34946a98cff1ac6314425782f3005e1b9c650805d0fc2002c67f802f00960fbc1f983bb051e08ac8748072825b00ec334866d0cde04b409bc5930d6904b601d83ef066e03e62d58cae807703e46d681371bd604b46eb8cdb001634840b48d9109120b4c01d8743219e31dc0058d2102de3cd46a38e090cc2131a0b4c00501f236b409b8deb025a05b424790bf1c12002c69086730ce20fbc1f98dd7076e0ea40b4892108e612f422c8d4682ff4ca4389412d825a05a607c8dad1bae0b8463b412d826e37ac07c8dad0cde073c1d3817f025a351c0c0818715964d8c563412d826e37ac0b4812c82ff198470483a91bad04b600281371bd604b470184b7039e0e9c07c8dad0016348433986710cda19bc42b8ac9159644d42398e0708ea123c6c8817f0e423ce4115861b0c8a3822096c1371bd603e46d6854504aa35bc12d812c84ab04dc0b48dea839f03e412a81ce84b7071c1f7866f10d616bc19b417f807a41f4857817f0bc204d20e7c1371bd62b040b4c1891add04de07c8dad0016348423e8dd705be04dc70483a90c9a0acc00581cf1a4104de0058d21039e03e46d68dd705be19bc09b84c71a8e096c31f822b02d240c212dc0f904ab0fbc1f983b8826f0b7c253800b1a4211f4323865b09c2381c3d090af03fe336a07cc00b1a4203e409b8deb039f05d463b413781f2336c0b681cf1c12002c690825507d219b412d83f3097644d47038229042e0a446c883a3071a2e5445c9193091637e46eb85bd090e192c99d8b930f9213ac3678b910a3a04da148c00519b6002c6908e07042e096c12a82290ce619c41f483f3091e11cc6eb839f071622e207ccdd7039e38241f7825b07e603e46c88cf707760eb43f58d47047208bc5da82ed18ed03e60e780f9099212ec7048deb1a8e33dc1d6822f15a2336a07cc1cf1c12002c69083ef07e603e46f5847d05223aa43cf873f19ee0eec8a187eb1a8d0a4607c8deb05ee31da07cc1cf0ce619c41f783f3091e03e41dd82cc839f19c433784c519ee0a446f58661098e0a3c31d8d47074e015421f81cf048246f20e7c22b1bae002c6908d910912073c66d445982de31da21fc2911bd619846eb84c518ee0bb41798d911b7e0d4c88e429198ee33dc6eb800b1a4200bc0ba804905ee01cc36d873f0522191c263923b1a8e08ac6ec42919bae33dc0058d21005e0bdc0ba804900e644dc3d2847d2672351c02f849b1add0a3e338866f23190a3622b863a8507158461f423f8cc2140a0a9c495063d024e002809302a5042e18d92dd0d21008e002849702cd0076002823f00c900561ad830a800b0a342748005002a042c147801d00460a0c41e82910f121e3437b86d510720ffc0878085087e1fdc2088325063e145c1a083670b12134c3cc443f802a042c002828307fe0a443c486f7021e021441c828d23da423c40b42918d86001414188330522005454c810a80470054085828f00460014141884285230054085828f00461b0c26e843f002a042c147802308ba216c22c428f89d209cc002884f050709c42744005800a10fc1488005020a19b42079212800b13a408b8119000a1eb4139810b07fe25ac4aa83c105060a3c3c486f709990a0e085828320ea2a62141c8110216043c90087af0c85001600281190216008c00e8ebf05061af2266c3ff04921332274c4e90b9e2222274c5a90cda005408e810509d2484a3edc3490d01190e321902f110d1ebe042828d003a324c321428f87fe0014147843707be104c6cf41e1831a07a40f04751881e1af2237d12d02de05d47bf445d88ba11bc146886289bb13741e783c112c11b461e491fe8cfb02d40f1459d833a3eaa0ebc1d70e9d1666368867a89b74c1c0014005800a005408544cd899a2552002c0050b3a136c2cc87508b3b001400e8643087e00142b2827d114d11ae06c80d300c911968e691c68273099c830400588d61194002859d027215d433e835b127209cc478467d802a35c209cc0150cfa16740028139065a0d6c3d74139827224d23d7d0f1023919f600a867d0506047233ec3550b39190e21f89888b3b001423584650cfa190c2ba87f109d2167413788968cfb00142ce882904e223c2321c28f085a030c19c44f9863e0c8419fc4110a850a0e20887f083474c64940402380460a0c1ff8643067e250447b841525f2068a19fc02305060ffc19f80050c860a3427c8923261210540d18fe30f121bdc940843b0cfa22da27cc023067e190c3d788fd09f21c241469281087622fc1c583890bea)) (q (ReplayFast.packedGroup 6 0x2022419c243023220cc422881d84da2072422c2711065210e20383752076196c1dd483d823209c442248398e6e13ae37b903709d520ce08c88210fda1aa413f8914905309b4137888a902f046442548118d66312a3e7c4210f9d203e13882731095202635987ce8fef0d8c22447a184ee23420aac427259d000623e933902aa1e8400091ae8fe31aec83f47d38cba13f23e4c08d10a11f1604688808f83148c34e83e520fe094428a47bb84b61a623d7c6330c891eb62b1869e8f4727d44fc8615139d1e662218e4e81ef109407b4757853e4242393c4010ec51bee35487ec832b065498846e786aa0c8a367c66d06291b2e24690808d8710542a5469786fa0eea0f0c6330c5a05f20ddc08d1b0e4802011c18d03c207a40ee9055004606ea322c4270d2d190e205861b86ae1d5a30cd037209619e22fcc5db0fa50e4e20180f3072517962b6856702f91756017816f0096319c8ce45cf953e202a2d7c85d10f604bc45e45a98bfe40ea2ccc70923d9061e25f907f0a1e061a2b8c62718d515a625b908680db143c260817c8057011c015806c8a970fec21b45278e0e1f74275c805247a13a604284e18a2e1fea26ec5bf0cae1902266c42b0ace0cf2263c48b0bc912ae33485ab0a05001600292a68447001411144a5800a3aba059c005016512860028d6c827f001409f449b800a279a24bc005259111ee00292ca88f300149694473800a4b1a22ec00525b1064e002819288ab00142b84451800a15a221fc00523d10fbe0029230874700146d1438d800a32b21a5c0050f750b9e00291ba856b00148fb40bb800a02ea159c0050f8102de00280b6852300146ac428f800a34da12dc00519f10956002872682cf00140b34237800a149a116c005193d035e00280d6844b001490641ff800a48720eac0052415025e0028096839f001487a41b9800a3ada0c3c0051d5905f60028472804f00140134169850e4caa0a6c03105ae1152033cdfb00cd051e01a819d011e04ca09bc1f103c503f61fe84170b3103e6200903e81bb0cac18e40578cae181c887839c807730545c68edf180d001e02b80f90076001c15a8d5a80e30134170913280cf012c9224057800e03e401d807101ba349462880fd00ce015c0ba8d6b07de0fcc6ab82f71d521e7c8678f351a9e0eec3f540fd8cbe131a06ec0670242015c005866f029a12a40b88c51031603f432386650cbe359c6b58d570b7a0bdc42c8acb09c21e843cf91c10e7e0374365854b1ac503f622390fc81bb0ca488f407180760ad4003406780160ad467f4057801619bc02b40078076002c3378137000e015e23e847701fa33fc06e8d12800f05a401d805701f2019c03881370372061c003804b0456002c0e7817d0f3e1e948679137028e089468e41478096002c337865f028e18fc1d390ef044a34120bec4a90cda19bc26f817d2671073e01d805701f2019c038813702d206e40c3822d000f08ac0dc800b0cda19bc67d8d2d1a7a3494090847d0afa073c251847b000e01343d087a31a561d9c0a38d4303aa47042848d390b4e1ae4218834a83ab19bc2de86110c3235043328c128373002c0b9817519f5061e0b4813700e200ec07c805700ce002c336866f030e345c69e847d0952012c0aa919d0c8e1cfc35a879f0aee11ea0c3c169026e01c401d800b0cda19bc25181d5009606e48ce81870e7e33fc0018d1d0f3e15f432f8c990d6a169c68941d5826e05a403880571a5a073c0248ce0839f002c67d802f094615f489c847a8373128c005866f0096467439f879f046e061c67f80031a3215f406e8c991a25061e251919d0e7e1e7c336866f08fa11ec0aa817d8aee191c35a4169826e01c401d80f900ae019c0058c5d189a31b4624857d08fa05c40dc8c5902d201546224169801631240b884a908f61e7c39f919d0456051c63991431889051e32f923a826f03e463280f90076015c0058d0f1a6a05bc038866d0cde051c35a824b026d051e07c8d5b1b6a00ec02b80671bbe002c6878d3502de01c401786e7195603641f485a7026e07d419183e924a104de3378aaf04e62b2a038c0f9026d019e0388d5b1aa64d240388d5b001633fc69281710ce2051c0b4817d1a9e061c81883a70e8a019a0c3c0711ab6051c0b486710cde08ac82c8d6b0c9a355a0bec00b19fe34940b884a90ce6097c338866f066613040ee8ca10aea01442bb847b1aae1e7c326873f1ad620248ce4169828e356c0058cff1a4a05c40c58ac6828f356c0058cff08fa34940b884a90c8e19942708d670f4242bc0ff8cc480e319b4337859b0d6a191c332865f00e2075412591c281fb002c23e84791a3101c61f78339001619cc33784c10aea071c09b80fd00e231cc6248c3d189a129423e805102e2051a038c16908fa00bc0ba817d0f3e01c439f86cb1a5905f699c84e1094a350a038c79f0f4a1cfc89b86cb00e232720b4c00b19f6346468e81730d96438411b40fd8016343c6da8d351bce32ac259805118ca05bc06680fc826f04dc6da8dc305e6319209bd34305ea0bdc6d8405781f200ec02b81370b361f1209bcd5b000a04dc338867321d611d40b487bd04823bc20b4cd531aae0fbc650817d02d20ce20bec2f1001633fc0b68c51005e01c489b87a508963aa432384c71ad504de002800b19fe354c338867321d60fbc33785770afe) (q (ReplayFast.packedGroup 6 0xbb43d54717890604cc38b9334812f06fc8e28320804706340ee81610cda09a40118097020e4a42011c2690cda063475290c30045249e21392c4924b18ac944459d8b3a3a5a141c1050505248e2068ccc8b53103c2d4444385c2110a267c48d099d21ce0fb887290a709a44294149880e0522490c4070c351f0635187c0923f162c831469788521a5a48cc4072111244620892bc9207123499b45718d5215c247ec52d19ad002e0058cfe91ef002c69048f1884a4aca0c9d26303250a0e1a9828289430e34250420984b20822474c1af2349239e0f6919e851f074492f42218016088212fc25f051d035e23880d691bb0a7c00a48d986aa0c548b78109020e0b2404980270556433246ac4270d3e06540f048d186aa1e9a467c42703c21a6a460c20f0b91229e212926e90fb47d4415485784d2215a439c09b2179023e33692e2806b00d404790ca88a7119c22f845290af14dc19a48538252049446048178026008404f81f510890e5e40b80c70cda0e5c134859120ad20d63328e268f8b20d413b88dc872f031c0098021013e0e5a3a2c127024a4812328c08920b50e5e063846708be049c0928411119e1d1494f8397063e0d3c621820110ad0e5e20888cf085a031c40b85910cda0fdc3a2845f0026194418790b7072e1a22328c4110e8a031c40b8591119e4a7c216866d07ee119c22f81270036009423881250ca21f1442983811d760b3419c86e3252a215e42b84ff1ed21f22429c46d08ce117c00991bf062a310c157857523651f1640b8a9f12f60d243e28ea08ca3205c3a2929f018e1644336845f0026191c4298315055e46cc32880f690a71044467842d018e205c2c8866d07ee4a7c3a284670036009423883811d760b3419c86e30ca34a543284745919e031c40b8591253e1d1447f8875120a0d244298915082e47f2429c875102e23fc06384110cda117c00988870d0a49d466e83151886023447688f904020f1c74c4745a53e21f445386a1018e119c22f8127025211c4095812504da09bc43986eb048208e410284fd0e8a3da40ef885290e7221443948a7902e4a7c35d8243114d21f640b887d018e4a7c4678591082219b422f801320ae1a14046927519ba0c54492895711a2031c40b8c430d4208044b783cb1d3123461398976919f205c85548cd86ea47c2328c127024a194490287c98f923a7a465c273115309bc45448178fda04643528817122a232613f8820902f1a9440b48c591a209d444748c18a82070a45fc663063d22f640c86b890ef21dc458463b8c7608e243bc8e710ed22b61e38a9890ef206446083ff0c16231414087370e7a40dc399928d10ee0dd422f8471259920f61e492f91531182e40c88bf10b2182c46088c9118a0ffc6a287e704e61ccc466928d04da22f437588ac8c1722fc40c860b119625ca305c85908be11c4305883d119e0ffc4a690510fce09cc136873312a2235494686eb1279233e07983cf1ddd22fe46788d9129a232494086f70f12389445f896291b32364473c24304da22b2471c62511bf3bd48e98d0291b33b7c121826d11a9233e40c89731182232e76f89429187021485148bf84e609b44c386eb11c522e620f914c907b25f44628edf128d207635491be903322e441e840504e2046440e82810e6e40dc40c867890c3218465d87f89177331c82448b98df6205a42ec08d10b922de1b98392902f09cc40b4819823208f440c481784e2205a453c27304da23a2445c4231115225e211916891171aac6254889a0e64a32058c26d04de2074058888a910f04144124871848221c4443881c9103119c2388fe711020ef2443c11710ae200412087ff84da1ffa375c12702561baa441c3cf0a951fce08d87ff04ee1fca40ec271103921ee1fe843690ef255c45e896307fa413a438c8571002045c41082410f4102c609381290161215e1258651848a19423ebc6530fae0a02415c0070629209633790568ca3090406388570ca2242443a88b111a2499c4798757023a23fc90083ff0dee1c443c487e904f2414448a890d085e424c959928d11f11d5e468811904ee2082328c2410ca209b446f4651824e0494120818b02da220c06380130042027c2658757074e194443988dd011a3a7c74c8e0d1d0e3a24223917505e63a5a328c2810e6e1ce437b86d3104a20ac1ba887110fa107c65a83bb0b96183c3284871824e04940468e0d1d163a447438e89005e08bc07480f50ca120ae22f8471024a182443b88b9011a4baa412d281188e21c23abc0c70026008404f846708e2190441282810eae1cdc39c86f70da620ac43d8c47127920ae30b82770caa0f144a181191055209643988d9011a3a6474e83ad1d111d5e09382810e721b4c3ab887b011a3a4474e822f1d111d5e30b82770ca219542e583cb0eae32f4492475782321d5c41248838482031c42b8883110b0a0439b86f72401220e439887105020ffc39e92670e6621dc13c928d110a21ec33783149103109c31e4879824e04a48f5486b8a3a0d0c06d483f919a177c4a84819907e176c40c48639d360674797485d824e04947488e0d02de3a2a42cc85912fa23242ef894c90b3216445c85d91189216e7978f6b02de3922058c0b103b921662ed85e1128d215e009801b0042027c032484f92de23042ed8972908b150413483349087107c42148098842) (ReplayFast.packedGroup 6 0x19b4063846d08ce06cc08d83f7085610b42ba81270482092c03a87c50db624b439f8f791dae405c645901c836703dc236846707e2094c19e868d0aea1a6c1209128834f02cc09c801b03da224c13788ec803702cc09c81ed01b2037c071800103ce11b4233845f0026006c1678007034e0abc206915b0dce15d42158339059a0c546de8c750d360bd424e8de8834f02cc09c81f301be038c0f3846d08be4c6c19f831e8343471c232900705de39a209cc053034e014c000909503662152000c0b301be04e420880b306aa014c0f386e7063e068442a81ed0001068605981a103da04e420886e706aa0c7c02981e700030364336868520ae0fc41fa81050cfe11b4233845f024e004c092916f067a15d436686a50d424504120839f07761f14157892d059e37046e68dd11a5e33a46858ccb042e19241178000834304e405981a100a6079c0fe80b503ca06ce13988688343026c429413980a602cc09c81e903e6069a09cc05303ce02cc09c81ed016a079445e88548273079c0fe81a1027224120d0c0b308be11b40f3854306aa037c0d0413990ea243428e8139247906863fd83230d7a1034123860a827304e443a826f10d904e622f846d03ce150c0fe81a10ff604e435e824704d506863f2872d010a068209cc0b306aa0fa41914053816603640b681e700a602cc1f581b303fa079409c811b0d7219b482b86870d0a1b9a0d9c0530166079c09c81290256023c0fa86b90d7a19bc82b8117036602cc96d814283eb046c059413982da049c09284531a65014e059813901be014a09cc16d03ce02cc233845f024e04941ad84ff0349014e05980d9024a049c0d2846703ce05b422f84fd09fe3aec09c805310a602cc0f4814308da119c216893b0aea0cf20a1c2430492182c0fa413988be049409381430349014e0b681e70166031c233845f024e04940d284fd09fe191c16784590cea11bc09c8f1f0cc2199c7af8f5d0b1e16f425985e301be03640fe8f371d1e3b040e3866300f6014c79d413988de116423381e702da117c0928127034a13f420881390cea191c27f80b302de19843338f851f06163c2de85e301b23dbc07b86630b5e0ea47b8446f88b2119c0f3816d08be049409381a509fa104409c80b309fe0d6c71686611d02163c06f80d9063e03dc33185af0752397a22cc0b308be079c0b68467024a049c0d284ff08da150c06c80df06b64c6c66e86631d61079e0f383eb81be02ca0f3c45908de0fac0598361024e04940f381a50dce165c960445981660d841f584588b1f049c0928f791e9e05bc738446f816607e40f881a688b3166c96085a701be1b9a1f5c0d901650a46709819d1cf5079e09381250b4e168c0d2c46f225a3c7c0b98f54816702cc0d281e70aca0fac48a829111910fae0f380b3034a15944078291824e04a48ec41e7834a02cc44b811d01860796093812903c906960d28c430165069686481a4836310c46b841a5816635c41f581a50fe620cc35a41a581661fcc236846708be049c092866f0d5206c40f384fd1032241442a81a51a660a420d2c7f31032243440080b303ce215448484d5088e117c09384710256049430288771dbe176c4798de10b1e06941a38ebb11d90fae3f985cf016606c40f3845907d616440928d1f08da119c22f847105222064419860510ee243448485db1eb90fae05981e70fe60faa2c8c5cf036202cc0f385cf08ce117c093812508de20cc27e44598fe6049c47b8d4708b20fae40c885483631fcc40c8875120a200465d890c816702cc46580b30b622452059c0b302321fcc0d880b3103207d63d088208167164408e888704ca02cc10181b10fe6119c23881890496478435e909312760ccc196864111020c247f7860b11d906c60598241040502ce328866f0b2207d4233845f08e204ac1f58105016606c488a824c836316440d8865107d607d442a8127024a1bac47c811911fe090c41789090b5a0f240a043eb8b2207d40d88855111e2004328846d08ce117c2388125183e208405283eb023a1084355869d1d82165c43f43eb824e3b0c355811c836319442c887f3103204744438265036606c41f546518ca222a448a4651919616c613e888e87d7495430543e987d20fac82b45918b221fcc100847108be11b42338c1f0026008408e809f103220844008875111e02940468e850d5609f448a45918b2216c43f9890c8b63164440080130042027c0fd820110ea362c3e8851724aa23cc12585d9121116462d88591040220bc46545b18fe62064137889c8b2310c40098021013e16c42c8880a8b631fcc10085a70b6219422c8c8170fe608042d385b10b221a9c46546518b224954328860a8b231644400832307d2415c328826a902f08043f986b70d2600fc8d6881704d6221a40bc47108be11b42338c1f0402139c42547ff86924cca3fec3fd1eae32223f9c7ff025204ac3f985911ae2023c10047f38ffa0e5c08c82410fe51ffe3fe8817253d1ff63ff83971002004c01089390ffa027c94f47fd872e07ac13787fc92730e5c3fc866d08ce117c0938125040a13f41348d3320ad1ffe1cb8801072e090c3ff413d827a480a0adc15b0182078a49ac20d22a103d607480f48e0312dc380493186ee32ca2fcc3fd0bf124ae246848b0d111f2e21184070a0213f41b587ca9253089c8f347ab8062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7419e844922da13148c744a589321a22239ccc720a110061ab84a508020464423880708e62132276c119108d11e623c831c899f177c1c944a5894a11ce1398472894b129420484650802046442644a5892e11cc2008119094321044168cc71db5127641c8280892f33d428b861d1d7502f615e92fd2342454c1bd837d0b2602f409482a701e911ee15e886488f319fc1d04473880211c608c882288030d5c200827f04e2201c48b445f853e33d401a853b19e601b2000c1e90001107608d88028803117c22e827108e6100448b8423083a10243fb441d8802245c22284470d52242c1e28edb11f61f9c3878805010a30e423c847123651006200828b051210743be87070fba410c1c5904088e723d423d8921122e11cc20d88fb06ea11e223dc41d08e511e61ab88fb23661a54891447186f608ca237c6370779117e22e846f08be09c447d82bd050e3fcc48586a904fe245a237c45f04e211bc238847385160a24202877d0a4d11c6209841d06ae248447d891706ea0af48918695066d11be23388f488db0af47f94467850a0a2c2ec840121ae3b6a232c4230d52112222fc4650836119c22f83ee88cf106c14582870ee209dc1d8860f0486234c13d888d0f6a09cc475446588360a2c144846512fe09dc470846707c61c444028085047a0d8c75d88c725022522233c40512fd119613b846504e2234a232c41b05160a2422f845d0eca1f9c8278271047a22ca22fc40508bb09c4487445988523f9a22ac42b21cd114e0a38222816f02dc08a4451a0b627da21fc4bb06750fbe144828b0ec50fae1a890e4873710342f9839b248e0ddc1f4c529004d0e8e27a90dc872f01743f0438d971e2e6c60d85e118610d2e02c82d322fa45c42a7433f862a0aba19ac5a120b90b9e2108351066d0ad61a491fc8567085c876813485230f9c19140238972197427d40018002008a12dc001119d095600088d4848f000446c423780021eea036c00100d908ce00085e483c300040f041878002061a049c0010125057e000815e800b000400242238002088a116c00109490896000919283ff0004250413f800204fa0ccc001033107d6000849683cf000423d41e580024d820eac00108f106e600084728367000422e41a780024aaa0bec00108a9051e00084508287000421f413980020fba095c001074504a6000838c824f00041a5412580020b9a08fc001056902ee00080ba81eb000415940b7800202da059c00104b502c600082548153000411b40a7800208b2037c0010449019e00081fe809f00040ea404780021e7201ac0010371009e000817c80430004013401389ea0aba000c04f024a00040948467006a05b402380a701c240d4009802100de027c2298067015202c4405929f103102c61cb881920b502a60098021013e00d4000887510ba2002037c04f0236000411e8067016223fa033c04f008e00d40b680a70112114a027c04708be11c4037812d009e00d40008127024a2434053866900ce216a053c0350002049c0928f6880df011c01a816d0002049c092806f08a63da2037c001024a00d402780471162215c43a812f1dba049c78b86ad02da24241cb87ef08ce117c08f84711ed2388407085930a02012c0168f2b1e5a0b3c0378509095e1b942e880a71e5d013e023803502da049409380011ed2114c02786b11031013e02382810e6e1bdc233845f006a049409380011ed205b433480e1009e11c4054812d0d6e216c412884f04d60ffc8bf40a9808e04940938001006a05b47b484530cd2093435180a910b602cc139883f130502ce233812708e204ac207839f06ea18ea054c047006a05b4092812700023da4229846708be19a428080e108e2029e491860880eb10449544047806a00043a24035800211c409280350272011c1228075099e3f347738f331e163efc01cc38b007203d203ac0350496011c09c800110e2119c22f8127024a0e5c42b84fb059e3b9c7998f6d1e163efc726803900aa48b405391411f49011e000803510e202a4134807501661af443c8241008d04e601a800109d902ce125803481530004092803510e20cd403a81270496062c2cf88450d7901d6000803510e2211403a40a7800200d4438819b024a393479987151f2d01d601a881904821d5a033c9090bb622c2023c829118900d601a8117008d014e01f882e808f2154023886700020494029927b19a5014e3fc803500a621a44438855008e206442f88670002004c0108851013e09ac430803f0f91014e1398854808f00d41cb81170ff100d6409827110a90096133860880370fc434e4001816611b422f81e701c6037c09c81f309f2006c059813903da036406f80e30002014c0f380c708be004c09281e5004a0c8c2068411055e03dc17e80471c5a384c70b8e7b052201ec2418034808f049405980c701c6037c06c8075024e011c7618ec100ce3b62023c127024a011c0538e931d1e3a9c751802f090612a42bf86ee814f011c22f847100f602a436d86df04661d9c053834d0222050c122860310b224b480f40759d42000c769900d00f6051a012c0b3027207cc22f846d03ce150c18b80e301b207b400d80df0002014c0d3866d03ca031c093802508e203dc75d82fd070201d40d98e391c26385c1fb807b065e326c73e41e588da119c406833880eb009423880f70702) (ReplayFast.packedGroup 6 0x105447d929b120e117447785b1057a23d43fb88b304ce10441a787c524b20fdc98985670a760dec01342858b961f941ff828b050a11ec21b8789089a0e3c27682890036172c3f283ff05160a1423d84370f1211341c787870ede0a1c47a85fb0bda08cc68185b10c1e4ba447d447b8512006c3f2841508f623ec94d890708ba23bc2d888f50fee22cc0a187c48b630a2433790b9003511ee23d84ed803613b4621826f113113b62e5801b051217ec2f682331a06183c3eb447b8fca172c1ff828505160e3c661876c8513006c2d88289122d10761ba847a8513310c20e40058b62001448b8289083b09bc45542899886006a0aac7e507fe1072002c01b11c600143f2824302aa183c276826d11ea0a2447d44ed8fca235c14488da88031a843e14289878210020aac243000a006c3f283ff05160a2449d8d030d42055427691870efa1b3438387870fba41043ea826d11ad13b63f2841511f615cc3284155921e15cc13788a4800b055400d800509da243a250c26d11c90016002801a82ab055400d87e50942105433388fa89431f941ff828b05121df438387870fba201421c867b010a0d04401446d8666424a21dc3a1072332cc15580d386f2049200dc01b0fca0ffc145828901a620c420a846d0efa1cd2069c01b10460a0400d87e50e6e16c4426842701a619bc1c887c90e890e4600d87e50dee10ec06985b1109a0a1c3128391108e1a743508773105a191431182bd01e60e2c2b3881b009e3fe21c8c01b0fca1bdc21d903701a641041c592851059034e00d88230b6221343f283ff072220c4069884708da1cdc39e86f7206e1ccc087867b07be021428b8341064643041f384a10c4a46d4891883b0686209a236c01b0502208a1c8c7e507fe105420e40d38b62006c426866f084e1f2400d88230fca1a0400d85b1109a11b435088410d4620ec22e8827105a0e4440d82670fca0d041a487f5057a1f1407b841126261d742b3814301a630e43e0802688db006c41185b1109a3ae4136881e88bb1f94142828709a60d0c30582f887df0a1c23643e38d2a1f120c3c34f092d006e3f283ff0c761f9420c83ff05160a240c3801b07c61d941f787110fce1e2482087d504e223d200dc01b08b9096e15e835b20f60c249728337091e08ca0c3c27100360a2414587e507fe10643b287e7030e172c820890e830f0e84144828b0fca0ffc20c87650fce006c0c38517247a0a7c3a5893306ea0f1c4b241878fca0ffc20c828905160f8c388810f010a0fbc3c484390682430200dc7e507fe18ec377871506ea103c30e875b084e202c90c825b0d1a17b400d818700da0eda12dc42704a6485c12d480b884e0dd4207866d18e11d6e38a840f0dde1f942d8880b130a0f4c3ad480b90261c5230ec2710b62187448586ef0e2a1f941e9880b11de1bbc38a84271199202e20785b10eb735f449b47158fca0ffc31d82710fca16c448b81f50eb51bbe407880b0fca1bbc0fa85b10e2a1f92405c7e508320ffc145828910160214087877d0e0d202e409880b0fca203c4af83c7125e10641ff828b051246143f283ff1019204e2d8869d04e2245a34ec5f3081e1a8494e83a1073e12541f6869b0d3a143c058480f8fca0ffc31d480b901609c447d480d88720d0475d480b8fca0ffc1e4863a9007145c86045b1900609cc2d8480384e6310c13e88908e17103c01a868887231f9494080f30e161dac1c8480186aa0cf23fcc66d020a17741a9929f082214d41fb831d06f60df4020812902551fde14584ce8fe70cac84947c186f6358200dc66f00360fda2aac5550f811fbe337846a8f7314ac3dc47e587621f94621889f04de24023f2c3b1120209c441b47c9881a168a3e2c2bd069e46823ddc6bd153d1a1e21586868f430d9c75d479d869e33d21d1c29f07451dce41683cd104d1dc6213837d07711d7634a81868e8b1d14416475b92160f3c47a475785924bf23a2c3cf10811c564b483c112a51bbe377895f079e24fa377c3c907822522375c2bf00cd1b3647d83c111e90c0e9728303054204a21c8c28505160fec1c846c3862a0d4c33880071246019c14f91fa8d4f156c3d746878d361a7c2b086bc8b9f173c418866784de310c44d465184de226a31dc28b051210648c3461d8d42245a305c3df0eba1e2a2f1c0b5048d173e20c828905160ff43b1878910f513e61fe8889209d106e20d8cb289db09bc62188a488e3172c713441d85160a248c3441b86f203d2200c28b050e4ba483b86c2876313b423884ed0b9e245c20e88fb080223bc1d883cb0c150ec6276811b1006107447d841b0b9e245c211840111de0a2c14384f9120e0d1c2f183b10c1e1ed44488c6b014a1a7c2238ed106663faa2f1c4ed080223bc2e78917083a13e448383470ee61d7c2f1860b8df6242a2f2c6a52129178e142828709a60be220ec4ed0b9e245c44589070812107420088ef083e0a1414385e311ea0d444038465121e242c27584d307a21d6c17c45e38cde168a20ec4ed0b9e245c20088ef1116241c1a3841c8b9f13b408c85b184fe208a293d1b909f513b63f6827109da1a9408c852689db09c424e84ec8b5f18d48c745a3a3be0dd408481070b2e0b247f34597a3ba00822c8c5ff1c4d11ae18a8247015e11aa2c7c5b90bce029a2a7c0412079149e139884c89f31aac21185611df6)) (q (ReplayFast.packedGroup 6 0x1e0619b8c390465020e041809500411cd681b87348eb71d6c4e186788eff0d6484b4773968a0f3c59e4771848a080c7df476f8eda2e145fc85e117b51db688c8b870bb22df23b2c27304f227323aec3e723c91d6e4e38c8913d51d0613f89e08e6b26544ce8edb133d1bee4ca83cf1339081e10382388de309f44d946778a7e14b4013408381060082314c2eb200d1876139861584fa2ce2198c0f506fa0cc497e460b858e18a41de45c986f60eea041c1cf010513a61bd85c8890b294c1e78a5a81f30f8407c43f9890a0fe432d9148817b0d6405e44e181661d021b1c363053e0c12250c4e909420294270828b08cd17d615f931289d3128427480a5051612822c1c0190599138608c84a1823a12842708be11bda1d6a09cd0a70271138608e84e104e6138425080a51bda4a6c30544e18942029414484110a6a22d490484e115fa47f48ff8341068a0c745e4858309ea0a8435686890b66179c09444e1916a2fa40ff84e08b072f9497b83d3053e2f22250c4a117c209bc6b88b5a81a710ac082866d08f632cc04e80d2894312842c1861517c5160e25082890692160c30e827304e2310c540458389420294144920907fe47f421c8afd0f1209a437b87c30a82389c35d8eb30bea2f549408b7e894335c414484a106922f8c1378b5c894312842c18289023a09bc5728653a53246da2c1c4a105120294333842b0cda041423d80852126028406886f10dee0ffc08744a1851202942508afd2402160c37b81050f1210440fa83df17ca4bdc1e9822d07222f241a784788943160c14480a5094210bc082866d08f6021404e90930142106c97b86f8894310bc250463b84661da22f8c53d0a56009a2e7c5cb02863c9432945838be22cfa21ec39722d902960528be7087a310c1388a7e887b02945f3826f16c1045622d8f3e814b0454052843d09d2046423344e997d20464270c27f14a910f6144861f093a225c5f18be519762bf4204866f0ae61ed41a882e718ae017426282cd0c762f5476d8edf0fce2dfc3878d97100a02ec39a808505464332052c115014a10f4445861c814b029430e843d822a2cfc13d811914a9029608a80a50232199a052c1150df62f942028be3022a0a240528b7f1dbe41442ed8bd50fce18ec3878bc9100a0d1c269808509c219da052c115167e0a2408c8a55014a2f8c5f284eb0f7e0914559820309aa10f41a38bc90c762f5476d87e70e1e201404280cf0ff6428c28b85830a8a0b9c8a08e42887b13ac3df843d09d2402a08ac11d188604542e7875b84de2d6a08ac5cf022a0474139826f04da2d8c599884922ca1d7208ac11d0b9e04543ad826f0ebb2c942398b5e8b8708f42e1475b84de189e136823d1665045612485cf0c3a0a241fe842f04de09b45ae8b2516660d2476f8627169e0454681840d0142151421e8585010a145c97043918cde10bc1c847358cde1ed421590e307ed173e6b885ce8bf30d4c67190c08b9f2cfc2e785f184f629522e7cb3f0b9e0a242f8873515fa2f845f283531b161f442ec851717aa17e467a920917920d148fe47358a7217e413e8be88bf30d4c5f084e70ac2212434380bf0dc62dfc26282cd1dbe33d45ea45f1a22a17e22e7c28917c22f8c1fe85cf069217e452a87350d7a24ec75f85450b0a145c2f88745881a12fc082842f0cde159c0cc82a9255a0c722f8cbe517aa4bdc2f8473597c6173c52a85f90e2a0a2459f8be10692092c55982431752440c0a78f65069e473c5e447158496080a377c2331a0516c62d88a808aa3154408186ee8e0f0a8418e446784e609c4540415788ce0aba002c00502ad174600285d08d8f001436346ef800a1dfa366c0050f011b1600291c08d83001436046a1800a1b12333c27104de289a328c4d30ca919163fd902d214518963fd8625214518ee1b18496887b10f44024625854a40b2311d17b06f202ea30fc6a921291876137827316c518561398c2a8c1709bc5b145f997d209f459f45f18a1a3b6a2e7c27b167d16c653e8615148d049e21581268a6f1bdc08784ed810a11ea250c6a10be2049a23dc4111c4e15041fb85c11be60c8c1cc8499216e119e0088380824f1a6c30f812688bb4abc3e143ef9db641cc44141ff8a6e10b433681051c4e104494f83530416429c24c8399013a04a40ff82af057e1b8a144c289132e310c4db826f13ad0ec635287c285171a943f6428984e2275a0aac6a307f1006e155831e800b006c87882890fca055400283c911f6006c06186508513006c144866f020a0c543f28155000a0f3c00d828907a6247415e8771024a0a8c143c34f20f50a16082831482ab0554002c0051216006c621826f1145055614480050fca0ec414286870c1e0a1c4878155109217e445941558fca055420a828711f60a1400283b10d7a241c22e83ef11dd0a1e3f28155082a0a1c2e783b105120a1400286870c6e0a1c233826d05150a1e3f28155082a0ec41448285000a1a1c4b2863709410a16143828900364a6c1428c4304de2282142c287050a006c3f28c4302aa1054328428b851219bc00d8105062a235a142c3a708ba0a1c142801b051219bc08284111886194414583b508db11b4681428b8036310c14587c504de2252145c2890cde104400d842f020a0fdc1bd82330a761a2434a83bc850f0a1400d8289085e19bc08287e502aa) (ReplayFast.packedGroup 6 0x9bc139827114612066137827114551a2e1378273137d013e351855504ce205c02783e70d1614bc03781e11ac1205e133804f0d19204e1ad8df6901f099c2fe868a8d9f10943678f0c901b4424036480b8cbe0ef21fcc3f909611bf66ee86fd07791fde76480cd1c8118f631e83bc8feb1f5427e47e58a1e12dc2c585748c67109431944b18cde12c23e6c3750f991f5616184b907791f2621390f28eff164c212877e8f7f0dec38e450588b6141227bc4f70f5f0d6495a463d86f618f23c1c42521e618dc8e9476f884a1f223b2c37b0c622302261c18b098642723adc2c7096e468238ac34f0cee33d230ad23d15191436305867682d73a340b583bc85ab3da416a8ac4893f3f1c87f43f987e64b0c1314393a366001a189c2f705d639420dbc56d0f5d00a60db8431023a14341c9849f062600a411e882f139a09e44f0439388620474189849f07f21434014823d105e18541a283931e8d185624f8313105e00a41a983f90a1a0e4c97d9000893f06c41fc83130a1a00a4218861513aa27743e189df07de105c20c89e1093e264230ac3130f8610c4014811d07f2127c11e850d0e2a18545ef8bfb02be2ff238ac349168609f45fb4313836200a40448431023a00a4189849f0d7518ce23680ba8b870f9c18e45c184da09bc4d842b38d2a0aca286c4310a1a04722d1c27304da293a2abc3e111051436286909b0aae143402980288a1b310c28685578b8600a2286c3f9005210c424fcef5017e127c04e8e330fb9127e77a8e3301ea09144d386bd0d0e3afc319862d04660cb433b92de883b12ec1de43f9849200a21c9c359057a21948d083bd06f608f482c413f882204fa159c8fd03c106860a3825482bf3b6c1e7850c8277294c9408a3282570aac04e832081db2f7c9408b8881bb1ab43e1403b978e4a045bd402988620474014841d086200ec08e40bd86a60cda04bc10511e100ee0d08029a19200a41a98539084a041401d82bd0f8a155c2ae8865077a0f9c1f98707033100ee01481ff07fe025c01d80dd13c61cdc3c4843707c2127c140876f0726270201dc097005207fc303909b06a610c405e86b700761dbc159875a807710c435b860701da00ec095901f0bbe09cc32d412b82be3b7c1398c368077181c095813b007609cc5d1403b84e6176401d82b3868a404a09dc273174104ae1398b9681db0acc139803a817b025c01481ff0c0e0d4c417856105063bd43718d0307ce0b1c31685c1025602f43b792fb0eb60d147fe40bd87fe1c2429c810f010a0c840768719049e095c6bc40b9a50227aa04bc029084a025c20680b9000e168a04bc431023a025c01491b5017a0fe409d827306050fe60148097017a02e41a9909b236a0fe4198875b068a400413e83cd16790fe6139865b00760d1499240bd884a0fe204bd0c9012e00a408280bd1055025e218809702390c0e4e089d51dbe277a05cc353084a0af427a83030f89025e01486ad236a025c16487830c5602e43b2813a817300a404b82c90f0618ac84d80b90e2a18523c1c539192e1d743ee809d0f351d6e5e38b7b1dbe2f4238ac02904e602e635691b501720cc61988bde817346d405e86ad00760d1484d865b079a1a0204bc3530a72109419c86e325fa02fc05c859b06fa025c010465b84de2d62198cb891dbe2ff209dc33113dd025e04e813b012d0a1621280070f9100a601481b7886206dc20e811c836f10c408e81a1800e0a12014c4310052047415e8865077a0dec1be87c501ee12fc0db80f481bb1bdc81b875b13da4a044e440298052068406e89e30f86181c80f8295938627ac4e38edf13f90376218811d034210c435d802913c6001c46f86950c5a196c1ef834123420a5406e465b8f121e4c37b86d9093e0a04314d2811381127e14089d48663272c76f8a00862710c43df41ada55a3afa06ec4250d7a10442368124805310c408e842500520ee41bd83f507e60f9c1de90f1066206dc06e84bf0f890376621842500520ee41bd83bd034203743e181b70c6612e40d682b31fe639c4171901685674bec1e983cd02bf09cc61240298862047416480290fba1a5c3c182c900521f7434b837d058e03740d090f106663afc31e820d01d900a66218105057a001c16381a101ba1f0c212809d02be0ecc14a845b0b7618b431884fb1d1a3bd419580290e3a06b41a290010c523f7a014c0290c0e0c8438c81a5035a0d14800900d1dda000c80983d3079a120c1594295858e170477a41a18862068408e842507720df4972860b024a06de1f38677013a3bd46f992e1036d0686218811d086203743ea82bd000e0b243058425074e1f7434b846d0c421c5418983191dea19dc323833311fa009c330865b034106b6833803a834311d424f81ad03423efc7cb8fcd070e0a5238ac60b05921f7434b86210cee310c15e871506420cac77a47158e321c540df47dd81ea020a3eac60b02be18842e08ef50239170633b809d06560ccc19081b791fa0ab4013415f813a10943ae83bb0faa0dec1568677004e0c8c19488fc81bb109421887bf21fa1aec35e85411c4e10440db846d01ba1704092811c81bb0af4164815f207a0374041446d820e49820afc09d064a057c236811c8f7f1efc08e47d58eba0eec192837b0ced1efe47188350d71170671381b7240e150404e906f055a011c30485c1076d))) (q (q (ReplayFast.packedGroup 6 0x166613781430b2e2cac59689af04e62cbc6c587d11976176428b8b290d1e2c8a0a1c1430b31177697c928c8b3308f42e045858bfe1e5c92d86ba828709bc2cb81430b0914de1ff8a990a6e1e220a1c1430b321774029888515ce0d2434c930f09411a662d48ae3079e1f6a2eec2730bba0d240448b708b332214574458584de165c34c86ef0862166402986bd1d7e151434383ff110a2bac57383490b0a057c28b874515c516662cc86ef907a20822ccc3ff0b3209cc576469984de165c2188b7307fa1a6402986bd16da3afc1a485450b0a14745748821082a1b5e97c84388d33165c137827316e91a3e1a9840d07220c7233ec14f1ecd195e2ff865387220e822fec2670d1e19b4216810508220fdc2d4837b047a278c46f90fb0f89050e0ff8431005210b4336810508221504713847b0fe2213c2f785fd028602140138d0321260794050931306821b5a044c26701123cf2306c789115917e632b86ee8bcf10548fe45dd8ca62bb22cbc24904de09b41218b1e8abf0e4490a436f86de0c2a128c40d0b2d074e1b4860c81bf045c06c825114ae037c28b81d31099037e06f8251170201bc5f792db257d074e071825101be07cc55a8b8100de2fbc004842b06720cf426092bf02e74b6c411867681bf03640b9806f0bba1ae41288b8115fe157c0f68ab5025e2fac5f7851d01be038c429800303a615142be833b258222fc7aa45dd8c5e157a0e9cf5b1eb2074c48f81a48abf05cc1288b811682037c07180d90abe0cf421592968abf01bc5f792bf0ab710348609105063d15661388a3a8a5709c45434251822e09440f68d6884a3094454443e58a2e366a128c25103d235a2128c1730c5e07f20b9c11704a205cc42d43139fee17e2128c1f10a5605cc127cb4104f6295a0b9c26f03e235920b8c1711c563d440b98f1c82270584089421f849e08e20eec26b04c505c60ee817102ea38da0eecf7b02de39ca0b0c161062614f20b0c2e505e20bcc72a415d9cc6344416f8e588227044c730415b82ba02d40be81e280df01bc09bc09b0a821044373406f822e01bc42c827300df045c0378267043e493442f40ad83e2159433e406f843e01bc009c5350d5a104434485e7262a17741b4929f063a04a404c80130b6501be08b806f0d360f94037821f015a093429a866d03e20da42b280b50ede056c19d8d0912461f82056c21f07ca0da405685350d461554385855b0d3212e42d940ad84e6203c5b5406f822e21741f2840f043e01bc5a081f10a6a0da41068801015a058409b81dd0ab2157c128803524b501be10f83e500de2a2242fca8917e1217642e83e4841b0834811485d843e01bc91c480f84de2fc20b2cf6d02ca3f3a1f2c11707ca292434dc80f14ad0f9610f83e5170222d41398b9e87cb045c34d821f07ca2a2442dcbf110b309fc52b43e58d460f9475c8b6716a2212c5ad469b822e48e445a821e8b6b36dc19080470d35163e351855512763afc25f870a846f1ab40f884110a6a0da42ee858f0d1101be3518555046e01ba10fc5b5043e2faa42bc41106aa0c7210fc1170b6a2bfc10f85b514ad087e10f85b5047a203a426c27f17e1087e10f85b503ea2fc413c82431755087e2da8a57109a16d410f880f84ee2eaa10fc5b517da2e041208ab5025e087c5eb88570b6a2ad45c08bed09aa21645e5850320ca31e4407485986ce0a7c65e90b1061617ec27e48578b6a18bc35d8bed156a135406f88531eaa337c281485586ce33d210fc5df01e64a04835821e90a731e486d931a909b16d413d8b408fe3099c98b87f08ca30f2c32845b58b6a045c54445b58c5e16d20a3c42f0a5214ec41d82231276051c33f91808b6b09c408b826f145115be41d811f0d0a16d2299c1ed01c90956236842506aa234419c880d059220020d0c2550a5214ec0d081e10bde1f0212ac4111bca336409f85fd0ade0952258c427082219b41aa818508da02bc0498323187214a429981e10d3d061621384110cda0d5419e833908da13341648093064630e411981e106f60614258462f885602d431744a5894a0c7241dc5290a7602ca400c09306451a9e346907f0926047a2dac9110b6a20ea0ecc26303b208e2317c573100114be08b8a8480df1554351870b006a14bc426806e809f1a8c353804e89c31554351862f223618d427047f58fea140a428c40f0d2216d4427c19121091bb61c691628d431a843764567849607f2299c567028608cc0f087c0831f063c299484d81664602425c373078a133a2c0c4d30b01211e1cb833c87cb1a8c1f248178cda0e6229ecfdb1ff60bb4731413d84d214f409e4799a45604c43cc480f9c863e341768fb48c5f1a8c2aa8817046f115c11b45b58bda17ec0dc44e18c5e02cc037880e846f156c11b43e58aaa158c8b381f109c20f94297892b0b6921162b2819290832a346218b6e907f09dc57a452b81b2424a0eac53d0cfe14ac0ea883ba30206e241cc26f146120de0c688e6906b185c527483386860f7a416c1f1016a20b2418c2731525204e05a8812905b0d848a34829816a15948a34001816a000221ad0750869209e1ad9268904b24d4092400580aa0012406d0f910190e460828390866b122c19a48238ce224c22d1c2710b45208601484a08d97196436540058966001221ac3ff086908b6207822c903f09bc1388a2c9037) (ReplayFast.packedGroup 6 0x6c01043e58cde10ac1fb43e197a20d0c5fa439384fa2f7a189c6f7206e0c4a15dc67b07ca20120e6c27b02a100fe0a8827b007d06de03e8020807f07340198151049200fc109415f84ce4932044c42505760e4a01fc26f0112297401f8187050900fe1fe8a5b14a612142ec815f1db60fbc1a087e30fce0f848e8876b0e1e0e3c01f8efb036e2014149862d00ce49e2270c353063912c6509904914d5073612481cc82530d5409441cd82a209ec0e6446b892e016a130d04500b5095643e826108d504a615e80f7060a02bc055812881c740040718fbe830b10943368411030a095222cc4d3068616220e6c03302a20734109c26f14a90736019815109da07341378212889b21f415dc2610edd084e52d8a5d042612141e9837524ca2942109ca5907fe09f452f866f0ede0d5452983ef1db617640af83e10fc60d0c3b58a51071e0a4c83d41cd82a209bc019815109da09f42588a5e82a3050c0a88b20837717cc65e416587a6434a0a8c143006609c450e41438492013a094c2a30041028e1a18f56809f00cc05181bb0066028c138804f07a604a43b9404f8066013c0a180a308320ff421b87890dee40dc0878edb167a495c91e41438066028c0dd803301460734019804f2192028c0a183d304e21dcc0c38b3a825304a48fa8b3a828710641fe84370f1240dc138867508621af476d923d167a145c12288551536140c26a9016814728841368142809f00cc051804f02a205945b983c907a60f3c2268b6082cb084c09482bb16be0f045aa816504fe2dd215dc3c90c4d05465168a2f07920f3c51385a91449013e0518033009e054415d827104ee09fc59884e1169105465108a2f144e10540a892f9086d0546133843107f628949268584809f028c0198459057609c4027815088b328bc0278a3104f2050a094cb4507922cfa051c033025211641388277014513b601990c888b32884516883d144d050e11e8a1e825300cc0948143057511365a691f516ad0aee1388b468287050c138827f1691050e0a182138b5206ec1e78271167907361388b42828712c411e81430b8226ca0a1c029028506ee1388b448287106413891ff15bd04a65168a2f1456288440d85a9144a0f3c3ed84b1131903fe1a18a22810326fc5768b710ffe2dda029c1290f8900ce08b803302862c84124815101022d1c5a289b307fe014c56f8821082a4a341f78789167a1bdc81b880501fe48f2029ccbb00a62d0a040c08102a32d2413c80a3847a2cc2040c267168a0ffc9268b4301022b7c4108e270b224a342e58b3d0f161b4c11e92d7166102064d9834907fe47f4819841501423bd459f4033822e02040a189c1042600a404081430376208415d841517060d241ff84390f1a1bd401980a301e310bc33781051b0611ea051cb8507fe2e0c1a484390f1240dc2188b870d0e1af406d90411d7e145c3a2876c80670ffc20a834908721e2481b86f70f0e1cbc4578401170e036c82188052082146428b851b00660214043868f16fa0dcc39380f10ba61b2418686cd0d8e151c051815103990aee0408213037620840a183ff05762e1494687890dee40dc94d8b87100a48f482080850a2e1a3c3b642bba22a06ea109c08102862704040814304262bbc5c183ff069240cc8fe80a1082a3bd45bf4213837602040a1866f15de48041ff911525361bdc5c28b870f12362c946876d0ede2dfa103c5c7042506ee040814304fa2e2207fc0850a2e1a3a040c1170102050c3e88207037616440dd823d01fe157c21886bd1d7e1a1c21781051a1a208c11941bb81fe0aec25083c907fe4a343c4903703761e2c36985cf1c4d06ee11e827503750aee07f824925ee27745f98349085e19bc08284310576424c05084ed0df10aee35e877084131e2471241bb97623b6c5d340818fa2050c103808101fe092410084a1082a08241e489dd16062fcc0dd87ff0a2e49cc5fc42098cae0aea040c7d10286081c11e80ff04924bdc10084a108b217f44ea826707fe128420a842f0cde041421b8789089a10442f782090a52098c04090928bfb10548ff827515e9116697b82bb88621af47df420780a61f420b2c6a30f2d03fe2188ef511c6014c07f85a908b21af41998ebe81ff00a4029820111c6081c88184311dea02841d383ff048a213407f82bb10a605944078207139a17f433e416595ea059457d4853934a1fc454b42bb975a2f6455b8165879e19f207fc1110d0e1af43078ebf02ca3b9c785833300aa03a407f8fa5224a12d43aa82ba909b277458187f117e5203e1a4903290030ff41a480db0872145c3c48d4d1be51fc61a491b68fc3208c38a405b80b60f241e38bce8fa3050c13e82750e1708f45d94699878247fa2f7c66d020a104421683f706e2099c92c85cb0bde0e3c1c090f105260044889906e8c6f106c92041b599ea06d475d439386a60c542ae83928287045c0a14599813614e47a288728b0b099c2c2455d8aba208c09480670b2f0aa49234537879a20ca14cc367092d081e87887c90c6e081c11d87bc828709bc2cb81431656166456e882107920a640148273165e10bc33681050a6d1666137814304e62cbc14c89af07fe4a6c59490f106920284819429984de165c0a18b2b165a0ff41398b2f0b322b744108415251a0fbc3c48b230dee40dc14c8517021e0214347c39124e1)) (q (ReplayFast.packedGroup 6 0x98e08b8263087709cc62186f084c7045c2d240818102105408b819f087617fc12182630c2e09cc5d64617856a09cc57a45ff882a045c2d285ff04e6276a2ffc117033e09cc4d685a993be1474999886b0fb20d0494789d28b4b2784621868a87df0ad413e827315bd098e1f78af68103105408b808104c609b431983c917e60ad4581426387fe1694946827913fd02060828117085a067c11580fd086210ec621826b0d7208047df8d6f078e32cc949808119be1e740d482628103105413c808104de2f4a2d2c7930db209e414089e088770414216866d0be610ea1fdc27316190e6e42a829f06ce42c429d839a833f045c0cf83fb188600cc2d285a913aa17fc77a8afb17b6028490087f10e222f643f4929b20a22f722ffc11707f616942d489d509422bec20a92f723fd16a60cf81170b52105447184a08b530fec2d28afb022e067c1fd85a513aa0ad488a8bd88b4b310c1fd81170aae22141378ae28aaf09bc4da43fb833e045c1fd8ef50142155c2d48edf099e238c5fc929b1099155e08b83fb033e3bd40508c430066238c76f84cf09ee09bc5b98ae90fe24a6c5b644f784de26ea267d2810dee1e241e78557099d0fee08b83fb0942105471287890dee4a0427b43fb822e128497c8e24833f067c62185a504e60fea2d2c65b17bd0fee13e8b3c833f045c1fd85ff033e105c2d492811dbe1bdc3c48e250a9610e41e68c4309421bc42d282bd077a187413e862b0ee516961a4842925f62f342d28bd08b53310c01944f781fa12844e0869915dd067e07e85a90e1a1bdc37a872d0f1238945c484a121e2278458380a1011a1fc4068819f17ee0d140978bd309ee2af22ffcc43006617ae38492808b534a044e58c4715e5169635687f88a2b2f9c1ec8be284bf184c41a41ed84be14520adc1ed09f6118c0ad451b808236da242c35508d7006c0d0c10706f20f920a1c277174d03f610a80fd006606840a1826184de09d411e8a428343085407e827b028503f6124823d01fa06c41308c4304da09cc3178a4e82cb09b452640fd84c2068462181b114b628441ff846b14ba059452a83c9251a03f4189878882cb103452e83ff06ea18b48fa861902ca2942235c3ff14b608f42d48a4314aa185c94684850f16296482286d30ca22942130c24904e208f412281b104c207c420c81a107fe146c2d285dd08d620fc1ff87890dee40dc08786790cf606742e583a104ee31ec5d48baf07923c9a2d2c1f1081e099c2ff85a5105111ae21c846b086d177613b8bb084c309c411e863d034210641ff82610bba10e421b85eb08d70d042354261834218f412284190cfa098421b467d8f1a1b54939851704ee2aac5d68baf201641141a18ba48c7b08f4138851b834216a413f82770a362eca2f5cbe7251a2fe22eec789206e09c413b8bad1762412457a43ef978a0ad44e8422397ee0f645fe41a18bd6310c1f7863d14360ffc11190d1143228440d085dd142d18f662183ef0bd609e411e8a0e8bd709c42f545ef84fe2c1a2f5c3ef04ee08f457a44859092297c11e867c87df092462183ef044612142f5895d03421bea2f5c48518860fbc2f5826d047a09cc52745eb890a310c1f7822304da08f40d085ef23fe18bc4c7448598860fbc242823d04460fbc62185eb0c7a19f613c8a428c7b310c52f45eb988606842f791ff0c5e26421f7c27107dd158e13f8bde8a6f09fc5fd43ef87de09dc13f870a87df18bc0d842238cfa088c1f78c43142214dc1398a1a8a6f310c317898a87df088c29b827108322bec1f78249160514de11182711609088e11185eb188614dc2b181b10d1e18f4124868d0e4e1e242a5841321511c9e81b8edb106118f62b182231886092431e468f909214de11185eb0cfa310c2b1853701fa1a3c37dc23d0b451be61398a8e8d1f310c2f582230ac619f4317853681fb296428e80fd0c5e297a31ec63d0c5a17ba29bc99b132a0f6428e87e701fa1ccc4d08a990a6e15cc14487c51325158e111867d1886267c52e82730c5e2a52111c68f0bd61be40d8824903e20ffc20c84370f121bdc138810f010a10c411186b71f7d088e0f88419086e1e2481b867b0a2e158c37d83ef04ee0da466c8ba71b6e16dc190848f04451bee2b181f106d233646db85b706421eb424780b31ab91a3e34786f98cfa1be413889de8df318bc13886cd84fe2ff2347c5eb07fe19f420c84370f1240dc1ec827117b2106421b8789206e09c41ec8edb0d1e18bc2e9468f849227ea346c27314f117ae347867d18861b342f58a7904e6294a2f5cc430cfa1a3c36683cf07820f3437c86fb0d1a17ac528871f84e629b2346c46714a917ae2f5881306b60af4346907a8df725742e38a688df31b344d0823d04f2263a366c2490c5e1bea347c2490d1d1b26212827f06720af45e9468f83621a3c13892f68d1f02d4138882725f51a36184848f02f919f606381b08caf47fc582463d94a60fbc52d463384f22812316d1d108622124587451b9092146a2d2c68d0b4a1a42313cf0b1f7e0eb47e745fd8aca20b22f7c415260a18bc25045d384fe2fda2e7cd87021d171e05a80f68b831c7c8d344d18c6603da221c34f061104c691587990262110c268459185ba3fc22c2c7f71f4d157e72692ef1f85151e31e83b88a3710c457840ab890214243d8851e8037103405780ab0126) (q (ReplayFast.packedGroup 6 0x6a2161c66d07360ad63b7839f048f0f1c13f8bd2846f18bc01d8035033e174c1ff8419086e1e2481b86f7081a08dc08780850dce145c33d86cc846f0ffc20c843706aa19b4206878d0daa1e2437b83ff021e021466f86e71872145c0d481d304fe07e65fd845917a5074e2f9874a83530fb41fa81e6833f00d401d80231422067c04cc099144209f452f87ef14aa0f241e38a5b14a21a7414c8a5c813318bc2068a5923a20d540d4834314a20a7c14c8cdf0f3a42c41828a5d013214a4932845f0c4506a61ff843926661e2452e86f70cda043c2f1808514aa337c1e38a50833f008c01a83ff14b2284401d840d033e288413e8a5f08560d543f7833d14aa151454c87890f1a1bdc81b86d5021e0f640428a5d19be1b9c34e8a510a2e296c1a18580833f18bc0118a1101fa28cc52c840d07fe474421b87890dee043c042835519be0c7c5288c790686000c09785331405050e14f879d060a20348bd926482770424659413186f2499206bc23301ae208a01ac271006a00ec01181311032008c09d8355028606161378a0c82870ffc40d842b067a156c042810f0e221fa413783d9145d04ee01181850cce008c1e483c7103e1a741cd871e826300d401d802304e604c43178355152a125c12a8a6d078e119a098c273004619b431785e308ce0f241e38a93073629b201ac2710262008c40c803b07fe4be40118273081a2a6421b83df08260d041a180350cde091c266833d0672298c2b6829908be29fa098c27100761a041a0813104e618bc01ac40d004629b414f82990f3a42c41828a950a52117c01a917b263904c60118681068618bc37c403b826200ec076813b033e0b540a188a717a9050e1d3814325ed067e09d8131007603b41e683c1079e03f41b4819f1dbe139c3648be500262f9a0cfc3fb16f504ee098803b01da10641ff80fd086e1e2437b903702762df457d810f010a0da40cf8ab103a604bc7a781a90a2e36dc8f18f26835319ec7a6853517b904ee098803b01da10641ff84370f121bdc94081cd01fa04c401181f90c5e2e22076c3ff004603f45198a5302763b7c26786f714ba296c3c486ad1c4a295407684390a960d041e68a5109ea431c1b7824305860b1463c824b140646c40d240ed83ea474201dc0ed02620ffc01182370076294c5ec8afb167a106421d92f703521c443f4839320920ad20d4cafb0046294c20c843b17aa043c04281a888772f6407b8185178e21ac5ee41a986aa0e9c0d492f6856b07d45ee403b846e0f341e083cf056a00ec5f180f7179900ee20c83ff01fa00ec37b87110f121fa421c843b01ee061457c8461a0920f8221dcafd167e2f9428a827d03ea2fa201dc03b25020fee07b8b7e856b294407b8a54846f0ffc07e8237056a0b5613d8b3c856b106421b87890dee4a040e640ed8262008c0768a530c5e158a0a1c243028503b6076813100460f341e082b50c5e0d5416a80f7073f09fc5f442d58d922f2215aca510b8e2952076c13107fe03f40118237083210dc3c486f704fe18bc076423794a604ec10586f723a21e242a5413184e204c20d4c56701c904c611b802309ce06a40984237804608dc15a839f05aa0fbe1378a2485ab0f0416a439f804618bc346802307820f34139846701ee29b215ac0fd146e0f041e68a3901ee28d211bc023046e0ad497c8a9907be0b545398a6f068603dc53042d59dbe09bc3338185145d0ad6011862f0bd61a3211bc1310c5e08b61378150841728cc5298edf099e29740fa8a5a83f303f413f8a328353008c1398a791dbe133c54a8a93046e20e20cfc1f901c904c607e8273148102061d68f028047067c082887d033e1034040842f0cde045c08280fd0862310c1c883e510460de4011826b024e1a1c10586bd02623afc1a0856d0e8a0c7c32081a92219082e33784e706a60ad418e863500cd04c610086bd035a3eca093c105085e208c32985f70bf2049a011c081033e310c08b80fd04c60804116826303ea041420683e506f20e4462184a10cde082c681909308f20cac1a783a10bf61a0c0e08023056a41bc6918131048246ac16a8f691f6e0f24563420b820a10bc411839121260cb4119853b04150ad623085c5246d02de206839f07420de415580b684c714d42c740818102045c0cf810510fa1282040c081033e0ad413183ef06820d1423f843b0a6a248c1fd8af888ff125c57c8ded04de2b8221dc10508762c2a1f7c3ff082a0ad421c87930db21e2437b8263010203f41f7847f021e02142858521079209cc94f84f90cad14861398b028a170a04583447f95e609cc57743ef87fe105415a84390f1240dc37b878704c6067c20680810aee4c54087808707de48f433c861908fe0dc43be850b0a421d843d443ef963a09cc5824263856a020420a819f07de0d041a285a523fe09cc1e48263179e248c24b853517f1098e1a28341033e041498a85e71b16125c2e5800704c5179e082843b17a1169604082b507de0d141a08415033e47fc1e485a5262a14d44918c128b4b067c4428bfd092e2f4a21dc42d1046157419b86eb12450fbe2f382b486270c4c30642b5856a045c21d42b5822e02044f0826f1bda26fa131c78f085a157431b4081882a020413182b507de09cc5f986d116010fbe62183ee856b310c15a8b7104de2fda15ac3ff06920ad421c92f9160d) (ReplayFast.packedGroup 6 0x16c116415b826e004a02dc789206e41440564001822e000402d8bd3027b09c4536405b8002045c13f8344800304f408b800117f609c45494001866204f408b83d302b60d0c17c83df0f261b64000827705022eca000c3d30662016c0098117027a056c1a183df0f261b643c4903709a610c435d8007106e000428183031bd20a048238b8885f3045c3408a5e82b72fdc1388a8e827b04f413f811706cd04f620b801300b6045c0f4833107fe0f4c17c834309a610cc3c49037027a0c0c13f8313002504f619884310d76004c80b8503027a056a17cc11704fe09cc52c405b80b6045c17c8b4904f6297a17cc27105f1016e1b4805b022e0dbc13e8b4486df09c41b3405b80b60f4c1ff8417086e1e2481b827320a209f45a34369866210c435d87c300250d9e1398a5a868b09cc5284331856a004a189c27314ba37145194303822e41441818bfd04e22a52181c11704e609fc52e42f99036297a15ac53925b60ad216ac37d23e50756134840f0d4e07541348850827704ec12842c386a61572123c42d048d0ad61b48598834310340d0429984e207e2027c215009d081e0a88b26807f085401f418f81d6081a048c091031d096e2158780848f041420d42378cda11ea111c29f021e02141118cbd092649c2111ccbd24ca0ddc302420b8b3a000a0fac187133d03e607c87fc83773894958878881fb13d41b740ed882a106452a40d7884e096a06ac3a51ed102b61378a2e81330f041e48c2081131d4c712403b94ea13e451b40158aba188c3b440138046432404c8089002a02d40768013081a035a009c0b501fa09fc00981bb0ac20d4c94f80d50075004e1988013015903b600a80b50132022401180ed081a006c0d0819e82632f742678bf8815b02b45ef84cf17f502b613f8b888133022400a802301fa02b404c8b0114b22e0c5fa84191dbe2f6409889db23fa0d041a28497179904c6206801b0342174a04cc0ad011200540508023086207d404c84190416088c58289ad04f60d2456f813119ca20fa111c7f10b51082e04c8023002a022405681f5081a082a06bc01b034207e204cc023002a022405681f50142284452e87f107b226443f380d701321ccc4198a5083eb03f40c281f515de2c1476f8afa83eb02843f881bb016a0c0a0ddc1cd05aa3b7c0e941859466294c76f8a5c815b022400a802301fa19b40568b0114b22e0c20c818517b21dbc1118be313b647fc1e383c9179a06ec5f94185899e2fcc0fa85d2815b10441ff8089002a008c0c280ad1422106411189ad107e0d2413d820d08722b7c13f878901762c1c37b82ab0f6a043c41d92d484471044105c485044502b633681850ede10441ff8089002a02843f8820b03ea02b40d0801b0942277413b928d139a1e2413d86f71366043c3da80bb010a20ec155832480370d5400d40ad841607d4215801501421fc433681850ede022401189910132295452d80d7153229443c683430159082e00a80a10fe20224011820b0e82088e05a81f88417264405a819e830b022401180fd030a28445778afb099e2c0c0fa85ee830b022400a80a1004603f43f88185041626444ea84cf13ba07d43a0420b81fa008c00a808907fe02d411181f50416106411b86f70f1210dc13d8772846f09ec0a14223833e07e613f827b169106164e08a33016a07320a1c15125022cf2098d3330bdd035e1aa8131003502b626983550ebe1b542c385890a8a145c19b885705620a4c17c4089804610c408e8271002a022405680d706d2008c1168143081a11aa0a1ccd30dee4a041f740d781ae02b605a80148113005401180b5030a02d41ff802301ae08b405682810e6e1cf437b90370e66043c940808501122a2c539928d0fde29ea044c3550112104423583ee815b0d541ff802303ea0a0439b873d0dee40dc399810f250202140448a7310061852044c3d914ee1fbc66f8a7f115a12c202dc27d02a100ee29a86a30b7100d641d879c802b008c218811d006a139c00a4035804602b48e8801500760da401a819f03f2022402d84970286074e13d8b4680b70ffc02d84370f121bdc0878085253e074a0fcc023007600540568035033e4c541d1808903a709fc0d4cbfd17a60c4c5f4419f94be09f451041438a6a2152056c01509ce02b206bc023103502b6011881b006b005401d836924de02b42b288a707da0cec93287ea802b06a401a803b01ae005411b8be30fde050c142401581ae067c01a803b03a617bc1aa842b0fde133419c833d15fa15b41e3801515f1074e06b81a9033e106401a803b07fe074c1aa842b0fde133419c833d0ada005402d869d0ab6021408786f70e221e243f484610871074e0a180070569050e1aa814281af00ec20681a9033e106401a83ff086e1e2437b903703a6043c06b808506aa1b9c61c851704ee48f45d68bf50a5215bc2e941d384f62b7a06bc19f08320ffc21b87890dee00ec206810f010a074c1aa86e7187210ac266833d01ae150a0e9c19f04fe00ec20c83ff086e1e2437b810f010a1e843c686d5206e10340d4803504460d543738517048e074c0fc4247a2f620347a4401586aa103414f879d002a117c48f423787920f1c5f98bcd07360a645fa41a9846e067c01a803b0c5e06a412a839f0d9a0a6412341a9886219b416186bb0ede19b4206805b053e0d9c185839d1256))))) (q (q (q (ReplayFast.packedGroup 6 0x194205cc58b236502b60898161015a14f41748fe0815b0bd48ed40a980022bfc9198b808133026456785db154902662ec85df1551022e00086ec811300043dd408788420fda039c6bd002500fe000869a8077000422840338002416a014c2cf00e5008e0008bba8027000454f89d8800300040d88029004604a42168105010e004a014c08b005204a401f8033037609cc59e4029807e04a4019803b03762d62011c0290152031c09284a104e602b4094803f004602240198b4709f22d1413c8098815b031c05c80ad01fd02e601f83ff082e0d2421c87890dee09cc0a140ad807e04a401981bb16a502a6014803f000209cc4d9408b800203fa014c03f00762dc401d803f02520ffc2168105002600044108029137e10541a484390f121bdc0878085046e2ddc0548b48808b0c743ce82ab0089022601d843108b9021e1a9853905861e740959241008b001c123403f84fa09bc0948033007e00040098821011200a433a803b17be011429c803b0f3a06a2022c03b025200cc0008013104202245ef840d1226278420a83fd17ee0d2421c80db0f12146437b8619100a410c1b8880106f2022c04380ef0ec60aac3ee830d008a1b1a01fc26f007e004c094803b08622ff43e18e2703fe071201fc12900660004009882100762ff4238803e809f0424062403b8076310c094403b800213b401d9115025202b401d812701a602e4621826f009d034e05c8c430076049c00080131042105405480890aad02e6009803b0802044405c826f108102e600080131042105401d8401188600a409380b9069209bc4de40b984de2d5c97880ec815b04a40008013104200ec62180ad0112049c071824304ea2e9a056c013007610040008821082a00a45fa89df0692049c05640a987fa03c204cc243166100ee000801321920264069803a813302a409880130076104405488211c4e05542e580b91842026445b40b98152208405c841507fe03c61a486d6817327ac07880b882632f6c0099281104203c637b82088153000405481290076004c069c02901a502a600080ff07922a6497c8129007603c407f83ff042a4a343c486f701520d2494d84cf17b103c607f803b042a3c543c486f70152004c3c686f502520e9c078412980024322092c029002502a631489d4807704a405481310002004c01484a1011208541388125188600ea092c013015210c40924129815204c400080130052128404484f908622f6c092c18d0342425435e81eb0a7221bc1a9812b017502a6094842f020a04940988001002600a4250808909f210543378431026e09bc5aa826d166e0e446598687100202a45b6413789f213da094c125026200040098029094213e440f4125826200040098029094213e45a280010262004c01484a109f227740448bdb082a19bc206827b14b604142178391196620045f98539025102a6217810510460e44206820d024a02741928635015104c60098131027204dc1378c4316e504e6098813704e22a4209bc13100021bba098c137168e310c000802914ba177409b8b4709422fe41ff928d0f121bdc218810f026202149438ce4826f0ffc000802909422fe413d8a5d251a1e2437b82150862043c09880850446103414183910d7a06b418f41298f3a0a0a07fc821002503e6411834f0bea1c52076c435250100fe01f8bde81af10442168d55027102b61ff80ac816314ec29481e0815b2f7496881a2807f0f0445b4001802602b406b803f000202c413d80e382a23b7c59e40b1807e035c009813703a5000600980d7007e000405881f8815b07a405640d784e200fa02dc2d50251013e0a88edf16a500fe0008013009e07dc0f4811700b62964071840114ba03b452980ff074e035c01f8a5114660d0c1e680f301f103fe02d811701da294c009800101c6100452e8a550112092451940ed8026000405880e3822e016c009804f03d2067a02dc1170026013c0f4800101c6100402d8013000202c6215809b06aa103496d81a1187214b400d80b1067a15b4119817304b217a2071c1170026013c0f4881a809f004c02780ad816a026c051c35501c9013e0098117000204dc02780a304920612051c013022e04dc0278a5d01363a941ff8cdf25b621f452882b50a2e29540768a590cf60f1c051404f8026013c09b811700b702b413781511dbe2892027c01301363a9409b811719be4b6c43e82b50a2e013c20a8666809f0ffc056867b0fce1ccc21c826f01fe28aa000c013009e07a4000835b016a4c32027c05b04f60004027801302a2026c09b8cdf16e63b7c5aa405b84c2013e027815104f6013c0a88117045a056c519404f809e0004071827b04e2133c0098b3d23ea2cfc13b84f9166207545a3404f8002045c267805b009e07341378a52839b000408b805b23ea073202dc013026e016a0e6c213144d00ee01d8a7680b70ffc08b928d09f2016c52e40e38532045c40d819e809f28948fa8a268003004c000903901c6013c13d82711675038e027811714a209bc511404f8002004c81c81cd009e038c13d8b4484c3045c40f8a5a839b013c071811714b5038e0278117103d013e071804f04f6056e08b826081c70cc4218811702b61af417c8271039a0ffc1e98419086e1e2481b905107c2038a17cc3d305f20f7c1a1881914b10be63c4903705f228cc8288a5c85f3) (ReplayFast.packedGroup 6 0x3be1039281073d025e04d83ec80a704640294091871204da029cef5022e053c04b809100a610a40fd83ed086203bc0fb41fb8122067e62180f584de09cc0c240efa29a3f9c3e683a122220cac19986b72469025e08b803307da08f462184188123424c3c18c430121014e621805321261e0c08c80918832025a029c119029e045c62180f500a6024477a4053a3e60a9c1bd80ef00a610c2077c68b07d9026e139819e812310a46218117029e024404d8333065603d415680ee83ef0c0c1d19267062503be2148c43022e053c04d82c701ea010409280ef0eba4484191837b0cee019c10084310d7610cc7e740ef829e045c6218429020a0ecc077871d0d6e07dc2d985b9031246f20fbc431228210040e1819f0a9207da04dc3bd0a8e12fc05e8431080209d4209409181ea053c214823d01364bf47f383bd07ce0dec31c8041055a18240488247253e1aec34440918d6e0e3473f80908137090411e80f50082053c163832b237a0aac0fd837b055a0a443048067048e026a0fdc429077618c4120833306560b1c11e80f5055a310c08b814f024a009c07788fd0d6e07ec04540f5829e3bd407a837d05aa4bf416388250d2e45cc34b90230a0a0aba06bc1ff01ad091e29d83e883370c0c1d18edf0661053e08c824b0486091c0cd8119194610a48a6824b18861bf41248243022e106410483ed06060f4c19283a3029e01ac0798e188337092c62186fd0486045c330811905b6091c0cd92b5049e08241e98325029e38d2127c2430831066e62181170232066c16d4247848e09b412742db87da09bc200419b8cbe0d4c2134097812e045c1f6409780660c0c77a88e30626066c21386bd012e06ce93383a28337041441784171dbe1b0c1d140ef820a10441da86e281a724442f684528027310c104801301a309d41e9401385b6041408b83ed19760cc43368411085a0fdc849819b08060e8c41180131076023629d81b28027045c2bb801307da32ec198810505b6424c3368411085a0fdc0cd8403074623c425080a1082a0c4c046879d008a03bc192832d01a2340c379860f01a5066e05083ed19760cc4208808d0336173c819851706820d1c2e18323064a0a8c88942db988609f6104827d0359099627e90b10a05097611482db1cd5094e0018f7325da38c2114c15d044e0bc416c8e5c844f0bd4179859082bb057468882f705c23fb20fbd02b204a15fc80741f38236010a0f4d02d207a49620e1c1c3133604641fd41c384e2276a0dec6b10c8506c61a8840924a21fea0d7c01720a60faa0b9c4571d05013e082804e82cf2aec5518edf15610076032801d04ba094c03c8517037a49220a8c10707e20fd4084802100ba0ee209cc26f03f103be1a0804481b349f415a401b8342006c27340b580de1af2051c2770799018664a80611029008e011863f1f9d026e1c681830d7a409a048c1b101de0542021c1170136010c05180b501e2089a021c117008603640b3404381360d540218091035e1b9c06c92c08123010c0f481f703e6026c08b8ddd06aa01bc06c833d258210ac94186b90cc610e2021c1e9000209940fb809b06aa01bc26081390086070c12b81910aea092411486bd0b69010e048800106aa026c09c86e707ce0c8496d88e900860b04980802082730cbc26081e903e637740fb800100de145c29f843b0676091c0048173049204e41d1443b8492456219dc11703d203c20b3c1e903ee07cc04d835500de0ce4758833b085636dc61c86b921f21f940d781670873069421bc24704e2096221ac27f0359089e08b835b016a09ec1044139863e0cc435e8313034a176426a8227204d04de175878520da0f5206fc137027228f2000c00101bd01be000806e871b00041c6443380021e8a038c00100e110c60008702830700040c1442780022a7a20dc001178510660008d1480d30004034441780021e4220ac0012115104e00089ce880300044dc43ff800228a21fec00116d10d36000834c87f700044f943ef800230c21f6c00113b10f5600083d487af00041eb43db80020f6a1eec00107b90f860008b3487bf00045bc43d980022eda1e9c00117550f3e0008bbe879b00045e043c9800227a21e3c00114e10f060008bb8874700045eb439f80022d421cdc00118350e4e0008c1c86df00045f043698002309a1b3c00114c90d6e0008a5686930004542434580022a0a1a1c00113310cc60008bee864b00045e5431f80022faa189c00117d90c3600089c4860700045c042f980022e72161c001173d0ad60008afe85330004588426180022c5212cc001140d093e0008aac848f000455a422d80022b5a111c00115a9084e0008b5a841b00045b2420980022d020fcc00116cd074e0008c18839b00045de41c5800230b20ddc001150d06c60008c0c835b00045f841a9800230d20d1c0011865067e00089f8830b00045b5416180022c5a0adc001181d05560008c0a82a300045c5414380022d2a09cc00102322e6209bc271170504c630384e88257000408d8bee8253000442c412788161abc22441258ce219cc01341138002036c08b824e81b7036c08d811701fd036e12180da81df000476f8bfe81b7000406d811b022e03ba07fc001149103be000806f01de11cc29540f1800235a2077c0010ab103b608d811701c7000454440db823609c429740d38da6)) (q (ReplayFast.packedGroup 6 0x13479380710e861d243a690cf0ef21b9479a8029247e3cc40b684b9056e0e148628f2f070e0e361b98324870b0ac414983071e4e433c182804d0b2a3cb425682b906e70eac77942b789ea1974213407185620a4c1838f27190a3cbc15b86470cb201c479842b785620a4c1838f27190a3cbc18282b702da0d941b941ff83fe18221b9c48d1e4e13f489e84631e620ea479a87550ef20c941c1920703fe180a15bcf27190a3cbc018804d00521b6c8678f351e623ccc15b830b095a0e9c89543458a1e0d121b3c35501350d962d58f32854b06040aa409786d6025a145c2a50f4d09d6925862483e30f1c0f88a5304e6222c53c41f194a607c450a827314f20f1c1d88a53078e127453b41f194e6294c1e3827314f222ec1458a7681e31d94123400186ca02dc0f880010412045c0784001800209d411e826f07a50d961b281c70aee000412281fc86cb045c1b283ff022e01bc1ad857701fe3394071436584e208243178434837313340dc41a59cee0ba416e8fe51fea31ec1d281a4869b08747fd4347891e13921a2c4bf008d0d0e545827117e502662e58cb501310c2618481c2867709a42f88cb086130c2410e89a8866f269413989aa865f0af423742cf859e137a196c2cf06990c9616783d4863f0b3c1ed429b859e0a6a14bc2cf052d0c3616783dc85730b3c15c42b7859e0ada185c2cf229d0bb6167844a81670bb4059430989ae02ca177c2ef01650bae17580b280d701ac05942f987a202ca17bc34701650ba617480b285e70bcc05942f5879602ca178c3c301650b8e17180b285c30b8405942df85be02ca16ec2dd01650b6616c80b285af0b5c05942d385a602ca168c2d101650b9617b80b285b70bd405942d585e202ca15dc4d90165087626980b2808b103402240f9885603e2108c40f0439061610892ba80a301440c242918256277a0fbc1f71bc9040e02881850e46040c0e584af0a12154a0ccc1250331080e17280b283fb07f40f98202804b41fc0128688832f109419b82c90ad6065c06242838c4217220adc6bb0d6e15dc0ad4279875e0eac1d48f0884cb12e43e942639e020ebc1d68fa284bb0dfc0be417b9c7e390c2be8e46806f05ec01b424f9d96390c0668fa8843b17b4679421984ca02b6056830b0165083e059850301590836272843f09f507fe037803283ef0a44205803283a714c4033812525cd05763df806682b719d401d415586120574059413d82c209cc15a40ed880a1bdc81b82ba816704f40ad813d01662f24226813d03fe03b45e68bd1064a07dc5e980b31792031c40e815506a2102465d8af9080a108c5e38edf1db62dec3f381190e1e1fb4087808518721914159800f001a1ed434f80c50466314c85387c081db04f40fb8bd311160c92059c13d064a046452880b3178e07fc5e881f717a609dc076857102aa07361e2820c816704f41928351081207fc5e881f717a611940aa80b30e221fa4828923d16f6145c18e839114a209dc0e940b3827a0c940ff8bd103ee2f4c2048351080a043c04290a3064630e41c88a5104ee03b40e68cbf04f62be459d852d01661ed2106c4050bb23b6c1b987e30fce1dac387838f021e0a4c46141ff827a0c940fb828b17a507de09e832504fe0464528415b839a0c920a1c351084215cc3da82e7067a030461d413d84de04f40ad8271144504f61388273027a050c08c8a6c827b050c08d813d0286225c6218a67132607dc65d8a6a83ef17940a1413d82b607dc138815b028604f41d8849d14d504f6139815b027907de1388a12835f0d440d88323035e315a0eec66d1c4e15041348323063a02741cc81e882b704640a1c27304de09c40ad814301460d9a0aac155179e09c45344155823205520e9c23d01d9073608d89d2831f0abc28d8c4a82bf0f9c99041478f9e10f44f241319c220eb47054105831e0772076cba501da09c452240ed82320f6206ec0bb0105035e3ce834f053e42c428b80790fc100ce019809a81871e7433f8cbc8147030c849409b85b6047406183ed2126026a04bc6b1070901d6318820f229a04c201dc0b7012e00ec03a80a3116a106a051c03301464c5412640a386060e8c0fb821901ba02a203ac03b012e02dc0518ded020a14d420880c703fe10b40298353253e138406b8d5524ba47bc00b804100ea37948298e8d0b36052c91040a3a156025a01dc097018e02dc07680a300760be2051c24b0662028c0dd827307de499c1c98147081a0a0c0d4414786ca4a82076c0b701da051c1e6815f04ee06ea0afc9f104f206a20a3c3fd04ea0f32076c097049a031c01d4097812e0f341368330812f01bc05b80ed0d46025a076c06f082602dc07683c9012e01bc13b8263068503b605b80750b9601bc04b821d02be0c3205bc31f016e09b40e640b7863e02dc0a380ed0385051e05b80d3848610c205bc31f01b6070c213823d0486037c35e82810e6e1bdc94081d304e20d1405b826f041902de2178147016e336434180d281b708f406d4229806607da113cee30afe3b920aec15d0452089c12e8e5a840f081c56c40998132093c56d428d88b60a32153d1831e510716130851d03890a46205806e84fb157c73c9204849f19d404c8acd0bc22a9a103c0df025e2c62043c409010d07ee589812f1725061625791a2829f111c8d040f581ea09f209bc26f0309) (q (ReplayFast.packedGroup 6 0x314462786472282123c2bb802d0636010418c8e45055e00c470a802b1c8e0d1c726402d8c8e00b471f914105ea383402483331c8e1c5c722859f1c990126706848f1c2a032c072807b01360a2464d8e47068e162c0a4818e805b4504188832b0e0216847068e151c8e3914099879500a100960c0816d0c8e0bcc0598025005a3d847b285ab228100b60b68181004a02cc179800b024200b47c484bb0b5606ac7c9864b1f2a191c27d848b1f1e116c1958d4903020be40248ec502da191c122824121f63e440f184af00a2072c28487290ba22c8a024c4bb0b5613ec22d81ab000e090432083b512321d42016c007001600bc25d86470242450424783470aee16ac2cf8fad1aa23eac2578509090600b40208319055e00c476380510e421c9485786c50a3e04d42dd86750b9a08540968fae8063477c1cb402d80163eac2418fad0a1212bc32381211d2e082c09985d50e2608ac3d986c10b7618442a691d71f61009605982f30c8e002c7cb8fb31eda4504188832b0e02168474f80251d9d00ae2848051095e072c031402580561b7436d90af0e7e04cc0288fc480173c9c71080550c8e002c17282f305c202cc79480031e463c8425d83652239002e0058e2100923bca005ce21005a3ca400582231e41002e14980611e4e01540058f310c963cbc799802d1e5201343238e21004a00c479184a105fe1d7418e859f214900c60168f291c42009479182fd1e4200c47938055009a031c91f86e10ef201c476e406180aa3c9c0058f31005a3ca40268e2100c20e0c19287750ef6433c3728f351e460bf47908031247e22e406384a080c300b47948f2700aa002c798864b1e5e123407d8f2305fa3c847798f2700aa3cc43258f2f1e6601343238cfd1dba01c422284410eee1f1c89f90a7077d002e71081c100c200b47948055009a191c7108f27001633f417e82ff1e4200c43d580291e5e1b842468779064a0e0c36581ff100e102c1da84e280c305b471081c1005a3ca402a804d1c423c9c17e8f2100c23cbc64283870e921de41924061805a3ca417f82fd00aa191c89e806100d21b2c403809709c501a624684b90f96101c90884e280c300b479484b90b7e12340138e2105fa3c840188055009a191c79381ff07060c943bb877b20fa1b9414d923f0902031c79580330a46240a016c0551e4e132c3268f3100c202ac793805500c2013401682fb1e42024476e402d9e4e01543278f2f0c9a3cc40308ef3098a16fc265804d0c8e388405684991dba00b407480290db61b8403b877902020c941158383254a180c40381fe80c3070471040559c423bcc0248f2701f63c8c76e802d01d2015417282f301663ca40018f2106220cac2478e8b1d7a01ec0648061217e05b40c086a102463c5a030ce211e4e01541728f2901663c84179800306223a2c07d8f2306563af40648edd1de63cc487b806902da0604030822f1e2d01a67108f2700aa0b9479482f3000612ac79940559dba388401680fb1e463c9c03482fd00aa3c82034ce211dba00b407d8f231de601247938f2900d23c8417d800301aa43dc05580290dc244dc3bc87a5061a0bb41c5857f054e3cbc1a28f2a81ab388476e802d01f63c8c77980491e4e0c7c3ba877b00ee1b9440a80d5005102ae0b680aa81ab08ac0b680d480ab0e2402a42678e361b7c3b3832c84470bf40e0c0251e4503ee0128e2080e30e241924055861a41b414b404d8c8e013487b8ef2809b3c9c17a80551c420e9c02640559e4e0bd4794864d1e6201541d38f271c423ca40128ef31e461314038864f1e660f1479786ff09ba46ac352822b047a3c5c88791310b823c82038ce21004a3c8c1d38f291e4e0b94038818b04823a3431f8357188615cc44b8003054e0d0a038ce21004a3c8c03880aba20e3da2038c119157209c450440559e4e3bcc1d58f23098a3ca41d380710c9e3ccc797912709ba46ac796822b047a3c5c25181c100aa3da4795919d08ee15e439f879f059d01c67938ef307563c8c03882351d1a0f3c62180fb069101c60c58f69044501367798049004a3c8c17e8f2100620bfc00184bb1e4e3b741c4804d00e23cbc64287490e9a420c3bc86e5227e0c3491f85db019a3ccc75e80e106663cac796857b015501c633085bf2252138c24690c5004e08f42aa8902809b3c9c0b682410f5644a479740259e4e0b8479383730562009402682b702a9013601282a502da01c4158804d1e5e44f408d84a1083e025c7f386ca809b013413342b7888e3cca152c04d1dba00b401486db219e3c9c77983ab061505e60af86e8804b3ccc02680251e4201c40bc8f2f04cf3c9c133838b1db9099e79383250eea433c18541798cbe0ac4793849903fe0e0c1928775219e0ae425384ad096a3ca47968f1706020a940bc41ff8b7e07fc8404071809a0ac47938f3107523cd43ac86e504ce031c91f802d1db900961588f2705260c14038836d004a3cc41d48267877a1282012c2b105260c1c79380250c8e19647978387190a41b4186402585620a4c18384b9060a01c41b58031009a3c9c0058cfd056e05b427987ab00523cbc36d86e10b7e433c3bc8027070a37d415c83251e2e12b41c18f2d0d96182428785130816099c01291cb213d0e161b98f26856f0ac414983071e4e44f47978387190a1d243bc838c80e30ac414983070062) (ReplayFast.packedGroup 6 0x6a429a8045026e248c0f7822d01560182022c117035a02f412181a300660b0c23981a7035100ae13981170136090c1898431017a00cc181804506621014828802b0fce14e43878dff021d01161218117013610c405e853521e20d4c02240bd817a045c04d801301a502f603480c7007700946b880f4804b004c012803b01fe0d6a01dc277002603fc1e94025822e00cc2bb80130076445404d822904da0092039c07300c61392002cf69000a3902059c27904c502ae0b0822d025e0b0a038c0711fb239441708fd080e301c405982d71fd501c672c82d31cc1018e0c480ab091e13cc03880631f4d01c627784f1019201c435e806f017903261af80bd8922062424784ef09e613c401a80051c823e2c16b8f9b017a026c21887f3023902f62238fbe8157122c247834109de02ac88b80b6815713cc1a0848f0916123427784f1017a02ac19081f3010a03243ec8001068214740e2831d081a0a642ec8f9305d23922064c11b015713cc17b80ab013502f627982f70156026c0378117052209c40dd40ab8682123c2459116815336bc16d8dc08147111c05640018236000204bcef71c3e05bc77e4091a012408416a9018811b02347f1900105d239c2046c08d1fbe0bcc72b408d840602cc73440899e0e3c0c16a8f0480e7164c281403580c63e2c7d382e91c8100c60188fbe8027004c06d82430026026c03989270942025c09c8091069e1e7466f80350112012468d40358f3a0a7c01a8211011902462158091016e0bdc10e82810e761ce436a86d30b0e423403d4091885611542b080bd0b5e47ba039cd710066004c14087370dee03bc13780138486024401983030626004c1b78927036500b66b882088027090c04880a300e602dc0198303005a075415a80130239028e68d809100660c0c04d824306261a8c20b9051033600ac3f3870f1d55025e051811c812308f4121811300de0cc4189830320a21f8c39885db048240e4054821a80f7087417a865480ef01bc04d4069822e026a01ec155088e00f403482e105c6405a035c6a506a21024635883b094a047a034ce5f1fea0b947f9406180d60aec0bb4059825e002a014c7b70051014605d808704ba0b9a026c2c703a5012618d859f015900f67388e7705be397a016c31310960e8a015c0d9062500961ef8edf07810016012802b097600b4024832b007a1fac193832903c6001470a8e471c5e38740e5804d00a207e41098661075a392a028cc51189e0d74203835f07ee12841bb83ad1c9619843208241047d013670a8e471c5e072c0f1804d05e2315c10940058166014419484bb0fd60cac25586690b5606ac0b684fb22823e4c23a8ec51f223e3c7b08eff0a12072c08180050d260a347ca4051816601a4330805100e20d8431384a080a30ca41958c56807b00ac024832b005a12ec012800b05921094194803d01660144030805906a6315c038c42706cd01a61a9806880b30cac0f184bb0cd216ac0d5914112323b147c88f61039607e2028c02f06520cac25d812100b212ac33485ab035605b40c084fb22823e4c0f18f6108ea3b147c88f8f095e072c028850916aa1c8485786c50bae04d202cc32906560162034d1411f2d016662b8f970622437c1b3403d807a38ec247835300b213ea030c181089e453201ec3a7007a386a026ce47009a385201ec03d1c8901360f18e2f039601645aa403d871200f424183d70eee41f414e4049805a00ac005806300920bcc722804d0062313c24784bb0cd214041a3816d1c8e1c5c706804110560aba026c063091e00ac25d804c8093018c247802b09760124026c397009a00c4334820d0a02139c120815a809b315c3f68669068d0126005802d00c6123c01584bb004a01242ce81bf006219a427d82610d562c0c1398b1a80933544031848f044a010419f402d805612ec0128517091601e41128049009a13ec2cf858b005a0184031842502b9018e03182f3040638ea031ce3f01663e22030c14706d100b625d848b09f6162c2cf83a705e20e5c0a392c122f600b41cd831b0739013601580490cd200c2024c48b0976168407384c68057012401582e105a638ec187802b05c201241698e3b062200940058e45037e013402cc6691c99013617082d31c760c44706819d091e1c0472384ad009a417427d85031c9612f40b683a91c5e04cc02c817e805701240158e3c809b0d74130402b81663e1c012830f01663e1c18881bf0d7e3e94334844704c1009600581210c8e0094015816d03020124026806105c202cc7d18f631f0e12cc18887011d2a3e841878f9f0d7e120c09985090baa1c4c30886c080c3012417c86471c5e38f4725834b1c760c443808e0d1c8e01841878e4480c312d402c8121090604cc28487130e7e05a4308919c809b012417a864700160cd40268e2f1c7a391402c84b505a638ec1888e0d02fe04ca026c64709720b840598f87216a4472024c0491c7e0b847cc404985b20bcc71e40319c9a0bcc7d9402d8196039404d402b80560bcc1708f9909563e92015ce3d05b200aa012c647004a46f401682f301663e242558f96805b38ec101802b9c7e12ac72640258976191c005816d03020094717802b1c76080c01e84891c7e0cac70a802d09f6122c2468e451c9200c41948e468063048425780510a121c8439485d1235d00b62d58e4c8057)))) (q (q (ReplayFast.packedGroup 6 0x4861de84bb057a00ca062c10f1e3501d6056849502aa043c04580c70d6a01b495a80a91a7d0156087824d001e11bc03a87c922c201b415080ac8087043c04580c701ea040432381290492092c141865f0cca19a440580ad092a0c6c8e2806d0236182c15e8677004e010c102815b0a0e01540af806900fe03140e38121090e16f47e5855082c31f54936415f9d363ebc0678e48817b00cc05e841c818b3eb47e082d51f710016062800482bb05e4002415b84ea0012028c051000901ae035800482b306f40024143828600120a9c1cd0009053e0d78004829b057c002414ba1ca0012043c087000905260d88004824f049c00241478f9e001209ec61f000904e63228004826f1194002413585ce0012099c3eb000904be4088004825b222c002412b90120012094c8430009048e2b88004823f201c002411da22e001208dcc57000904666258004822f1fb400241138ff60012087c41f0009040e21080048203046c00240ff8d56001207ec6a5000903ee359800481eb046400240f186be0012077c35d0009038e1a8800481a71abc00240d18d520012063c449000902de2238004816b111400240a38882001204dc40b0009022e204800480ef01dc7c582ef1c8101de17282eb1c75008e0b6802280d301fc0bd82db05ca3e9a031c0050842102415481e680b73c4c77580d32021010e00283510086399c73a82d51cdd010e0028351008640141799014808700141a882e505b63ffa01fc00506a2102429d8706807b13ac002403586ae0012018c005014619aa016c61b000900968518004803700f4002401386c600160128069000a0d241388312800b0014016809b016a004c05b806900023f0c26a821d086e237401a4013803612f40028013004a00cc018815922be08f4002802d013602d4000807710aa022a019c50300c613ea018c01b03020014012802d013602d400d8013097a00046ee84fd1e16123c7268fa51f2e053411a8fce8037006c012c2430025006e016809b0086004c002802d013602d400d816d000239341aa8fb304ce00c200dc069005a026c0008437047a09f2009c069007e01a407f4005805a026c00d8005002600cc016809b0037006c0124023815a31ec7b44005805a01dc00286b70046016c016809b04aa00d6016809b000201dc01a405b818e008c0168077000a1adc04d804300d200041aa805b1f6610dc28181830349031e011802d00ee001435b809b00020d8402d8030806b09140454023805a01dc00286b7013600040114005805a01dc00286b9016e026c02180c7000200d412583a506aa39347d98fa502c604f416e915d0a3a0c1418d8fc8806b092c0168077000a1ae404d80430002038c124827c800b092c016809b06c200042fe8163006a038c26d8f6909ea034400240e380d2096413f822c806b00b404d83610086000463d80fd006903461798600818f00b404d8077006604aa034c02d00d100ae1728f9c8027004c0d6802b025100ce0cf80e2805b00cc063802d018e0474019802b01a100ce855826d18860444137803281d302b4245821881b73b340668fae81b30e8c210835d08921aac2b140c9a14e0b043a340c58ff60f941a890a30c8a04540a98143220a0a2c0ab4091812209fc0f8409182320e8a03ec2430d69011e197803b80760d44007c24300761fb401d8445000e003c02380a9232d014e7368e7305aa3992023c03b001e001c222807d001a032406d85ad003a465a007c03b0192014c1bd800f00e6036c2d6859f029e1e9c0cb82c7004e123c01a400f86f600ec222807d001a003c02380c900a60554056823d058e0ecc020824125ba02443e487a7018a03a435a80d90d0a0c8a074c4450d6203a40f5919881d30fd4003826b03ae08e412b81df0b4e0c8a048c37b015a4b74020871902aa0ccc07486b10b36163406581bf052a0114431809081d30554199837b015a4b7402083b3001a03a410f8f4301960c2403f40e980820b1c1bd80d90d6a0ab411940d98e320cec037869080fb00ec06c815f00fa3f1c164862b234201cc0aa407d847a00ec06c815f008e032403e86af0d62036c120820f03d240b413481b1040a01fc18480e58b0a026617282d51c7d01fe7218fa905e63ed203ec24301b200ec0af804700fa036c683805680fb011c06c83e707e60df4010803b02be0fd4322809500fa01fc0a58c5701ca032401d826b04821d3c04c8f690b360812072c26b0c8a021430382410e9e05c40b382810e6e1bdc08784eb08062b3a06cc75701ca0364073c109020e0082072c7ed0075036601d8445000e465a02bc5ad0069011e01d8047029208f4944840726460dd42128cb5225e015c40b8241215a02a2023d2890c7200ec1ba8757124a101c99180c9084a0d741948007076a08f465a912f008e443c18882410f72081403240c9823600ea037cf4101e100ee1218285019208f401d800100de022a064c24301b2249c06440db8482140a06cc03b00de02d401286b6819300ac06440d585e60b641018e4e81a700e400140c98d6e01bc08e40bd8a06018c82e40a9815202f46d982e518b502f617982d518c502a60548c5e8077026c01d8013086102ae12381f680c3149c0318502808b26b404d811904e2262a019c3ff07c200ae00981170486026c21880bd005606b40d1803305020b0c39d84730e56) (ReplayFast.packedGroup 6 0xc4004816d006e0084151800b0046073c7b48221238900de8de812f0cc500be017807e8043001c0b680090062038c04580150202198c0548087187600841918c39001e0b3482984a108c6046c0ab82ab0c46470c01b8089017100de0178fb48043040c018816d0012005433180070016010401b8f6901461c6404a8075004100de01880410012001c071816d002a198c0548087187604040059331040a0504129809505aa00840338c97094100c607180ad02da02c4004c009026a04cc08b80e3011605b40188323187200940aa91610ad212dc09b82a3024a01443f2403181c600c40718155020204cc071924f0082022c07a8015026a040c24784b704ca1f7c27f81250fc204dc043805121f24adc24f8380801304cc08b80e3011605b408481070012145c19180c50082008405d8057002a05440fe81550942123c13280b28017038c081808b02da012c02f8071003a002c063401d820e0194049801c801705b402584c900ee007c080800a803f04941508006801701dc0b68071009637741d284c9010e025c15082a3001601241bf8844801705b40258ddd00be113c3da83a50462002c0c6808f00f9002e0b6804b012e0af42508ddd01c600dc26480b100be01dc03782a3053e021c0458103089e1ed462183a5046201c411e824300fa002c00f8381032602ec85381d90d0a01140e1820701b61614327824e808b002c113804501b61614127864f071607ea022c04500b201a44e0401f81c6022c00f8185013e091c191409782da012c6ee83a50076025a03bc16d0096038c05880ac806f012c01b80ca80e3012c6ee805f01c6040c1478f4303a21e9a025c1330f7a04d2018c30500e100be04c8e4105b63e9a014c077019e191c265824904860e948e2800b1ed211f40188fbf1c9a3db4172802f0952012c014916a80ef132c03b8035015900c6332865f01a6033c12183a50492132c05b8031238a002c7b480d5013232f4057816681ab3d9c7de8fbb1dc23c1411782171541033e26584430055032e0628145004902261d68088815f03d406885a2803330ec00c90e2812f1fac09981db026901be081825300060a3c06a40678282025c1d68e751efa05bc7a94033897600ca02bc0f1015e052a024c06700dd0056024812d019e032c06c801506b2015c07a81590d9a038206cc01506b2015c07a815901c2022c24b815301b1038652e8153092e294a067c0cb01ea14dc52d40cb802a056413880f5002a0d641398a93152a0a0439b90371db6125c0f8405780ae02d608084a0811b03d44c8408184fe2642034c06904e627bc42589ca80d309c44ce401581de045c02b8015011a032c05687eb020203fc034808101f6028c0c58023066d028e9b28c7a810314e4089406980ae0054080808d0196028c05a84a10102039405480ad00d2125429281e5019e038417982db1f69033e067807f05aa3902040c057002a040404680cb014602d405480ad094203ec0348fa7092a14940f28081017103ee00a80e58b4e044a065c1170b3e044a046c01501161e6c09a858d022d005602b801502aa012408b80730195012607d8116802b015c045804902560052024c08b0202053c0248116802b03d40808057011614e404a809d0206051c0038015020e008402e80a900e60cf200ac11d020602f400a8cb280af043c09080570116001c226808d01ca010404a8d0708da006c164802081cb03bc007808b0f35023602b812101de1134045800f00761e6c38c810f023203bc080924f0082005c683926f067a05ac2cd84c31ed201fc072810480d301a42db405781de048404680b501de04840a380570159048608787af0efe0462082c9a304da269206dc0db1c9103860988e0e81ab38fc0ba8fa88197040c4238134818b022c071831c817b044c0438041055e116c22b8583070102e605c900505ca399a05cc2d505e639d2058c4bb01c6045c33480e1237a047203ac10706f24752015c02b00e9029e25b80328057029c170802a814f38f416f8e4280f3040c06340759f6a39041718f9a80b7016c7ff407180e2035403880751ca60b4472d407580e20b741748fd280df009c05381ec80d30ccc0654055821e08f402a8457091e0c140ae854701fe00ca02ac055077a12e412284fc80ab015407f815c80ab08f408780550972151a02ac10f076e05342c991a0809b022c08483f680871d6c019400f801e010c05c92b50087003c02180ad0152055408783170099010e007810f0b3e0462007c10f0116031c021800f0cd202f2007c1010086001c087808b018e03d405680a906361c7418a837b001e01541238677000a1ad202ac2c702a9003e056849502aa043c080800f0086001c054871d06f601b40e1824b00d214341024043a56a0584087808b018e145c334848b0fea06240928241048a01e415e92fd077a151c05882b303c21444082400f821e010c02a811f001e01bc05e8161057a151a037c10f00aa19b4056815500de02a438e837b00e901be0aa80ad0cda043c0b082a3058a091c3a387be801f043c04580c700aa19fc88585410086003c0b0806e80eb0b1c12340558086043c04580c70d6a03143378055048a01d40568155256a125403680a9076a1c1203ac48b0fe90156021810f0116031c35a80c50a2e015412080750916062403c812105660784135851107f1)) (q (ReplayFast.packedGroup 6 0x4071808b089a001402180190152003c056801b010e044c05f8719058e0ed41bd854f0156000c064801d0046014c2ef809104e601d2001c0110006016c01b8649004100de7748f11200600e401b401d85e6018c16d8ed48017009c0058035023e000413f8047048209fc13882771765002e0148011006a022c08b8019007e02fc04c80c50266046c15080890ae608cc00e80830172031c327800a807f00a4026831b022e006401a803f010201a4014803506360c1404580ad123e0146120809a807f004400780a5010a145c3ec800104e22f7401f8aba809b00d4026800f0225013666f8111022600a4059808b022e009402b801901420a8c038806502360b040738059070203ac04f809b20e208f4135404b80520af402a8030804f009c08b402d802203241a64027802200a4045827f004e00b407e85411c4e0314028854f089a02d417a806f006709c403f402d805200640138033000a068401685730286046c02680c104a100b601480270066006400281a1022200b402581350236017403e80ba809700a4002808b00ae038c0398233015202ba016c02901c6024c03980a9015a0aa403b40278052038c019808b0222009c00c804b005a003c3e280f700ce014434a80b6805b00a40138019016a09c4016404b813a0a8c012404581f20a7c040402d800200b455d804500be030a022c01117ba00fe4258245170d00b6008800101c6061c0a9802d04f609dc59e905f174d009e0148541018a0a8c022803f1c4e03f413f800101c600cc013806d057a05440188055009501b605a804704e200445ef827710962ecc11d8b88808f09c455e40278052022c2a08051012a03141518045007e389c13481330236011c15f82c1011a009c073806d0322126a066c403021a406c1ca40a7802a029c09a409181222f7a008c0f5019a09c400840cd80520004504801104820592019c66f0cda0062014c1170cd200a200ac01500650136081804c8087005402140a7802a029a005c0db0015032e080814e81930bdc00540c7849e002a061c10301ad02fe0808148817b00540b9404f8202013a05dc103027502e62c2800a816f040424f40b3802a0452052c101014902c60818236815f040c41140a38202005494a40a1802a441200bc101002d027e08092b68137040c69f4099820234ea04bcc470015024e08081030ed1023e629800a811b005487c4089802a4502041c103214d01fe00a8bf680eb00546114071802a150a031c0cd0015018600a8a8c809300545474041802a292a017c01514b1008e00a80de803b005408082008033005435a4011803a0064008811701fa14da00ec1030022038c09340118022006652d801900ea297a00cc6930002280c120930a802309fc045800101c6045c13b801100c603441208ab880232ebc09b8bb280170404011808b0092038c09b801d023e03d4140873704e21cd2002c00b002a022c0718137000a04d40538154800b040400a80e3023e022c09b8033015a02a418d902d00b2004400c837b058e237c33b80048017040400a80e30cde03140899189008202a400d8059017a050c1be82c90016020c100802e803b0054081808b0092038c09b801d0f3a031408985970722018403b401d802a040c08b808b0092038c09b8071011201fc050833d041a007411940898552122c056407f802a040c038808b0092038c09b811700fe0cf410682331046329c65482d5194901fe081801500e2012404580e3026e022403f806180c202a203fc103009201c4045866f00b20c54411806500ba01fa044c1030636020402c882300ee08cc68180bf187604d2040c3f5213101de081810101c6016441181430c7501c601180f504e2040402480e3023e07d2037c103020219b4071808b00de0c540ee814e80df00546d781c90af615fc6e480a71b8101ae0618116809303d402440478206038c045833d067203240be40238202008c03789e0804701c40238101002a040c038812313ba19bc0e1828901c601ac4ea8077043a018417a8dc11046021c011807f00ba02b415481b880ff414c03ecc3b239101de080806b00ee2752035c10100e2048c4ee806b0522054c144407780e201ac0c3829080eb034408b4071820202340808277139901be08080f5010101b604d810a80d30054074406781161342032c0e304b50046151801080c7005403e405f806a06d200cc3b30031016604583e480af038c61c405181c60c8a025c09b0d9d0126080804904fe09c44f040498202264413989a0808b15043ce40379ff602dc80b4031806a4ad2016c497156100a6121824b002a00a408b800101ea02bc48d402981a204f40fe80291f85008e07181548023004400682ab260500867fe82e51cc9002e02081b68013022c016400182da040c0718009006200dc000800d00ba0b0408d8021003e0404005802e803f1254036400b8062045c00480010596007c02e811b05820b240b68103006e002c071808b06464cc469980bd00c644ea010c0e30206116c157801d8152208a000c16d02060024018808b00420afc15082a3002a007400081fd040a008c23487470332429c81480dc8047009c33b856a803b00c40b68103001200dc01082a1057e045c00f80e3003a021c022837f004e002c00a82a31ed2008c8e289291c4e19dc42782490d69011608180e3003a) (q (ReplayFast.packedGroup 4 0x3400383a70c26002c52f82810e6e1bdc004801900d607c4940823d1481003607180030022003c0068007089a07c4025828723e628cc14983710bbe03cc066400f801a038c01480110006022c05a800700f2006403581f1109628cc0018001048a280a006c00d0a8a003c139800305021cdc37b803d01c604d408d8a95000e024c160804f00d61f140f880b1012e286a007c029000600342a282730b460a0439b86f7002e2a0401d8117006a0064226800f02c206540f8813f00290036140800304e6003454080178052000c00880490e721b4c39b86f700f6002400c806b03e2025c1e28a1b08e21f5a006c00300921cdc37b800d0682032422681f1009600569408a40801b004400180490e761b542c384cb00620872003c0070022000c07a801503e20be4016802f001a004400180f5002a07c417c802d005e047c030826d1dbe010411e8022802b004400180f5089a02d417a802d005e005408f806101da334a00ac003005e003613980488017000c008802904be16c2003c029014d001622680048007009c0058029022e000c003800d026a01cc051802a801b00440148003016a001c13f82f50116032c071801500ba00b416680bd023e00ca003c08b0196038c099811b20a6003400b80250272023c057801e800700a40088117000e) (ReplayFast.packedGroup 2 0xf50022000c00280b50016038c000811f0012282c00381f11096091451f4007800600a407180070002002c08f8005016a0024505808b008a1e7414f92b90026247c04080508013004400180e3000e061c0a981f0800b002c002800907c6328a005c0e3001a001c005926b0169002e01480110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33240 : (runProg 6 (evenMask 217) (s33240,get4 s33240 0) p33240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h64 h76 h80 h92 h96 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s33240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4006 u96 96),(R (R Z7802 u64 64) u108 108),(R u1 Z3 1)⟩,⟨(R Z1251 u96 96),Z4903,(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R u45 Z2335 45),Z5770,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2992,Z6696,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z232 65),Z4358,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),Z5302,(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R Z6054 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3196,(R (R Z6883 u64 64) u68 68),Z3196,Z3196⟩⟩,⟨⟨(R Z536 u12 12),(R Z4535 u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1856,(R Z5460 u96 96),Z1856,Z1856⟩,⟨Z2678,Z6362,Z2678,Z2678⟩,⟨Z3422,(R (R Z7334 u24 24) u75 75),Z3422,Z3422⟩⟩,⟨⟨(R u92 Z1024 92),Z4724,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2133,(R Z5603 u96 96),Z2133,Z2133⟩,⟨(R Z2861 u64 64),Z6552,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3739,Z7625,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4210 u96 96),Z7834,(R u65 Z29 65)⟩,⟨(R u92 Z1335 92),(R Z5224 u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5847,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3028,(R (R Z6794 u24 24) u68 68),Z3028,Z3028⟩⟩,⟨⟨Z300,Z4407,Z300,Z300⟩,⟨(R u102 Z1750 102),Z5340,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2575,(R Z6124 u24 24),Z2575,Z2575⟩,⟨Z3291,(R Z7015 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4566,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z5510 u96 96),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R Z2757 u38 38),(R Z6400 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3500,(R Z7502 u24 24),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z1119 u21 21) u24 24) u30 30),Z4783,(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨(R (R Z2186 u74 74) u108 108),Z5651,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2878,Z6584,Z2878,Z2878⟩,⟨Z3794,(R Z7656 u24 24),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4243,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5246,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u80 Z2471 80),(R (R Z5964 u68 68) u74 74),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3049,(R (R (R Z6822 u24 24) u68 68) u108 108),Z3049,Z3049⟩⟩,⟨⟨(R u103 Z345 103),Z4450,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u103 Z1798 103),Z5376,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),(R Z6184 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3318,(R Z7094 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z927,Z4652,Z927,Z927⟩,⟨Z2030,(R Z5537 u96 96),Z2030,Z2030⟩,⟨(R u102 Z2780 102),Z6440,(R u102 Z2780 102),(R u102 Z2780 102)⟩,⟨Z3620,Z7541,Z3620,Z3620⟩⟩,⟨⟨Z1145,(R Z4827 u96 96),Z1145,Z1145⟩,⟨Z2243,Z5700,Z2243,Z2243⟩,⟨(R u113 Z2927 113),(R Z6630 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3829,(R Z7674 u24 24),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4298,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1498 93),Z5270,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),(R (R Z6004 u68 68) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u92 Z3087 92),(R (R Z6856 u68 68) u108 108),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z395,Z4503,Z395,Z395⟩,⟨Z1827,Z5421,Z1827,Z1827⟩,⟨Z2652,(R Z6244 u75 75),Z2652,Z2652⟩,⟨Z3355,(R (R (R Z7231 u24 24) u74 74) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z979,Z4684,Z979,Z979⟩,⟨(R u103 Z2066 103),Z5575,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u103 Z2821 103),(R Z6478 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3661,(R Z7568 u24 24),Z3661,Z3661⟩⟩,⟨⟨(R Z1198 u95 95),(R Z4858 u96 96),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u45 Z2302 45),(R Z5738 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2965,Z6662,Z2965,Z2965⟩,⟨Z3875,(R Z7748 u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4024,Z7809,(R u1 Z12 1)⟩,⟨(R u93 Z1286 93),Z5205,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5779,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z2996,(R Z6712 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R u14 Z255 14),Z4372,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5306,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6070,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3205,(R (R Z6920 u24 24) u75 75),Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4542 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5466,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),Z6372,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3452,(R (R Z7341 u24 24) u75 75),Z3452,Z3452⟩⟩,⟨⟨(R u92 Z1033 92),Z4732,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2151,(R Z5607 u96 96),Z2151,Z2151⟩,⟨(R (R Z2866 u24 24) u64 64),Z6560,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3759,(R Z7644 u24 24),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,Z4216,Z7844,Z35⟩,⟨(R Z1358 u74 74),Z5230,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2421 109),Z5856,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3033,(R (R Z6799 u68 68) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R Z323 u39 39),Z4418,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u102 Z1755 102),Z5350,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2579 49),Z6146,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3296,(R (R Z7037 u74 74) u75 75),Z3296,Z3296⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4575,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2009 103),Z5517,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u102 Z2768 102),Z6412,(R u102 Z2768 102),(R u102 Z2768 102)⟩,⟨Z3506,(R Z7506 u24 24),Z3506,Z3506⟩⟩,⟨⟨Z1131,Z4796,Z1131,Z1131⟩,⟨Z2197,(R Z5657 u96 96),Z2197,Z2197⟩,⟨Z2882,Z6596,Z2882,Z2882⟩,⟨Z3810,(R Z7661 u24 24),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4248,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5253,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R Z2482 u108 108),(R Z5976 u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3054,(R (R Z6826 u24 24) u68 68),Z3054,Z3054⟩⟩,⟨⟨Z354,Z4462,Z354,Z354⟩,⟨(R u103 Z1809 103),Z5380,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),(R Z6200 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3323,(R (R Z7111 u24 24) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z933,Z4663,Z933,Z933⟩,⟨Z2050,(R Z5541 u96 96),Z2050,Z2050⟩,⟨Z2796,(R Z6454 u24 24),Z2796,Z2796⟩,⟨Z3637,(R Z7545 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u31 Z1165 31),Z4836,(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨Z2248,(R Z5711 u96 96),Z2248,Z2248⟩,⟨Z2942,(R Z6638 u108 108),Z2942,Z2942⟩,⟨Z3849,(R (R Z7681 u24 24) u64 64),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z153,Z4310,Z153,Z153⟩,⟨(R u93 Z1535 93),Z5274,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R Z6012 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u92 Z3096 92),(R (R Z6862 u64 64) u68 68),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u1 Z408 1),Z4510,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1831,Z5428,Z1831,Z1831⟩,⟨Z2662,(R (R Z6266 u75 75) u108 108),Z2662,Z2662⟩,⟨Z3375,(R Z7266 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z986,Z4691,Z986,Z986⟩,⟨(R u102 Z2072 102),Z5579,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2828,(R Z6486 u24 24),Z2828,Z2828⟩,⟨Z3708,(R Z7572 u24 24),Z3708,Z3708⟩⟩,⟨⟨Z1230,Z4884,Z1230,Z1230⟩,⟨(R u109 Z2316 109),(R Z5742 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2975,(R Z6670 u64 64),Z2975,Z2975⟩,⟨Z3879,(R Z7767 u64 64),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4048,Z7815,(R u65 Z21 65)⟩,⟨(R u93 Z1299 93),(R Z5211 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5784,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3003,(R Z6729 u68 68),Z3003,Z3003⟩⟩,⟨⟨Z276,(R Z4379 u96 96),Z276,Z276⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6086,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3209,(R Z6959 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z724,(R Z4548 u96 96),Z724,Z724⟩,⟨(R u102 Z1963 102),Z5489,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2714 113),Z6382,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3458,(R Z7371 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4773 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2158,Z5634,Z2158,Z2158⟩,⟨Z2870,(R Z6568 u64 64),Z2870,Z2870⟩,⟨Z3763,(R Z7648 u24 24),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4231,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1388 92),Z5234,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2435,Z5866,Z2435,Z2435⟩,⟨Z3041,(R Z6810 u68 68),Z3041,Z3041⟩⟩,⟨⟨Z334,(R Z4426 u96 96),Z334,Z334⟩,⟨Z1765,(R Z5366 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6154,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3304,(R Z7059 u75 75),Z3304,Z3304⟩⟩,⟨⟨Z904,Z4580,Z904,Z904⟩,⟨(R u103 Z2021 103),(R Z5521 u96 96),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u102 Z2772 102),(R Z6424 u108 108),(R u102 Z2772 102),(R u102 Z2772 102)⟩,⟨Z3566,(R Z7510 u24 24),Z3566,Z3566⟩⟩,⟨⟨Z1135,Z4814,Z1135,Z1135⟩,⟨Z2210,(R Z5661 u96 96),Z2210,Z2210⟩,⟨Z2886,(R Z6604 u108 108),Z2886,Z2886⟩,⟨Z3816,(R Z7665 u24 24),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4254,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1486 93),(R Z5258 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2494 49),(R (R Z5984 u24 24) u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6840 u68 68),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4470 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1819,Z5405,Z1819,Z1819⟩,⟨Z2644,(R Z6216 u74 74),Z2644,Z2644⟩,⟨Z3331,(R Z7145 u108 108),Z3331,Z3331⟩⟩,⟨⟨Z955,Z4670,Z955,Z955⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5567,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R Z2810 u39 39),(R Z6462 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3644,Z7554,Z3644,Z3644⟩⟩,⟨⟨Z1180,Z4848,Z1180,Z1180⟩,⟨Z2256,(R Z5715 u96 96),Z2256,Z2256⟩,⟨Z2950,(R Z6646 u108 108),Z2950,Z2950⟩,⟨Z3857,Z7733,Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z164,Z4318,Z164,Z164⟩,⟨(R u31 (R u29 Z1556 29) 31),Z5293,(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R u113 Z2519 113),(R Z6022 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4516 u96 96),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1835,Z5437,Z1835,Z1835⟩,⟨Z2669,(R Z6276 u75 75),Z2669,Z2669⟩,⟨Z3393,(R Z7285 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z993,Z4700,Z993,Z993⟩,⟨Z2083,Z5583,Z2083,Z2083⟩,⟨(R u103 Z2832 103),Z6534,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3718,(R Z7604 u64 64),Z3718,Z3718⟩⟩,⟨⟨Z1237,Z4890,Z1237,Z1237⟩,⟨(R u109 Z2321 109),(R Z5746 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2983,Z6680,Z2983,Z2983⟩,⟨Z3950,(R Z7776 u108 108),Z3950,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4202,(R Z7824 u108 108),(R u65 Z25 65)⟩,⟨(R (R (R Z1328 u25 25) u28 28) u30 30),Z5219,(R (R (R Z1328 u25 25) u28 28) u30 30),(R (R (R Z1328 u25 25) u28 28) u30 30)⟩,⟨(R u45 Z2386 45),Z5843,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3012,(R (R Z6751 u68 68) u74 74),Z3012,Z3012⟩⟩,⟨⟨(R u102 Z286 102),Z4395,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1735 u38 38),Z5317,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2556 113),Z6114,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3259 u95 95),(R (R Z6975 u24 24) u108 108),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4561,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u102 Z1968 102),Z5503,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2736,Z6392,Z2736,Z2736⟩,⟨Z3493,Z7493,Z3493,Z3493⟩⟩,⟨⟨Z1091,Z4779,Z1091,Z1091⟩,⟨Z2179,Z5643,Z2179,Z2179⟩,⟨Z2874,(R Z6576 u108 108),Z2874,Z2874⟩,⟨Z3769,(R Z7652 u24 24),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4236,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1412 u75 75) u95 95),Z5241,(R (R Z1412 u75 75) u95 95),(R (R Z1412 u75 75) u95 95)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5954 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3045,(R (R Z6817 u64 64) u68 68),Z3045,Z3045⟩⟩,⟨⟨(R u103 Z341 103),Z4442,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1789,(R Z5370 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z6164,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3314 u96 96),(R Z7064 u75 75),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z920,Z4588,Z920,Z920⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5531,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u102 Z2776 102),Z6432,(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3616,Z7531,Z3616,Z3616⟩⟩,⟨⟨Z1140,Z4821,Z1140,Z1140⟩,⟨(R (R Z2237 u75 75) u108 108),Z5688,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2890,Z6612,Z2890,Z2890⟩,⟨Z3823,(R (R Z7669 u24 24) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4275,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1494 93),(R Z5264 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R Z5996 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3080,(R Z6848 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u80 Z387 80),Z4490,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1823,Z5412,Z1823,Z1823⟩,⟨Z2648,(R Z6226 u74 74),Z2648,Z2648⟩,⟨Z3339,(R Z7162 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z967,Z4676,Z967,Z967⟩,⟨(R u103 Z2062 103),Z5571,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2817,(R Z6470 u24 24),Z2817,Z2817⟩,⟨Z3651,(R Z7560 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z1187,(R Z4854 u96 96),Z1187,Z1187⟩,⟨(R Z2266 u12 12),(R Z5734 u96 96),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2958,Z6654,Z2958,Z2958⟩,⟨Z3866,(R Z7741 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z194,Z4344,Z194,Z194⟩,⟨(R u31 (R u29 Z1566 29) 31),Z5297,(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R u49 Z2524 49),Z6030,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),(R Z6876 u68 68),(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z525,(R Z4530 u96 96),Z525,Z525⟩,⟨Z1839,(R Z5454 u96 96),Z1839,Z1839⟩,⟨Z2674,Z6350,Z2674,Z2674⟩,⟨Z3399,(R Z7323 u75 75),Z3399,Z3399⟩⟩,⟨⟨Z1016,Z4708,Z1016,Z1016⟩,⟨(R u109 Z2116 109),Z5593,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,(R Z6542 u108 108),Z2841,Z2841⟩,⟨Z3729,(R (R Z7617 u64 64) u108 108),Z3729,Z3729⟩⟩,⟨⟨Z1246,Z4897,Z1246,Z1246⟩,⟨Z2329,(R Z5750 u96 96),Z2329,Z2329⟩,⟨Z2988,(R Z6688 u64 64),Z2988,Z2988⟩,⟨Z3986,(R Z7795 u64 64),Z3986,Z3986⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4007 u96 96),Z7805,(R u1 Z5 1)⟩,⟨(R Z1252 u96 96),(R Z5197 u96 96),(R Z1252 u96 96),(R Z1252 u96 96)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5771,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z2993,(R Z6700 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R Z244 u101 101),Z4364,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1659,Z5303,Z1659,Z1659⟩,⟨(R u49 Z2529 49),(R Z6056 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3197,(R Z6889 u24 24),Z3197,Z3197⟩⟩,⟨⟨(R Z537 u12 12),(R Z4536 u96 96),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1865 u108 108),(R Z5461 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2679,Z6366,Z2679,Z2679⟩,⟨Z3427,(R (R Z7335 u24 24) u75 75),Z3427,Z3427⟩⟩,⟨⟨(R u92 Z1026 92),Z4726,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2136,(R Z5604 u96 96),Z2136,Z2136⟩,⟨(R (R Z2862 u24 24) u64 64),Z6554,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3741,(R Z7631 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4211 u96 96),Z7835,(R u65 Z30 65)⟩,⟨(R u92 Z1344 92),Z5225,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2411 109),Z5849,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3030,(R Z6796 u68 68),Z3030,Z3030⟩⟩,⟨⟨Z306,Z4411,Z306,Z306⟩,⟨(R u102 Z1751 102),(R Z5341 u96 96),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2576 49),Z6130,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3292,(R Z7026 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4568,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5514,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2762,(R Z6402 u24 24),Z2762,Z2762⟩,⟨Z3501,(R Z7503 u24 24),Z3501,Z3501⟩⟩,⟨⟨Z1122,Z4787,Z1122,Z1122⟩,⟨(R Z2187 u74 74),Z5652,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2879,Z6586,Z2879,Z2879⟩,⟨Z3795,(R Z7658 u24 24),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4244,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R Z5247 u96 96),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u80 Z2476 80),(R (R Z5966 u68 68) u75 75),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3050,(R (R Z6823 u24 24) u68 68),Z3050,Z3050⟩⟩,⟨⟨(R u103 Z346 103),Z4452,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1799,Z5377,Z1799,Z1799⟩,⟨(R u113 Z2614 113),(R (R Z6186 u24 24) u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3319,(R Z7106 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z930,Z4654,Z930,Z930⟩,⟨Z2047,(R Z5538 u96 96),Z2047,Z2047⟩,⟨Z2782,Z6444,Z2782,Z2782⟩,⟨Z3632,Z7542,Z3632,Z3632⟩⟩,⟨⟨Z1146,Z4831,Z1146,Z1146⟩,⟨Z2244,Z5701,Z2244,Z2244⟩,⟨(R u113 Z2933 113),(R Z6632 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3830,(R (R Z7677 u24 24) u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z147,Z4299,Z147,Z147⟩,⟨(R (R u93 Z1499 93) u95 95),Z5271,(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,⟨(R u113 Z2512 113),(R Z6006 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3089,(R Z6857 u68 68),Z3089,Z3089⟩⟩,⟨⟨(R u80 Z399 80),Z4506,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1828,Z5424,Z1828,Z1828⟩,⟨Z2653,(R (R Z6246 u24 24) u75 75),Z2653,Z2653⟩,⟨Z3357,(R (R Z7232 u24 24) u74 74),Z3357,Z3357⟩⟩,⟨⟨Z983,Z4686,Z983,Z983⟩,⟨(R u102 Z2067 102),Z5576,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2822,(R Z6480 u24 24),Z2822,Z2822⟩,⟨Z3665,(R Z7569 u24 24),Z3665,Z3665⟩⟩,⟨⟨(R Z1199 u95 95),Z4861,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z5739 u96 96),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2967,Z6664,Z2967,Z2967⟩,⟨Z3876,(R (R Z7753 u64 64) u108 108),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4030,Z7810,(R u1 Z18 1)⟩,⟨(R u93 Z1287 93),Z5206,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2358 109),Z5780,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2997,(R (R Z6715 u68 68) u75 75),Z2997,Z2997⟩⟩,⟨⟨(R u14 Z258 14),Z4374,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5307,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6074 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3206,(R Z6947 u24 24),Z3206,Z3206⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z4543 u96 96),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5471,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2687 49),(R Z6374 u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3454,(R (R (R Z7342 u24 24) u64 64) u75 75),Z3454,Z3454⟩⟩,⟨⟨(R Z1038 u68 68),Z4769,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z2152,Z5612,Z2152,Z2152⟩,⟨Z2867,Z6562,Z2867,Z2867⟩,⟨Z3760,(R (R Z7645 u24 24) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4226,(R Z7845 u64 64),(R u1 Z36 1)⟩,⟨Z1360,Z5231,Z1360,Z1360⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5859,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3035,(R Z6803 u68 68),Z3035,Z3035⟩⟩,⟨⟨(R u103 Z330 103),Z4419,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u102 Z1756 102),(R Z5352 u96 96),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2586 49),Z6148,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3298,(R Z7055 u75 75),Z3298,Z3298⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4576,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2010 103),Z5518,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2769,Z6416,Z2769,Z2769⟩,⟨Z3512,(R Z7507 u24 24),Z3512,Z3512⟩⟩,⟨⟨Z1132,Z4798,Z1132,Z1132⟩,⟨Z2198,(R Z5658 u96 96),Z2198,Z2198⟩,⟨Z2883,(R Z6598 u64 64),Z2883,Z2883⟩,⟨Z3811,(R Z7662 u24 24),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4250,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 (R u76 Z1459 76) 92),Z5254,(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u49 Z2490 49),(R Z5978 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3055,(R (R Z6827 u24 24) u68 68),Z3055,Z3055⟩⟩,⟨⟨Z357,Z4464,Z357,Z357⟩,⟨(R u103 Z1810 103),Z5381,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2628,(R (R Z6206 u74 74) u108 108),Z2628,Z2628⟩,⟨Z3326,(R Z7112 u24 24),Z3326,Z3326⟩⟩,⟨⟨Z934,Z4664,Z934,Z934⟩,⟨(R (R Z2051 u38 38) u39 39),Z5546,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2802,(R Z6456 u24 24),Z2802,Z2802⟩,⟨Z3639,(R Z7546 u108 108),Z3639,Z3639⟩⟩,⟨⟨Z1167,Z4837,Z1167,Z1167⟩,⟨Z2250,(R Z5712 u96 96),Z2250,Z2250⟩,⟨Z2946,(R Z6640 u108 108),Z2946,Z2946⟩,⟨Z3854,(R Z7683 u24 24),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z160,Z4311,Z160,Z160⟩,⟨(R (R Z1552 u78 78) u96 96),Z5275,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2516 113),(R Z6014 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3099 u108 108),(R (R Z6863 u68 68) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4511,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1832,Z5429,Z1832,Z1832⟩,⟨Z2665,(R Z6270 u75 75),Z2665,Z2665⟩,⟨Z3382,(R Z7270 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z988,Z4692,Z988,Z988⟩,⟨Z2073,Z5580,Z2073,Z2073⟩,⟨(R u103 Z2829 103),(R Z6488 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3710,(R Z7575 u24 24),Z3710,Z3710⟩⟩,⟨⟨Z1231,Z4886,Z1231,Z1231⟩,⟨(R u109 Z2317 109),(R Z5743 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2976,(R Z6672 u64 64),Z2976,Z2976⟩,⟨Z3881,(R Z7769 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4190,(R Z7816 u64 64),(R u65 Z22 65)⟩,⟨Z1304,Z5212,Z1304,Z1304⟩,⟨Z2382,Z5787,Z2382,Z2382⟩,⟨Z3005,(R (R Z6730 u64 64) u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u102 Z277 102),Z4382,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1712,Z5311,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6090,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3211,(R Z6970 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u31 Z741 31),(R Z4549 u96 96),(R u31 Z741 31),(R u31 Z741 31)⟩,⟨(R u102 Z1965 102),Z5491,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2720 113),Z6384,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3488,(R Z7375 u75 75),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1082 93),Z4774,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2159,Z5635,Z2159,Z2159⟩,⟨Z2871,Z6570,Z2871,Z2871⟩,⟨Z3764,(R Z7649 u24 24),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4232,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1390 92),(R Z5236 u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R Z2456 u64 64),Z5867,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3042,(R (R Z6811 u68 68) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u103 Z335 103),(R Z4427 u96 96),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1786 u39 39),(R Z5367 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2590 49),Z6156,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3307,(R Z7060 u75 75),Z3307,Z3307⟩⟩,⟨⟨Z906,Z4583,Z906,Z906⟩,⟨(R u103 Z2022 103),Z5526,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2773,Z6426,Z2773,Z2773⟩,⟨Z3613,(R (R Z7511 u24 24) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z1136,(R Z4815 u96 96),Z1136,Z1136⟩,⟨Z2229,(R Z5662 u96 96),Z2229,Z2229⟩,⟨Z2887,Z6606,Z2887,Z2887⟩,⟨Z3818,(R (R Z7666 u24 24) u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4258,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1487 93),(R Z5261 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2502 49),(R Z5990 u68 68),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6841 u68 68) u108 108),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4471 u96 96),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1820,Z5408,Z1820,Z1820⟩,⟨Z2645,(R Z6218 u74 74),Z2645,Z2645⟩,⟨Z3333,(R Z7151 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z959,Z4671,Z959,Z959⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5568,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R Z2813 u39 39),(R Z6464 u24 24),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3645,Z7555,Z3645,Z3645⟩⟩,⟨⟨Z1181,(R Z4849 u96 96),Z1181,Z1181⟩,⟨Z2259,(R Z5716 u96 96),Z2259,Z2259⟩,⟨Z2952,(R Z6648 u108 108),Z2952,Z2952⟩,⟨Z3860,(R Z7734 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4322,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u31 (R u29 Z1557 29) 31),Z5294,(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨(R u113 Z2521 113),(R Z6024 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6871 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4526 u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1836,Z5442,Z1836,Z1836⟩,⟨Z2670,(R Z6282 u75 75),Z2670,Z2670⟩,⟨Z3394,(R (R Z7308 u24 24) u75 75),Z3394,Z3394⟩⟩,⟨⟨Z999,Z4702,Z999,Z999⟩,⟨(R u45 Z2084 45),Z5584,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2833 103),Z6536,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3721,Z7606,Z3721,Z3721⟩⟩,⟨⟨Z1239,Z4894,Z1239,Z1239⟩,⟨(R u109 Z2323 109),(R Z5747 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2984,Z6682,Z2984,Z2984⟩,⟨Z3982,(R (R Z7781 u64 64) u108 108),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4203,(R Z7825 u108 108),(R u65 Z26 65)⟩,⟨(R (R (R Z1329 u25 25) u28 28) u30 30),Z5221,(R (R (R Z1329 u25 25) u28 28) u30 30),(R (R (R Z1329 u25 25) u28 28) u30 30)⟩,⟨(R u45 Z2395 45),Z5844,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3018,(R (R (R Z6752 u24 24) u68 68) u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z289 102),Z4399,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1736,(R Z5329 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6118,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3260 u95 95),(R Z6979 u24 24),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4562,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u102 Z1969 102),Z5507,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2745,Z6394,Z2745,Z2745⟩,⟨Z3495,(R Z7494 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z1095,Z4780,Z1095,Z1095⟩,⟨(R Z2183 u108 108),Z5644,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2875,Z6578,Z2875,Z2875⟩,⟨Z3773,(R (R Z7653 u24 24) u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4239,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1441 92),Z5242,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5958 u68 68),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3046,(R (R Z6819 u24 24) u68 68),Z3046,Z3046⟩⟩,⟨⟨(R u103 Z342 103),Z4444,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1791 u39 39),(R Z5371 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z6170 u74 74) u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3315 u96 96),(R Z7066 u75 75),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z921,Z4649,Z921,Z921⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z5532 u96 96),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u102 Z2777 102),Z6434,(R u102 Z2777 102),(R u102 Z2777 102)⟩,⟨Z3617,(R Z7538 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z1142,Z4823,Z1142,Z1142⟩,⟨(R (R Z2238 u75 75) u108 108),Z5693,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2893,Z6620,Z2893,Z2893⟩,⟨Z3824,(R (R Z7670 u24 24) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4288,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1495 93),(R Z5265 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z5998 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u92 Z3082 92),(R (R Z6849 u68 68) u108 108),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u80 Z388 80),Z4491,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1824,Z5415,Z1824,Z1824⟩,⟨Z2649,(R (R Z6232 u64 64) u74 74),Z2649,Z2649⟩,⟨Z3351,Z7165,Z3351,Z3351⟩⟩,⟨⟨Z968,Z4680,Z968,Z968⟩,⟨(R u103 Z2063 103),Z5572,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2818,(R Z6472 u24 24),Z2818,Z2818⟩,⟨Z3653,(R Z7563 u64 64),Z3653,Z3653⟩⟩,⟨⟨Z1193,(R Z4855 u96 96),Z1193,Z1193⟩,⟨(R Z2267 u12 12),(R Z5735 u96 96),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2959,Z6656,Z2959,Z2959⟩,⟨Z3868,Z7742,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4346,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u31 (R u29 Z1567 29) 31),Z5299,(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨(R u49 Z2525 49),(R Z6034 u74 74),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R Z6877 u64 64) u68 68),(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z531,(R Z4531 u96 96),Z531,Z531⟩,⟨Z1845,(R Z5457 u96 96),Z1845,Z1845⟩,⟨Z2675,Z6352,Z2675,Z2675⟩,⟨Z3412,(R Z7324 u75 75),Z3412,Z3412⟩⟩,⟨⟨(R u92 Z1017 92),Z4710,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 Z2121 109),(R Z5598 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,(R Z6544 u108 108),Z2843,Z2843⟩,⟨Z3732,Z7620,Z3732,Z3732⟩⟩,⟨⟨(R Z1248 u96 96),Z4898,(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨(R u45 Z2330 45),(R Z5751 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2989,Z6690,Z2989,Z2989⟩,⟨Z3990,(R Z7797 u108 108),Z3990,Z3990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4011,Z7806,(R u1 Z8 1)⟩,⟨(R Z1253 u96 96),Z5198,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5772,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z2994,Z6704,Z2994,Z2994⟩⟩,⟨⟨Z247,Z4366,Z247,Z247⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5304,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6062,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3199,(R Z6900 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4538 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5462 u96 96),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2680,Z6368,Z2680,Z2680⟩,⟨Z3430,(R (R (R Z7336 u24 24) u75 75) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z1028,Z4727,Z1028,Z1028⟩,⟨Z2144,(R Z5605 u96 96),Z2144,Z2144⟩,⟨(R (R Z2864 u24 24) u64 64),Z6556,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3756,(R Z7632 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4214,(R Z7839 u64 64),(R u65 Z31 65)⟩,⟨(R u92 Z1346 92),Z5228,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5851,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3031,(R Z6797 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z308,Z4415,Z308,Z308⟩,⟨Z1753,Z5345,Z1753,Z1753⟩,⟨(R u49 Z2577 49),Z6138,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3293,Z7029,Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4570,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5515,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u102 Z2763 102),(R Z6404 u24 24),(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨Z3503,(R Z7504 u24 24),Z3503,Z3503⟩⟩,⟨⟨Z1124,(R Z4788 u96 96),Z1124,Z1124⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5653 u96 96),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2880,Z6588,Z2880,Z2880⟩,⟨Z3799,(R (R Z7659 u24 24) u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,Z4246,Z88,Z88⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5248,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u80 Z2477 80),(R (R Z5968 u68 68) u75 75),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3051,(R (R Z6824 u24 24) u68 68),Z3051,Z3051⟩⟩,⟨⟨Z347,Z4458,Z347,Z347⟩,⟨Z1800,Z5378,Z1800,Z1800⟩,⟨(R u113 Z2615 113),(R (R Z6188 u24 24) u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3320,(R Z7108 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z931,Z4656,Z931,Z931⟩,⟨Z2048,(R Z5539 u96 96),Z2048,Z2048⟩,⟨Z2787,(R Z6446 u64 64),Z2787,Z2787⟩,⟨Z3633,Z7543,Z3633,Z3633⟩⟩,⟨⟨Z1147,Z4833,Z1147,Z1147⟩,⟨Z2245,Z5704,Z2245,Z2245⟩,⟨(R u113 Z2934 113),(R Z6634 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3847,(R Z7678 u24 24),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z148,Z4303,Z148,Z148⟩,⟨(R u93 Z1531 93),Z5272,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),(R Z6008 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u92 Z3091 92),(R Z6860 u68 68),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R Z402 u68 68),Z4507,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1829,Z5425,Z1829,Z1829⟩,⟨Z2654,(R Z6254 u75 75),Z2654,Z2654⟩,⟨Z3359,(R (R Z7233 u24 24) u74 74),Z3359,Z3359⟩⟩,⟨⟨Z984,Z4687,Z984,Z984⟩,⟨(R u102 Z2068 102),Z5577,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u103 Z2823 103),(R Z6482 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3668,(R Z7570 u24 24),Z3668,Z3668⟩⟩,⟨⟨(R Z1200 u95 95),Z4862,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u109 Z2313 109),(R Z5740 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2970,Z6666,Z2970,Z2970⟩,⟨Z3877,(R Z7758 u64 64),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R Z7811 u64 64),(R u65 Z19 65)⟩,⟨(R u93 Z1292 93),Z5208,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5781,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z2998,(R (R Z6719 u24 24) u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u14 Z261 14),Z4375,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5308,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6078,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3207,Z6951,Z3207,Z3207⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z4546 u96 96),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1894 u38 38) u39 39),Z5472,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u49 Z2693 49),Z6378,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3455,(R Z7362 u75 75),Z3455,Z3455⟩⟩,⟨⟨(R u93 Z1070 93),Z4770,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2156,Z5616,Z2156,Z2156⟩,⟨Z2868,Z6564,Z2868,Z2868⟩,⟨Z3761,(R Z7646 u24 24),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4227,Z7846,(R u1 Z37 1)⟩,⟨(R u31 Z1378 31),Z5232,(R u31 Z1378 31),(R u31 Z1378 31)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5863,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3037,(R (R Z6805 u64 64) u68 68),Z3037,Z3037⟩⟩,⟨⟨Z332,Z4422,Z332,Z332⟩,⟨(R u102 Z1757 102),Z5358,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2587 49),Z6150,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3301,(R (R Z7056 u24 24) u75 75),Z3301,Z3301⟩⟩,⟨⟨Z883,Z4578,Z883,Z883⟩,⟨(R u103 Z2013 103),Z5519,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u102 Z2770 102),Z6420,(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3531,(R Z7508 u24 24),Z3531,Z3531⟩⟩,⟨⟨Z1133,(R Z4802 u96 96),Z1133,Z1133⟩,⟨Z2199,(R Z5659 u96 96),Z2199,Z2199⟩,⟨Z2884,(R Z6600 u64 64),Z2884,Z2884⟩,⟨Z3813,(R Z7663 u24 24),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4251,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u92 Z1461 92) u96 96),Z5255,(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u49 Z2492 49),(R Z5980 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3060,(R (R (R Z6828 u24 24) u64 64) u68 68),Z3060,Z3060⟩⟩,⟨⟨Z360,Z4466,Z360,Z360⟩,⟨Z1815,Z5400,Z1815,Z1815⟩,⟨Z2640,(R Z6210 u74 74),Z2640,Z2640⟩,⟨Z3327,(R Z7115 u24 24),Z3327,Z3327⟩⟩,⟨⟨Z936,Z4666,Z936,Z936⟩,⟨(R (R Z2052 u38 38) u39 39),Z5549,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R Z2808 u39 39),(R Z6458 u24 24),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3641,(R Z7547 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R (R Z1171 u21 21) u24 24),(R Z4838 u96 96),(R (R Z1171 u21 21) u24 24),(R (R Z1171 u21 21) u24 24)⟩,⟨Z2253,(R Z5713 u96 96),Z2253,Z2253⟩,⟨Z2947,(R Z6642 u108 108),Z2947,Z2947⟩,⟨Z3855,(R (R Z7686 u24 24) u64 64),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4314,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u31 (R u29 Z1554 29) 31),Z5276,(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R u113 Z2517 113),(R Z6016 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6866 u68 68) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4514 u96 96),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1833,Z5430,Z1833,Z1833⟩,⟨Z2666,(R Z6272 u75 75),Z2666,Z2666⟩,⟨Z3385,(R (R Z7271 u64 64) u74 74),Z3385,Z3385⟩⟩,⟨⟨Z989,Z4696,Z989,Z989⟩,⟨Z2074,Z5581,Z2074,Z2074⟩,⟨(R u103 Z2830 103),(R (R Z6490 u24 24) u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3715,(R (R Z7577 u24 24) u64 64),Z3715,Z3715⟩⟩,⟨⟨Z1233,Z4887,Z1233,Z1233⟩,⟨(R u109 Z2318 109),(R Z5744 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2978,Z6674,Z2978,Z2978⟩,⟨Z3911,Z7770,Z3911,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4194,(R Z7821 u108 108),(R u65 Z23 65)⟩,⟨Z1307,Z5215,Z1307,Z1307⟩,⟨(R u45 Z2383 45),Z5788,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3006,(R (R Z6736 u24 24) u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u102 Z283 102),Z4383,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1733 u38 38),Z5312,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2554 113),Z6094,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3242,(R Z6973 u24 24),Z3242,Z3242⟩⟩,⟨⟨(R (R Z776 u75 75) u95 95),(R Z4550 u96 96),(R (R Z776 u75 75) u95 95),(R (R Z776 u75 75) u95 95)⟩,⟨(R u102 Z1966 102),Z5500,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2731 u101 101),Z6386,(R Z2731 u101 101),(R Z2731 u101 101)⟩,⟨Z3489,(R Z7390 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1083 93),Z4777,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2161,Z5636,Z2161,Z2161⟩,⟨Z2872,Z6572,Z2872,Z2872⟩,⟨Z3765,(R Z7650 u24 24),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4234,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1395 92),Z5237,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2457 u16 16),Z5868,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3043,(R Z6812 u68 68),Z3043,Z3043⟩⟩,⟨⟨(R u103 Z336 103),(R Z4428 u96 96),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1787 u39 39),(R Z5368 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2591 49),Z6158,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3312 u96 96),(R (R Z7061 u75 75) u108 108),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z907,Z4584,Z907,Z907⟩,⟨(R u103 Z2023 103),Z5527,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u102 Z2774 102),Z6428,(R u102 Z2774 102),(R u102 Z2774 102)⟩,⟨Z3614,Z7523,Z3614,Z3614⟩⟩,⟨⟨Z1137,Z4819,Z1137,Z1137⟩,⟨Z2232,Z5666,Z2232,Z2232⟩,⟨Z2888,Z6608,Z2888,Z2888⟩,⟨Z3820,(R (R Z7667 u24 24) u108 108),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4270 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1488 93),(R Z5262 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),(R Z5992 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6842 u68 68),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z382,Z4486,Z382,Z382⟩,⟨Z1821,Z5409,Z1821,Z1821⟩,⟨Z2646,(R Z6220 u74 74),Z2646,Z2646⟩,⟨Z3335,(R Z7152 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z960,Z4672,Z960,Z960⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5569,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2815,(R (R Z6466 u24 24) u108 108),Z2815,Z2815⟩,⟨Z3647,(R Z7556 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z1184,(R Z4852 u96 96),Z1184,Z1184⟩,⟨(R Z2264 u12 12),(R Z5732 u96 96),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2953,(R (R Z6650 u64 64) u108 108),Z2953,Z2953⟩,⟨Z3861,Z7735,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4326 u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u31 (R u29 Z1564 29) 31),Z5295,(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨Z2522,(R (R Z6026 u64 64) u68 68),Z2522,Z2522⟩,⟨Z3158,(R Z6872 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R Z483 u12 12),(R Z4527 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1837,(R Z5443 u96 96),Z1837,Z1837⟩,⟨Z2671,(R Z6286 u75 75),Z2671,Z2671⟩,⟨Z3395,(R Z7312 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z1005,Z4704,Z1005,Z1005⟩,⟨(R u109 Z2110 109),Z5585,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2835,Z6538,Z2835,Z2835⟩,⟨Z3725,Z7609,Z3725,Z3725⟩⟩,⟨⟨Z1240,Z4895,Z1240,Z1240⟩,⟨(R u109 Z2324 109),(R Z5748 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2985,Z6684,Z2985,Z2985⟩,⟨Z3983,(R Z7786 u64 64),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4206,(R (R Z7829 u64 64) u108 108),(R u65 Z27 65)⟩,⟨(R (R (R Z1330 u25 25) u28 28) u30 30),Z5222,(R (R (R Z1330 u25 25) u28 28) u30 30),(R (R (R Z1330 u25 25) u28 28) u30 30)⟩,⟨(R u45 Z2398 45),Z5845,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3023,(R (R (R Z6767 u24 24) u68 68) u75 75),Z3023,Z3023⟩⟩,⟨⟨(R u102 Z292 102),Z4402,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1737 u38 38),Z5330,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2558 113),Z6120,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3261 u95 95),(R Z6980 u24 24),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),Z4563,(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5508,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2749,Z6396,Z2749,Z2749⟩,⟨Z3496,Z7498,Z3496,Z3496⟩⟩,⟨⟨Z1114,Z4781,Z1114,Z1114⟩,⟨(R (R Z2184 u74 74) u108 108),Z5645,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2876,Z6580,Z2876,Z2876⟩,⟨Z3774,(R Z7654 u24 24),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4240,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5243,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5960 u68 68),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3047,(R (R Z6820 u24 24) u68 68),Z3047,Z3047⟩⟩,⟨⟨Z343,Z4446,Z343,Z343⟩,⟨(R u103 Z1796 103),(R Z5372 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),(R Z6178 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3316 u96 96),(R Z7083 u24 24),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z922,Z4650,Z922,Z922⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z5535 u96 96),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2778,Z6436,Z2778,Z2778⟩,⟨Z3618,(R Z7539 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z1143,Z4824,Z1143,Z1143⟩,⟨(R (R Z2239 u75 75) u108 108),Z5698,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R u49 Z2895 49),(R Z6626 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3825,(R (R Z7671 u24 24) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4290,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1496 93),(R Z5266 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R Z6000 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3083,(R Z6850 u68 68),Z3083,Z3083⟩⟩,⟨⟨Z389,Z4494,Z389,Z389⟩,⟨Z1825,Z5418,Z1825,Z1825⟩,⟨Z2650,(R Z6238 u75 75),Z2650,Z2650⟩,⟨Z3352,(R (R Z7203 u24 24) u74 74),Z3352,Z3352⟩⟩,⟨⟨Z969,Z4682,Z969,Z969⟩,⟨(R u103 Z2064 103),Z5573,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2819 103),(R Z6474 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3654,(R Z7565 u64 64),Z3654,Z3654⟩⟩,⟨⟨(R Z1195 u95 95),(R Z4856 u96 96),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R Z2268 u12 12),(R Z5736 u96 96),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2961,Z6658,Z2961,Z2961⟩,⟨Z3873,Z7746,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4350,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u31 (R u29 Z1568 29) 31),Z5300,(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R u49 Z2526 49),(R Z6036 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3183 u30 30) u61 61),(R (R Z6880 u64 64) u68 68),(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4532 u96 96),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1847,(R Z5458 u96 96),Z1847,Z1847⟩,⟨Z2676,(R Z6354 u24 24),Z2676,Z2676⟩,⟨Z3413,(R Z7326 u75 75),Z3413,Z3413⟩⟩,⟨⟨(R u92 Z1020 92),Z4722,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u109 Z2122 109),(R Z5601 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z6546,Z2846,Z2846⟩,⟨Z3733,Z7621,Z3733,Z3733⟩⟩,⟨⟨(R Z1249 u96 96),Z4901,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R u45 Z2332 45),(R Z5752 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2990,Z6692,Z2990,Z2990⟩,⟨Z3994,(R Z7800 u108 108),Z3994,Z3994⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4012,(R Z7807 u64 64),(R u1 Z11 1)⟩,⟨(R u93 Z1281 93),Z5203,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2356 109),Z5773,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2995,(R Z6708 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R u14 Z249 14),Z4368,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5305,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z6068,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3200,(R (R Z6905 u24 24) u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4539 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5463 u96 96),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2681,Z6370,Z2681,Z2681⟩,⟨Z3451,(R (R Z7337 u24 24) u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u92 Z1030 92),Z4730,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2150,(R Z5606 u96 96),Z2150,Z2150⟩,⟨(R (R Z2865 u24 24) u64 64),Z6558,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3758,(R Z7643 u24 24),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4215,(R Z7841 u64 64),(R u65 Z34 65)⟩,⟨(R u92 Z1348 92),Z5229,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2420 109),Z5854,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3032,(R Z6798 u68 68),Z3032,Z3032⟩⟩,⟨⟨(R Z322 u39 39),Z4416,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1754,Z5349,Z1754,Z1754⟩,⟨(R u49 Z2578 49),(R Z6142 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3295,(R Z7030 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4572,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2008 103),Z5516,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2764,Z6410,Z2764,Z2764⟩,⟨Z3505,(R (R Z7505 u24 24) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z1127,Z4789,Z1127,Z1127⟩,⟨Z2189,(R Z5656 u96 96),Z2189,Z2189⟩,⟨Z2881,Z6592,Z2881,Z2881⟩,⟨Z3800,(R (R Z7660 u24 24) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4247,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1454 92),Z5252,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u80 Z2481 80),(R Z5974 u68 68),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3052,(R (R Z6825 u24 24) u68 68),Z3052,Z3052⟩⟩,⟨⟨Z353,Z4459,Z353,Z353⟩,⟨(R u103 Z1808 103),Z5379,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),(R Z6194 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3321,(R Z7110 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z932,Z4662,Z932,Z932⟩,⟨Z2049,(R Z5540 u96 96),Z2049,Z2049⟩,⟨Z2794,(R Z6448 u64 64),Z2794,Z2794⟩,⟨Z3635,Z7544,Z3635,Z3635⟩⟩,⟨⟨Z1148,Z4835,Z1148,Z1148⟩,⟨Z2247,(R Z5710 u96 96),Z2247,Z2247⟩,⟨(R u113 Z2939 113),(R Z6636 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3848,(R Z7680 u24 24),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z151,Z4306,Z151,Z151⟩,⟨(R u93 Z1533 93),Z5273,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),(R Z6010 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u92 Z3093 92),(R Z6861 u68 68),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z406,Z4508,Z406,Z406⟩,⟨Z1830,Z5427,Z1830,Z1830⟩,⟨Z2660,(R Z6256 u75 75),Z2660,Z2660⟩,⟨Z3373,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3373,Z3373⟩⟩,⟨⟨Z985,Z4688,Z985,Z985⟩,⟨(R u102 Z2069 102),Z5578,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u103 Z2827 103),(R Z6484 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3691,(R (R Z7571 u24 24) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z1228,Z4865,Z1228,Z1228⟩,⟨(R u109 Z2314 109),(R Z5741 u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2973,Z6668,Z2973,Z2973⟩,⟨Z3878,Z7761,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4044,(R Z7814 u64 64),(R u65 Z20 65)⟩,⟨(R u93 Z1293 93),Z5210,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2361 109),Z5782,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2999,(R (R Z6724 u68 68) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z270 u38 38),(R Z4378 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5309,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),Z6082,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3208,(R Z6958 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z4547 u96 96),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u102 Z1962 102),Z5488,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2708 113),Z6380,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3456,(R (R Z7369 u64 64) u75 75),Z3456,Z3456⟩⟩,⟨⟨(R u93 Z1076 93),Z4772,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2157,Z5633,Z2157,Z2157⟩,⟨Z2869,(R Z6566 u64 64),Z2869,Z2869⟩,⟨Z3762,(R Z7647 u24 24),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4229,(R Z7848 u64 64),(R u1 Z38 1)⟩,⟨Z1380,Z5233,Z1380,Z1380⟩,⟨(R u109 Z2424 109),Z5865,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3038,(R (R Z6806 u24 24) u68 68),Z3038,Z3038⟩⟩,⟨⟨(R u103 Z333 103),(R Z4425 u96 96),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1762,(R Z5363 u96 96),Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6152,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3302,(R Z7058 u75 75),Z3302,Z3302⟩⟩,⟨⟨Z894,Z4579,Z894,Z894⟩,⟨(R u103 Z2020 103),Z5520,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2771,(R Z6422 u108 108),Z2771,Z2771⟩,⟨Z3536,(R Z7509 u24 24),Z3536,Z3536⟩⟩,⟨⟨Z1134,Z4813,Z1134,Z1134⟩,⟨Z2209,(R Z5660 u96 96),Z2209,Z2209⟩,⟨Z2885,(R Z6602 u108 108),Z2885,Z2885⟩,⟨Z3814,(R Z7664 u24 24),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4252,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1485 93),Z5257,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),(R (R Z5982 u24 24) u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3066,(R Z6839 u68 68),Z3066,Z3066⟩⟩,⟨⟨Z366,Z4468,Z366,Z366⟩,⟨Z1818,Z5401,Z1818,Z1818⟩,⟨Z2642,(R Z6212 u74 74),Z2642,Z2642⟩,⟨Z3328,(R (R Z7117 u24 24) u64 64),Z3328,Z3328⟩⟩,⟨⟨Z941,Z4668,Z941,Z941⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5566,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2809,(R Z6460 u24 24),Z2809,Z2809⟩,⟨Z3642,(R (R Z7551 u64 64) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z1175,Z4844,Z1175,Z1175⟩,⟨Z2254,(R Z5714 u96 96),Z2254,Z2254⟩,⟨Z2949,(R Z6644 u108 108),Z2949,Z2949⟩,⟨Z3856,(R (R Z7687 u24 24) u64 64),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4316,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u31 (R u29 Z1555 29) 31),Z5292,(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨(R u113 Z2518 113),(R Z6020 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6867 u68 68) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4515 u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1834,(R Z5432 u96 96),Z1834,Z1834⟩,⟨Z2667,(R Z6274 u75 75),Z2667,Z2667⟩,⟨Z3386,(R (R Z7275 u74 74) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z992,Z4698,Z992,Z992⟩,⟨Z2075,Z5582,Z2075,Z2075⟩,⟨Z2831,(R (R Z6492 u24 24) u64 64),Z2831,Z2831⟩,⟨Z3716,(R Z7596 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z1234,Z4888,Z1234,Z1234⟩,⟨(R u109 Z2320 109),(R Z5745 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2979,Z6676,Z2979,Z2979⟩,⟨(R Z3931 u96 96),(R Z7775 u64 64),(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4196,(R (R Z7822 u64 64) u108 108),(R u65 Z24 65)⟩,⟨Z1327,Z5216,Z1327,Z1327⟩,⟨(R u45 Z2385 45),Z5840,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3009,(R (R Z6747 u64 64) u68 68),Z3009,Z3009⟩⟩,⟨⟨Z285,Z4384,Z285,Z285⟩,⟨(R Z1734 u38 38),(R Z5316 u96 96),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2555 113),(R Z6102 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3258,(R Z6974 u24 24),Z3258,Z3258⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4551 u96 96),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u102 Z1967 102),Z5502,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2734,Z6388,Z2734,Z2734⟩,⟨Z3491,(R Z7489 u24 24),Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1088 93),Z4778,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2170,Z5637,Z2170,Z2170⟩,⟨Z2873,(R Z6574 u108 108),Z2873,Z2873⟩,⟨Z3767,(R (R Z7651 u24 24) u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4235,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1401,Z5240,Z1401,Z1401⟩,⟨(R (R Z2458 u16 16) u64 64),Z5872,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3044,(R Z6815 u68 68),Z3044,Z3044⟩⟩,⟨⟨Z340,Z4432,Z340,Z340⟩,⟨(R Z1788 u39 39),(R Z5369 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),Z6160,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3313 u96 96),(R Z7062 u75 75),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z908,Z4587,Z908,Z908⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5529,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2775,Z6430,Z2775,Z2775⟩,⟨Z3615,(R Z7530 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1138,Z4820,Z1138,Z1138⟩,⟨(R Z2236 u108 108),Z5667,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2889,Z6610,Z2889,Z2889⟩,⟨Z3821,(R (R Z7668 u24 24) u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4274,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1493 93),(R Z5263 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z5994 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3079,(R (R Z6847 u64 64) u68 68),Z3079,Z3079⟩⟩,⟨⟨Z383,Z4487,Z383,Z383⟩,⟨Z1822,Z5411,Z1822,Z1822⟩,⟨Z2647,(R Z6222 u74 74),Z2647,Z2647⟩,⟨Z3337,(R (R Z7157 u64 64) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z962,Z4674,Z962,Z962⟩,⟨(R u103 Z2061 103),Z5570,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2816 103),(R (R Z6468 u24 24) u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3649,Z7559,Z3649,Z3649⟩⟩,⟨⟨Z1186,(R Z4853 u96 96),Z1186,Z1186⟩,⟨(R Z2265 u12 12),(R Z5733 u96 96),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2956,(R (R Z6652 u64 64) u108 108),Z2956,Z2956⟩,⟨Z3864,(R Z7740 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4342,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u31 (R u29 Z1565 29) 31),Z5296,(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨(R u49 Z2523 49),(R (R Z6028 u64 64) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z6873 u64 64) u68 68),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z524,(R Z4528 u96 96),Z524,Z524⟩,⟨Z1838,Z5453,Z1838,Z1838⟩,⟨Z2673,(R (R Z6292 u64 64) u75 75),Z2673,Z2673⟩,⟨Z3397,(R Z7314 u75 75),Z3397,Z3397⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4706,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R u109 Z2115 109),Z5586,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,Z6540,Z2840,Z2840⟩,⟨Z3726,(R Z7612 u108 108),Z3726,Z3726⟩⟩,⟨⟨Z1243,Z4896,Z1243,Z1243⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z5749 u96 96),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z2986,(R Z6686 u64 64),Z2986,Z2986⟩,⟨Z3984,Z7789,Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4207,(R (R Z7831 u64 64) u108 108),(R u65 Z28 65)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5223,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u109 Z2409 109),Z5846,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3026,(R (R Z6773 u68 68) u75 75),Z3026,Z3026⟩⟩,⟨⟨(R Z294 u78 78),Z4403,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u102 Z1749 102),Z5335,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2574,(R Z6122 u24 24),Z2574,Z2574⟩,⟨(R Z3263 u95 95),(R (R Z6981 u24 24) u64 64),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z830,Z4564,Z830,Z830⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5509,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R Z2755 u38 38),(R Z6398 u64 64),(R Z2755 u38 38),(R Z2755 u38 38)⟩,⟨Z3498,(R Z7500 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z1116 u21 21) u24 24) u30 30),Z4782,(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5646,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2877,Z6582,Z2877,Z2877⟩,⟨Z3793,(R Z7655 u24 24),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4242,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1443 92),Z5245,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u80 Z2470 80),(R (R Z5962 u68 68) u74 74),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3048,(R (R Z6821 u24 24) u68 68),Z3048,Z3048⟩⟩,⟨⟨(R u103 Z344 103),Z4448,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u103 Z1797 103),Z5375,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2612 113),(R Z6182 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3317,Z7087,Z3317,Z3317⟩⟩,⟨⟨Z926,Z4651,Z926,Z926⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z5536 u96 96),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u102 Z2779 102),Z6438,(R u102 Z2779 102),(R u102 Z2779 102)⟩,⟨Z3619,Z7540,Z3619,Z3619⟩⟩,⟨⟨Z1144,Z4825,Z1144,Z1144⟩,⟨(R (R Z2240 u75 75) u108 108),Z5699,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨(R u113 Z2921 113),(R Z6628 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3827,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4294,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1497 93),(R Z5267 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R (R Z6002 u68 68) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u92 Z3085 92),(R (R Z6855 u64 64) u68 68),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R u80 Z393 80),Z4502,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1826,(R Z5420 u96 96),Z1826,Z1826⟩,⟨Z2651,(R Z6242 u75 75),Z2651,Z2651⟩,⟨Z3353,(R Z7207 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z970,Z4683,Z970,Z970⟩,⟨(R u103 Z2065 103),Z5574,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2820,(R Z6476 u24 24),Z2820,Z2820⟩,⟨Z3656,(R Z7566 u64 64),Z3656,Z3656⟩⟩,⟨⟨(R Z1196 u95 95),(R Z4857 u96 96),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u45 Z2297 45),(R Z5737 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2962,Z6660,Z2962,Z2962⟩,⟨Z3874,(R Z7747 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4352,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u31 (R u29 Z1569 29) 31),Z5301,(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u49 Z2527 49),Z6046,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3195,(R (R Z6882 u64 64) u68 68),Z3195,Z3195⟩⟩,⟨⟨(R Z534 u12 12),(R Z4534 u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1850,(R Z5459 u96 96),Z1850,Z1850⟩,⟨Z2677,(R Z6356 u24 24),Z2677,Z2677⟩,⟨Z3417,(R (R Z7333 u24 24) u75 75),Z3417,Z3417⟩⟩,⟨⟨Z1022,Z4723,Z1022,Z1022⟩,⟨(R u109 Z2128 109),(R Z5602 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,Z6548,Z2852,Z2852⟩,⟨Z3735,(R Z7622 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z1250,Z4902,Z1250,Z1250⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5769,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2991,Z6694,Z2991,Z2991⟩,⟨Z4002,(R Z7801 u108 108),Z4002,Z4002⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33240 ok33240)
