import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s42693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 747687701855387684) (lf 57349)) (node (lf 1417261) (lf 1116988373153112110) (lf 1417261) (lf 1417261)) (node (lf 1486246156182241290) (lf 9150449838557864919070) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1941733) (lf 11812429947) (lf 1941733) (lf 1941733))) (node (node (lf 9740205152083120300036) (lf 3539291) (lf 140753461706862) (lf 9740205152083120300036)) (node (lf 132503030849681) (lf 1116999922857476160) (lf 132503030849681) (lf 132503030849681)) (node (lf 16443416787) (lf 7379481350381815316524) (lf 16443416787) (lf 16443416787)) (node (lf 1990771) (lf 17181311099) (lf 1990771) (lf 1990771))) (node (node (lf 3422740499) (lf 878300893047848976) (lf 3422740499) (lf 3422740499)) (node (lf 11437512781245968695318) (lf 6420223621556246741008) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14967038111) (lf 9371765740242601426990) (lf 14967038111) (lf 14967038111)) (node (lf 66528440295481) (lf 936839987327189000) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125905424130181) (lf 878297596123529256) (lf 125905424130181) (lf 125905424130181)) (node (lf 175926223011896) (lf 9150539902853831098384) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449927751) (lf 7822320307239519846454) (lf 7449927751) (lf 7449927751)) (node (lf 3227907) (lf 936826793187524622) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1138823) (lf 3473719) (lf 1062939679261130788) (lf 1138823)) (node (lf 130304007577765) (lf 1008905279020367907) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966907023) (lf 9371909846634584522782) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 17180876808) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95117487743109) (lf 3260777) (lf 140753998102584) (lf 95117487743109)) (node (lf 1466419) (lf 1008922871206674467) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 7084369473998944649260) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114419) (lf 1107993268728021060) (lf 16712114419) (lf 16712114419))) (node (node (lf 10256777044239291965458) (lf 1008885487810928656) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 35737953542185) (lf 7822194185559232315408) (lf 35737953542185) (lf 35737953542185)) (node (lf 876645) (lf 9150539919346505515054) (lf 876645) (lf 876645)) (node (lf 17249018089) (lf 135247849521160) (lf 17249018089) (lf 17249018089))) (node (node (lf 88859811120682653817520134) (lf 878297596391964716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 7379454321087469649950) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 8265042170506912530496) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 140749300678670) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 1107982276497424422) (lf 2483134469)) (node (lf 1360112928808026126) (lf 954863182198366262) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1513271053890756624) (lf 6715398561528040243240) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 62129856946281) (lf 11812429844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956875) (lf 3195253) (lf 1153049061915164752) (lf 9731956875)) (node (lf 31339638579221) (lf 1144031961552699459) (lf 31339638579221) (lf 31339638579221)) (node (lf 2040021) (lf 8265042159511796252716) (lf 2040021) (lf 2040021)) (node (lf 69827109511223) (lf 140751448268880) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14966841503) (lf 756694358199435294) (lf 14966841503) (lf 14966841503)) (node (lf 1564851) (lf 6715425569931664982032) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 9371765743541136310324) (lf 1990891) (lf 1990891)) (node (lf 1720444884832141406) (lf 792723703766220812) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 57727112241189) (lf 1008900880973979692) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430052551) (lf 9371720695450234617886) (lf 14430052551) (lf 14430052551)) (node (lf 136905372803273) (lf 9372026958916594040896) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162391) (lf 936838887815544854) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764852231) (lf 3342667) (lf 129754184122424) (lf 4764852231)) (node (lf 131403384938639) (lf 954870336271843392) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 8855301938875533361192) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 91269867438118) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 44531361898505) (lf 3441023) (lf 44531361898505) (lf 44531361898505)) (node (lf 134153036538034) (lf 1144046259834699888) (lf 134153036538034) (lf 134153036538034)) (node (lf 14899888282) (lf 9372026947921477763116) (lf 14899888282) (lf 14899888282)) (node (lf 136905775308983) (lf 96766552817672) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1400995) (lf 963859941058854942) (lf 1400995) (lf 1400995)) (node (lf 1581245) (lf 7379562399781945344016) (lf 1581245) (lf 1581245)) (node (lf 15906709733) (lf 8265105214304626065460) (lf 15906709733) (lf 15906709733)) (node (lf 141304358969585) (lf 936825693676175372) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 127554691580068) (lf 864786790262095907) (lf 127554691580068) (lf 127554691580068)) (node (lf 57729796874249) (lf 8855247890182446678046) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 9371909876321398472788) (lf 1941613) (lf 1941613)) (node (lf 3522847) (lf 936856480001851414) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 96768029556772) (lf 90119)) (node (lf 33538124849165) (lf 1144021519413788718) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906414733) (lf 8265042151815214858270) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 90170355646472) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3440993) (lf 891820483057057848) (lf 11476787339)) (node (lf 106114751766673) (lf 1144021520621748288) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 8855220876281263800364) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 127553751547960) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704425491) (lf 864770297587589136) (lf 5704425491) (lf 5704425491)) (node (lf 104465887019174) (lf 7379454313390888255504) (lf 104465887019174) (lf 104465887019174)) (node (lf 1843297) (lf 8265006131814288850990) (lf 1843297) (lf 1843297)) (node (lf 1693419988264583224) (lf 107763951239176) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 6641602578041397330052) (lf 900812295390167080) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575601) (lf 9150548910053085855760) (lf 12953575601) (lf 12953575601)) (node (lf 6912794663) (lf 9371846809433940754486) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 1098956382188781582) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3309881) (lf 7674737337554715590692) (lf 1204363)) (node (lf 130303739076749) (lf 1080962877555081268) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059750949006) (lf 9150666011339979096094) (lf 122059750949006) (lf 122059750949006)) (node (lf 17114734831) (lf 936833944040112140) (lf 17114734831) (lf 17114734831))) (node (node (lf 774698310208405636) (lf 3195245) (lf 9076734940747651481668) (lf 774698310208405636)) (node (lf 3691405331) (lf 1080980471888609364) (lf 3691405331) (lf 3691405331)) (node (lf 14430150857) (lf 8264961094718503436332) (lf 14430150857) (lf 14430150857)) (node (lf 16712114405) (lf 936857582399258694) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269907) (lf 1080943082922598416) (lf 1269907) (lf 1269907)) (node (lf 11511056563710617616424) (lf 9150359758868735950864) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 843811) (lf 9150548926545760272430) (lf 843811) (lf 843811)) (node (lf 1007723) (lf 140750642249736) (lf 1007723) (lf 1007723))) (node (node (lf 100616656707719) (lf 878301994438541356) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 9150341752166807830558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 8265096213702441074752) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162383) (lf 9076861011850404134926) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 1044926379994841126) (lf 4630814725)) (node (lf 1360147563759845390) (lf 1008913531129298998) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1843409) (lf 9150368779262130241576) (lf 1843409) (lf 1843409)) (node (lf 1657386792662171752) (lf 11812429846) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745239183) (lf 3342711) (lf 1153056760107286632) (lf 11745239183)) (node (lf 31339638464533) (lf 1080987063388209219) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040009) (lf 8265096202707324796972) (lf 2040009) (lf 2040009)) (node (lf 69826975162455) (lf 140753058881640) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1843359) (lf 783715955963707422) (lf 1843359) (lf 1843359)) (node (lf 1466523) (lf 8264952072126085890064) (lf 1466523) (lf 1466523)) (node (lf 1990819) (lf 8265006135112823734324) (lf 1990819) (lf 1990819)) (node (lf 141304358887647) (lf 7674584201973245181964) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 31338833158153) (lf 1116987273641295907) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503777927) (lf 7379481342685233922078) (lf 15503777927) (lf 15503777927)) (node (lf 9150666052579048063176) (lf 9150539933640156676168) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3326231) (lf 936839987327189014) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 17181311032) (lf 11208351879)) (node (lf 8781505959783715651726) (lf 963877535526600768) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 9150485872852442087464) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347121) (lf 11812429880) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1225023080250851336) (lf 123158389325859) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1499191) (lf 6346391609265000529936) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 7822230230848925761582) (lf 1826911) (lf 1826911)) (node (lf 140204310323415) (lf 11811340296) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29139809902597) (lf 1008895937332641822) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953575607) (lf 8855301925681393827856) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 9150593965840568942644) (lf 16443613413) (lf 16443613413)) (node (lf 141304358904001) (lf 1153035863212032012) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 3154485291) (lf 900827139535339566) (lf 3154485291) (lf 3154485291)) (node (lf 12101532530700077006856) (lf 7379517371482252951582) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1639371844329750572) (lf 9150666041026793046100) (lf 1639371844329750572) (lf 1639371844329750572)) (node (lf 3309861) (lf 1062958370958917654) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 1044931881579905060) (lf 286739)) (node (lf 11068532857727317475340) (lf 864790088998453300) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15839395980) (lf 7896161313535881281566) (lf 15839395980) (lf 15839395980)) (node (lf 62129856897071) (lf 107762541953032) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3020005387) (lf 3539297) (lf 1044949469739221048) (lf 3020005387)) (node (lf 132504104607913) (lf 1008916278633300040) (lf 132504104607913) (lf 132504104607913)) (node (lf 12618104422856248672326) (lf 7084360466799689891884) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16309182643) (lf 17180876856) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981059645083369476) (lf 900799095143686160) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135252682399910) (lf 8855193839290336739344) (lf 135252682399910) (lf 135252682399910)) (node (lf 1585320401457348688) (lf 7822320302841473335342) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554793) (lf 130853695766536) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412526040113556504708) (lf 1008898686447255592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559281) (lf 9371954874934276915216) (lf 17248559281) (lf 17248559281)) (node (lf 15638257831) (lf 8855401025763917086774) (lf 15638257831) (lf 15638257831)) (node (lf 3514795) (lf 7674584203072756809742) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3506491) (lf 9002947946860493013028) (lf 1597587)) (node (lf 8707709976289488486540) (lf 1144013269854871604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 6641602578033813061672) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 85221680791566) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 17043571204103) (lf 3342703) (lf 9076861041537218084932) (lf 17043571204103)) (node (lf 12148170899) (lf 1144030866671910996) (lf 12148170899) (lf 12148170899)) (node (lf 1843415) (lf 7379562415175108132908) (lf 1843415) (lf 1843415)) (node (lf 16443547829) (lf 1071965571220619334) (lf 16443547829) (lf 16443547829))) (node (node (lf 156136825651220) (lf 1116971880478433296) (lf 156136825651220) (lf 156136825651220)) (node (lf 499755) (lf 7084333429808762830864) (lf 499755) (lf 499755)) (node (lf 1925349) (lf 9371954891426951331886) (lf 1925349) (lf 1925349)) (node (lf 17181868268) (lf 1044949469739221000) (lf 17181868268) (lf 17181868268))) (node (node (lf 6715398561535624495238) (lf 878307491996762156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369674949) (lf 6715389548831227346974) (lf 15369674949) (lf 15369674949)) (node (lf 108807456308923179341512744) (lf 8265105220901695832128) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408145) (lf 936838887815544852) (lf 3408145) (lf 3408145)))) (node (node (node (lf 107763146522757) (lf 3211591) (lf 1153035864956862502) (lf 107763146522757)) (node (lf 105015240155303) (lf 1144014369366499382) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027399313) (lf 8855247895680004816936) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107241) (lf 96768030367780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96217938911367) (lf 3449251) (lf 1153056760509939822) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 1144037459110920227) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1007709) (lf 8265105209906579554348) (lf 1007709) (lf 1007709)) (node (lf 113038991888536552793096246) (lf 140753327317100) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1843393) (lf 819744752982736926) (lf 1843393) (lf 1843393)) (node (lf 4362575925) (lf 7084369458605781860368) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 7896107282434980642868) (lf 7852597349) (lf 7852597349)) (node (lf 1153061708850118846) (lf 1153012773467504652) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10920724715757726105608) (lf 1144008874291871788) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729259987013) (lf 8855220868584682405918) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579047833768) (lf 9371909869724328706120) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3473693) (lf 114361021104150) (lf 3473693) (lf 3473693)))) (node (node (node (lf 22541129293831) (lf 3539285) (lf 1044949474571255888) (lf 22541129293831)) (node (lf 106114751783085) (lf 1008913531800387648) (lf 106114751783085) (lf 106114751783085)) (node (lf 8929188018558074372242) (lf 8265105207707556298792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132506789224625) (lf 108863463317574) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456911) (lf 756694357259911184) (lf 11879456911) (lf 11879456911)) (node (lf 31339772698647) (lf 7084261372214724771856) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523604055) (lf 9150395804158429397038) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968363734) (lf 747687700647411720) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88253503491431971867082756) (lf 1080971123556745246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 7896107262643771342864) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 9372062981116543303732) (lf 16443547813) (lf 16443547813)) (node (lf 17248952545) (lf 1153056753933271052) (lf 17248952545) (lf 17248952545))) (node (node (lf 90068884478223274941366282) (lf 963877534318641198) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027399367) (lf 8855256897381701435422) (lf 14027399367) (lf 14027399367)) (node (lf 1941739) (lf 9150593984532266614870) (lf 1941739) (lf 1941739)) (node (lf 3227943) (lf 140750776483862) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 1107982276363206692) (lf 1138821)) (node (lf 97318390292621) (lf 900827139937992756) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027382927) (lf 9371900839435329765406) (lf 14027382927) (lf 14027382927)) (node (lf 13503521126143666995246) (lf 127553751547912) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9887652990688889487364) (lf 3342691) (lf 140753058463800) (lf 9887652990688889487364)) (node (lf 8855234388183685070992) (lf 1144024264971190339) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16577650899) (lf 8264952087519248678956) (lf 16577650899) (lf 16577650899)) (node (lf 66528306159669) (lf 1044942876092203076) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 47832447049751) (lf 954870333050617872) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524279136309) (lf 6641602564839673528336) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843409) (lf 9371846805035894243374) (lf 1843409) (lf 1843409)) (node (lf 16712130793) (lf 107756703383560) (lf 16712130793) (lf 16712130793))) (node (node (lf 56628540203047) (lf 1116985077504344104) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 6346436652957855711262) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 9150666024534118629430) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 936845489046421518) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 9076861023945032040484) (lf 1409359877)) (node (lf 25841409253391) (lf 864791188510081078) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192721) (lf 7822194198753371848744) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 1044920335231418382) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603750407) (lf 3539313) (lf 9076843028238220197958) (lf 25840603750407)) (node (lf 16308920467) (lf 1008923977362178134) (lf 16308920467) (lf 16308920467)) (node (lf 16711950549) (lf 8855301941074556616748) (lf 16711950549) (lf 16711950549)) (node (lf 69827109511283) (lf 140750776918086) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 157232243326990) (lf 1143993478645309456) (lf 157232243326990) (lf 157232243326990)) (node (lf 1564861) (lf 8264925050528321617936) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 7084369478396991160372) (lf 1925351) (lf 1925351)) (node (lf 16376496316) (lf 140753058463752) (lf 16376496316) (lf 16376496316))) (node (node (lf 8486322024707295297670) (lf 954857689941966892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 7895981169550786134046) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 8855446067257749012544) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178773) (lf 130853695766548) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 107763951239224) (lf 2617319431)) (node (lf 131404458762415) (lf 900827140743299136) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027399313) (lf 9150404808059149271080) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074417) (lf 1062939682415673380) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6420178585566483398790) (lf 3416479) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593222676) (lf 1117024659922944112) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12765696389844770111562) (lf 8855446056262632734764) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204444672231) (lf 96766418583560) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 352291) (lf 878307491057238046) (lf 352291) (lf 352291)) (node (lf 499765) (lf 8264961079325340647440) (lf 499765) (lf 499765)) (node (lf 7315693605) (lf 9371846808334429126708) (lf 7315693605) (lf 7315693605)) (node (lf 17249067257) (lf 1098975075497836556) (lf 17249067257) (lf 17249067257))) (node (node (lf 128104984289447) (lf 878300895061114926) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259986953) (lf 7084360459103108497438) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 9150666034429723279432) (lf 16040960235) (lf 16040960235)) (node (lf 3408159) (lf 108856349229078) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205138888510980100) (lf 3539287) (lf 1108013063494090856) (lf 9740205138888510980100)) (node (lf 97318524493969) (lf 1080971125838446656) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544200348022960848916) (lf 9372062974519473537064) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8892402629997261095088) (lf 130853696135278) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 114910844559501) (lf 878296495001272336) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424633258023) (lf 8264852992934283558928) (lf 65424633258023) (lf 65424633258023)) (node (lf 17114603743) (lf 7896026214343152943150) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957162926262) (lf 1044925280483049480) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 95119098552453) (lf 1144001175226966046) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 9371846788543219826704) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 8265006136212335362102) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 96766552883214) (lf 3162371) (lf 3162371))) (node (node (lf 11745452171) (lf 1008913530592428078) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 7822284265248361283614) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057823917) (lf 9150666047623862812768) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457321) (lf 140751447654422) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 90117) (lf 3506477) (lf 7674593222366639472676) (lf 90117)) (node (lf 24741897609229) (lf 1116999921649516590) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906513093) (lf 9371810767442782191646) (lf 15906513093) (lf 15906513093)) (node (lf 15906676909) (lf 17181139067) (lf 15906676909) (lf 15906676909))) (node (node (lf 1006739467) (lf 3318163) (lf 1108019660563857524) (lf 1006739467)) (node (lf 106114751766697) (lf 1144019866924613667) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704470319301) (lf 7822203208151649861676) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 107760394469432) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161436819) (lf 819734300642795536) (lf 14161436819) (lf 14161436819)) (node (lf 11437512780695877238806) (lf 6641584550441164013584) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2089183) (lf 7379562416274619760686) (lf 2089183) (lf 2089183)) (node (lf 66528306077753) (lf 1044926379994693640) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99517413499013) (lf 810740302842593320) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223011896) (lf 9371900831738748370960) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449927719) (lf 7896107283534492270646) (lf 7449927719) (lf 7449927719)) (node (lf 3260675) (lf 1044913185855029262) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204359) (lf 3178809) (lf 1107975676205924388) (lf 1204359)) (node (lf 103915728511117) (lf 1008905283517022260) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040648847) (lf 8855446048566051340318) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 698136016963354636) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731940485) (lf 3309929) (lf 7674737355146901635140) (lf 9731940485)) (node (lf 3691421747) (lf 1008922871206674499) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 7379517379178834346028) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 140750642962500) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10256777044238822162438) (lf 1008895936393117712) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524816023605) (lf 7895981161854204739600) (lf 66524816023605) (lf 66524816023605)) (node (lf 942181) (lf 9371900848231422787630) (lf 942181) (lf 942181)) (node (lf 1153058410315284712) (lf 17180327944) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 100617059377319) (lf 810742494416699427) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 7822176178857304195102) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 9150485886046581620800) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 1044913185855307790) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 140749300875302) (lf 4630618117)) (node (lf 1360147563759878182) (lf 963870381587324982) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 12396716473473078722576) (lf 7084333443002902364200) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856946257) (lf 11812167700) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96216999387271) (lf 3211639) (lf 9076861048134287851600) (lf 96216999387271)) (node (lf 64325255864371) (lf 1144031966183538774) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711950537) (lf 8855337969871575646252) (lf 16711950537) (lf 16711950537)) (node (lf 66528440148023) (lf 1062977065811017832) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 999903581552459918) (lf 878294296917508126) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564843) (lf 7084360451406527102992) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 7379562419573154644020) (lf 1925315) (lf 1925315)) (node (lf 1720444884832075870) (lf 738667308461096972) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 31338833174537) (lf 1008913530458210348) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503794375) (lf 6641611579735509680158) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803241) (lf 9372062987713613070400) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211543) (lf 96768163627030) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617434119) (lf 3178833) (lf 130853695766584) (lf 2617434119)) (node (lf 7010555477762724118670) (lf 963875879145439267) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7718215763) (lf 9371810772940340330536) (lf 7718215763) (lf 7718215763)) (node (lf 132507057856721) (lf 1044926383417786406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44531361882121) (lf 3473791) (lf 44531361882121) (lf 44531361882121)) (node (lf 134152566751396) (lf 1144050653250650179) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510321749) (lf 9372062976718496792620) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421719) (lf 78069083783176) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1466531) (lf 963857187447791646) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 7822284257551779889168) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 8855401024664405458996) (lf 16443580645) (lf 16443580645)) (node (lf 141304358969569) (lf 1071933684510556172) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 127555161366694) (lf 864786790463569966) (lf 127555161366694) (lf 127555161366694)) (node (lf 12101532530700077023300) (lf 9150395795362336374814) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129722712109) (lf 8855446078252865290324) (lf 62129722712109) (lf 62129722712109)) (node (lf 3178789) (lf 1044942872669356054) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 882802294994272292) (lf 155655)) (node (lf 59926403915789) (lf 819754099167117364) (lf 59926403915789) (lf 59926403915789)) (node (lf 15839396036) (lf 8855337962174994251806) (lf 15839396036) (lf 15839396036)) (node (lf 69826572574827) (lf 91269867290632) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 765696608578928779) (lf 3473761) (lf 936856480001851448) (lf 765696608578928779)) (node (lf 132504104607917) (lf 954873077803057219) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426781003799) (lf 9150368781461153497132) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662515) (lf 129752774836280) (lf 16443662515) (lf 16443662515))) (node (node (lf 3556941829) (lf 864780748316999696) (lf 3556941829) (lf 3556941829)) (node (lf 1107989974220161190) (lf 7822176171160722800656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457348688) (lf 8855301942174068244526) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264484920) (lf 108863462883336) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 8412526040113757855906) (lf 954855490918711336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559295) (lf 9371909838938003128336) (lf 17248559295) (lf 17248559295)) (node (lf 16040927463) (lf 8265096208204882935862) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1107963581577740302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3359035) (lf 8560226089090658467876) (lf 1335435)) (node (lf 6936768500368374268044) (lf 1080971125033140276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130855843971214) (lf 9372026940224896368670) (lf 130855843971214) (lf 130855843971214)) (node (lf 140203907735727) (lf 1044920335097200652) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171471) (lf 3244397) (lf 1153035866970128452) (lf 1171471)) (node (lf 7717969971) (lf 1117009263874179139) (lf 7717969971) (lf 7717969971)) (node (lf 16711868629) (lf 8855256905078282829868) (lf 16711868629) (lf 16711868629)) (node (lf 16712114389) (lf 1044943975603830854) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269899) (lf 1080953530431176720) (lf 1269899) (lf 1269899)) (node (lf 11511308765289750364200) (lf 9371720687753653223440) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 942147) (lf 9371909855430677545006) (lf 942147) (lf 942147)) (node (lf 17248985325) (lf 936857579513495560) (lf 17248985325) (lf 17248985325))) (node (node (lf 127005875314855) (lf 864785690750451747) (lf 127005875314855) (lf 127005875314855)) (node (lf 14295834821) (lf 9371702681051725103134) (lf 14295834821) (lf 14295834821)) (node (lf 66528037642281) (lf 8855392024062220468288) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211535) (lf 1153056754067488782) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 1071947978161717286) (lf 11074117765)) (node (lf 97318524510375) (lf 1080971125167358006) (lf 97318524510375) (lf 97318524510375)) (node (lf 1974481) (lf 9371729708147047514152) (lf 1974481) (lf 1974481)) (node (lf 1657386792662171728) (lf 8254849046) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 96217938911371) (lf 3375481) (lf 9076870070726705397868) (lf 96217938911371)) (node (lf 64325255864357) (lf 1080987068958376032) (lf 64325255864357) (lf 64325255864357)) (node (lf 1117015867253227720) (lf 8855392013067104190508) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 69826975162423) (lf 1071986464089030764) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15100797073) (lf 878297595452440606) (lf 15100797073) (lf 15100797073)) (node (lf 1400987) (lf 8855247882485865283600) (lf 1400987) (lf 1400987)) (node (lf 1597603) (lf 8855301945472603127860) (lf 1597603) (lf 1597603)) (node (lf 141304358887615) (lf 8781388846397831544844) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 57728185999397) (lf 1116987276527599660) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466154191170060422) (lf 7822203200455068467230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 9371900862525073948744) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375389) (lf 11811618838) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 891820490170613828) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 1008911876090232867) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309215443) (lf 9371846801737359360040) (lf 16309215443) (lf 16309215443)) (node (lf 132507057660081) (lf 11812167736) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225023080250834952) (lf 734173610343907344) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772796967) (lf 6420178585559972954128) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510338135) (lf 7896017207143898185774) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323383) (lf 107756703105032) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 55528894308389) (lf 1008893184392585246) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575599) (lf 9150449830861283524624) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 9371954894725486215220) (lf 15906676933) (lf 15906676933)) (node (lf 17249018097) (lf 1153049057351761932) (lf 17249018097) (lf 17249018097))) (node (node (lf 7181017131) (lf 954858789453594670) (lf 7181017131) (lf 7181017131)) (node (lf 114912455614661) (lf 7822239229252087496734) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639371844329701420) (lf 9372026969911710318676) (lf 1639371844329701420) (lf 1639371844329701420)) (node (lf 3326245) (lf 1071965570347876374) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 1062946280089419812) (lf 548883)) (node (lf 11068532865973856059404) (lf 878307492533633076) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15839297676) (lf 8265096195010743402526) (lf 15839297676) (lf 15839297676)) (node (lf 69826572574767) (lf 108862053597192) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1140957189) (lf 3162467) (lf 140751447654456) (lf 1140957189)) (node (lf 132503030800529) (lf 1008916274136809539) (lf 132503030800529) (lf 132503030800529)) (node (lf 12617996332616565440534) (lf 7379508371979579588652) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1108019665060905138) (lf 891820488761327684) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 30238650327059) (lf 900827137522073616) (lf 30238650327059) (lf 30238650327059)) (node (lf 1107989974220161190) (lf 9150341744470226436112) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 193520556818512) (lf 8265042160611307880494) (lf 193520556818512) (lf 193520556818512)) (node (lf 16712130805) (lf 134152230699016) (lf 16712130805) (lf 16712130805))) (node (node (lf 1368103) (lf 1008898681950724136) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151792) (lf 9150666003643397701648) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577847527) (lf 8855446061760190873654) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 8560027918612425900046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 9076734923155465437220) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 1144021519816441908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192777) (lf 6715389554328785485864) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 747682759824424974) (lf 16040943791) (lf 16040943791))) (node (node (lf 25839664226311) (lf 3375473) (lf 8560226107782356140102) (lf 25839664226311)) (node (lf 16308936883) (lf 1008923970718318627) (lf 16308936883) (lf 16308936883)) (node (lf 1761481) (lf 7822284272944942678060) (lf 1761481) (lf 1761481)) (node (lf 16443416757) (lf 1098987168984891462) (lf 16443416757) (lf 16443416757))) (node (node (lf 156136825651212) (lf 1116982327450206224) (lf 156136825651212) (lf 156136825651212)) (node (lf 1007677) (lf 7379481334988652527632) (lf 1007677) (lf 1007677)) (node (lf 1990885) (lf 9150666020136072118318) (lf 1990885) (lf 1990885)) (node (lf 140753864851644) (lf 1107999865461932040) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 8486322024707362447522) (lf 900814494413422636) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14295801989) (lf 7084324430306089467934) (lf 14295801989) (lf 14295801989)) (node (lf 108807751456828358694338600) (lf 8855401031261475225664) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440913) (lf 140748494503956) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3227975) (lf 1153049059096592422) (lf 1105927)) (node (lf 97318524477583) (lf 1144021519950659638) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206673) (lf 7379517376979811090472) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363565) (lf 90170355810340) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671480967) (lf 3539321) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 1144037461594194016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778323) (lf 8855401020266358947884) (lf 778323) (lf 778323)) (node (lf 140204444672243) (lf 140753863925876) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 123158188507280) (lf 819741998096760862) (lf 123158188507280) (lf 123158188507280)) (node (lf 4362575917) (lf 7379517363785671557136) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 8265042163909842763828) (lf 7047258181) (lf 7047258181)) (node (lf 1153061708849987774) (lf 96766418944012) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10920940896786378440740) (lf 1144008871808360492) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 40136939708425) (lf 9150368773764572102686) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052578913616040) (lf 8855446071655795523656) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490077) (lf 127555160834070) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40133315338247) (lf 3359063) (lf 1107999869354557520) (lf 40133315338247)) (node (lf 97318524526737) (lf 1080969471201902627) (lf 97318524526737) (lf 97318524526737)) (node (lf 1744981) (lf 8855446054063609479208) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 114361021718608) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 114910844559503) (lf 756683906732064784) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508519) (lf 7379409277394614468624) (lf 65424767508519) (lf 65424767508519)) (node (lf 6376054815) (lf 9371756733043346669614) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968363702) (lf 96768029392904) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88255274378863047984037892) (lf 1116982328389730334) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 8265042144118633463824) (lf 12819292319) (lf 12819292319)) (node (lf 15369543845) (lf 7379562420672666271798) (lf 15369543845) (lf 15369543845)) (node (lf 17248952513) (lf 96766552866830) (lf 17248952513) (lf 17248952513))) (node (node (lf 11745468587) (lf 1008901980485435427) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 9150404802561591132190) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726061) (lf 9371954913417183887446) (lf 15906726061) (lf 15906726061)) (node (lf 3260711) (lf 1044949469739221014) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 140749300858916) (lf 1204357)) (node (lf 95119232770189) (lf 954862082686738484) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845521) (lf 8265105202209998159902) (lf 16040845521) (lf 16040845521)) (node (lf 13503584176538450182190) (lf 129752774836232) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 95117487743115) (lf 3391845) (lf 1108015258624950328) (lf 95117487743115)) (node (lf 8855301943827497320592) (lf 1144024269602144328) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967038151) (lf 8855247897879028072492) (lf 14967038151) (lf 14967038151)) (node (lf 66528306044981) (lf 1044942873944719428) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 47832446984199) (lf 963849490866135056) (lf 47832446984199) (lf 47832446984199)) (node (lf 35737953558569) (lf 6715389541134645952528) (lf 35737953558569) (lf 35737953558569)) (node (lf 2105569) (lf 7896161322331974303790) (lf 2105569) (lf 2105569)) (node (lf 141303956283625) (lf 108856349229064) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88858040197222780681601030) (lf 1144006675268616232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 6420223629252828135454) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 9372026953419035902006) (lf 16577781927) (lf 16577781927)) (node (lf 3227913) (lf 1044931880103510030) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 96768163774502) (lf 2483101701)) (node (lf 61026049810471) (lf 878307492667850806) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513271053890756680) (lf 8264916056523206393896) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114718383) (lf 1062934733740933134) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961376916589078724614) (lf 3391859) (lf 1153049061244076102) (lf 9961376916589078724614)) (node (lf 8929043885775664726162) (lf 1080981571400237142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843413) (lf 9150449846254446313516) (lf 1843413) (lf 1843413)) (node (lf 66528440377399) (lf 1044949473161969744) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 157236471259158) (lf 1144003925214478352) (lf 157236471259158) (lf 157236471259158)) (node (lf 1548467) (lf 8855220860888101011472) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 7379517383576880857140) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 1108015258624950280) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 954857684640227372) (lf 1384489) (lf 1384489)) (node (lf 12027664485213765386246) (lf 8264916051025648255006) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108608430249) (lf 9150593972437638709312) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195157) (lf 1108015258624950292) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3424585) (lf 108863462883384) (lf 4764803079)) (node (lf 131403519221903) (lf 954868679756480547) (lf 131403519221903) (lf 131403519221903)) (node (lf 16175079633) (lf 9371765736944066543656) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363537) (lf 140748495478820) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 1117024657037197379) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827027) (lf 9150593961442522431532) (lf 1827027) (lf 1827027)) (node (lf 140204444672215) (lf 76969572139016) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 417827) (lf 900806791725080606) (lf 417827) (lf 417827)) (node (lf 499757) (lf 8855256889685120040976) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 8265096207105371308084) (lf 7852564549) (lf 7852564549)) (node (lf 17249067249) (lf 140749300662284) (lf 17249067249) (lf 17249067249))) (node (node (lf 128104984289445) (lf 819750793317302307) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 7379508364282998194206) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 9372062992111659581512) (lf 15906726059) (lf 15906726059)) (node (lf 3440927) (lf 114354578456598) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 140753059053672) (lf 79791760605864921497911300)) (node (lf 132503030849705) (lf 1116998268757737507) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308438262509879316) (lf 6641611587432091074604) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445818464107209818288) (lf 134152231018612) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027202705) (lf 783715955024183312) (lf 14027202705) (lf 14027202705)) (node (lf 65424633258007) (lf 8855148803294062952464) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101321375) (lf 8264961095818015064110) (lf 15101321375) (lf 15101321375)) (node (lf 2039929) (lf 140748494503944) (lf 2039929) (lf 2039929))) (node (node (lf 125905692598437) (lf 1144021518340046878) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 7896161305839299887120) (lf 17114325151) (lf 17114325151)) (node (lf 7047274567) (lf 8855301946572114755638) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 78069083848718) (lf 3187075) (lf 3187075))) (node (node (lf 15772016811) (lf 1080971124630487086) (lf 15772016811) (lf 15772016811)) (node (lf 15638012101) (lf 7896071241543333707806) (lf 15638012101) (lf 15638012101)) (node (lf 1974509) (lf 9372026976508780085344) (lf 1974509) (lf 1974509)) (node (lf 3309867) (lf 140753058463766) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 8560036937906308562980) (lf 155653)) (node (lf 59926403964965) (lf 1144009973803499566) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027366541) (lf 7822320294045380313118) (lf 14027366541) (lf 14027366541)) (node (lf 15906676909) (lf 85221546491912) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 3375457) (lf 140753864360052) (lf 9597722763)) (node (lf 97318390276241) (lf 1144019869408149568) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443416773) (lf 7895990184446622285868) (lf 16443416773) (lf 16443416773)) (node (lf 111830139851395719213236274) (lf 108859906113592) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 115460667555987) (lf 819744752043212816) (lf 115460667555987) (lf 115460667555987)) (node (lf 135801968418983) (lf 6715371526736136437776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826975) (lf 7822284274044454305838) (lf 1826975) (lf 1826975)) (node (lf 1693419988264583272) (lf 140748628738056) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 125906229502117) (lf 819747502097350696) (lf 125906229502117) (lf 125906229502117)) (node (lf 21475369020) (lf 8265105194513416765456) (lf 21475369020) (lf 21475369020)) (node (lf 7986798663) (lf 8265042165009354391606) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 1062927584632946702) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 3211577) (lf 140748494667812) (lf 1335431)) (node (lf 103915460010125) (lf 1008905279020490804) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845455) (lf 9150593953745941037086) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 96767426265100) (lf 16175194343) (lf 16175194343))) (node (node (lf 11611021453) (lf 3342697) (lf 1153030369411907652) (lf 11611021453)) (node (lf 3557187603) (lf 1008922877850550356) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568553951430) (lf 7822239236948668891180) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662549) (lf 140750642700356) (lf 16443662549) (lf 16443662549))) (node (node (lf 10256777044239291965446) (lf 1008885487811190800) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 66524279119913) (lf 8264916043329066860560) (lf 66524279119913) (lf 66524279119913)) (node (lf 827459) (lf 8265105211006091182126) (lf 827459) (lf 827459)) (node (lf 1040507) (lf 936856480001851400) (lf 1040507) (lf 1040507))) (node (node (lf 96218610196615) (lf 810742501865848876) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 8264898036627138740254) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 9371846814931498893376) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195149) (lf 140747018272782) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 891803990382542886) (lf 2483200005)) (node (lf 11142328842320922066958) (lf 963877534855512118) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12396716473473078722576) (lf 7379481348182792060968) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856913489) (lf 10402332692) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956871) (lf 3252619) (lf 1153052360450097232) (lf 9731956871)) (node (lf 29140480991253) (lf 1080987063388209187) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843401) (lf 9150485875051465343020) (lf 1843401) (lf 1843401)) (node (lf 69826975260759) (lf 1071984265065775208) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302673) (lf 774708756708950046) (lf 1302673) (lf 1302673)) (node (lf 1564827) (lf 7379508356586416799760) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 7822284277342989189172) (lf 1925283) (lf 1925283)) (node (lf 141304358953199) (lf 7231862344203410636812) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57728185999399) (lf 1080958476085649452) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503909063) (lf 6715398556030482104350) (lf 15503909063) (lf 15503909063)) (node (lf 132506789159081) (lf 8265096218100487585864) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277079) (lf 91263223513110) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 134152230699064) (lf 4764917767)) (node (lf 8781505959783715651750) (lf 963875884313002048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 8265042157312772997160) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 1062940781927301158) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1224988445433233416) (lf 3506559) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1098981675319574692) (lf 1144050657881211000) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794717) (lf 7084360467899201519662) (lf 794717) (lf 794717)) (node (lf 140204310421687) (lf 1044913185854963720) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351717) (lf 963877533244899358) (lf 1351717) (lf 1351717)) (node (lf 1548469) (lf 7896071233846752313360) (lf 1548469) (lf 1548469)) (node (lf 15638241477) (lf 9371909858729212428340) (lf 15638241477) (lf 15638241477)) (node (lf 141304358969537) (lf 1098955282677432332) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 127555161366692) (lf 878307492130979886) (lf 127555161366692) (lf 127555161366692)) (node (lf 12101532526851584983048) (lf 9371756724247253647390) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 62129722662957) (lf 9150593983432754987092) (lf 62129722662957) (lf 62129722662957)) (node (lf 3195173) (lf 936857579513495574) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286727) (lf 3195187) (lf 891809494249029668) (lf 286727)) (node (lf 11068316684945203691532) (lf 864790088797028387) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13960249484) (lf 9150485867354883948574) (lf 13960249484) (lf 13960249484)) (node (lf 62129856929839) (lf 11812429832) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155085) (lf 3490145) (lf 1044942872669356088) (lf 1155085)) (node (lf 132503030833297) (lf 954873085252239432) (lf 132503030833297) (lf 132503030833297)) (node (lf 65427317907479) (lf 9371729710346070769708) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577880275) (lf 134150821412920) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704425477) (lf 864770297789153296) (lf 5704425477) (lf 5704425477)) (node (lf 135252682399922) (lf 7895963147455695224848) (lf 135252682399922) (lf 135252682399922)) (node (lf 1585320401457348688) (lf 9150449847353957941294) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988130267192) (lf 114361021104136) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 8412490009117514285188) (lf 963862690173468712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559217) (lf 8855446040869469945872) (lf 12953559217) (lf 12953559217)) (node (lf 16577798375) (lf 9371900852629469298742) (lf 16577798375) (lf 16577798375)) (node (lf 3449251) (lf 792723703900438542) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3391803) (lf 8707800041680603316260) (lf 1597579)) (node (lf 8707709976289488486564) (lf 1116991674574110772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130856783577230) (lf 9372062969021915398174) (lf 130856783577230) (lf 130856783577230)) (node (lf 16175194287) (lf 1062934733606715404) (lf 16175194287) (lf 16175194287))) (node (node (lf 17043571204107) (lf 3285391) (lf 9076843027138708570180) (lf 17043571204107)) (node (lf 92487031301390908245950482) (lf 1144030864524427348) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761493) (lf 9150404810258172526636) (lf 1761493) (lf 1761493)) (node (lf 16712114357) (lf 1044943973456347206) (lf 16712114357) (lf 16712114357))) (node (node (lf 4093812749) (lf 1080943082922860560) (lf 4093812749) (lf 4093812749)) (node (lf 11511308769138242404392) (lf 6641611572038928285712) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 106994141370981130044981282) (lf 8855446057362144362542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248919741) (lf 1107994367903711240) (lf 17248919741) (lf 17248919741))) (node (node (lf 100617059360903) (lf 864785697394393132) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369576645) (lf 6420241643651337650206) (lf 15369576645) (lf 15369576645)) (node (lf 62129453998121) (lf 9150539929242110165056) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244303) (lf 114354578178068) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 1107976775717552166) (lf 13221601413)) (node (lf 97318524510351) (lf 1116999922186387510) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712273) (lf 7084360464600666636328) (lf 1712273) (lf 1712273)) (node (lf 1657386792662138960) (lf 129752774836246) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10671480971) (lf 3408249) (lf 9076897092324469669996) (lf 10671480971)) (node (lf 64325255864341) (lf 1117015860944044099) (lf 64325255864341) (lf 64325255864341)) (node (lf 778333) (lf 9150539918246993887276) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 1108015261108060268) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1581201) (lf 810737553727979550) (lf 1581201) (lf 1581201)) (node (lf 855787295240175770) (lf 9150395787665754980368) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8929278100447367282850) (lf 9150449850652492824628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204310388959) (lf 1153011673955860492) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 57727112224777) (lf 1116999921515298860) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 7895990176750040891422) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 8265105225299742343240) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391773) (lf 107763951239190) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 1044942877501489220) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 1008911880586788928) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 8265096200508301541416) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314385) (lf 107763951951940) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9731956877) (lf 711647910458277904) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796951) (lf 6641539514444890226704) (lf 31339772796951) (lf 31339772796951)) (node (lf 8523620447) (lf 8264952088618760306734) (lf 8523620447) (lf 8523620447)) (node (lf 140204310192311) (lf 114354578178056) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29140078338053) (lf 1008913529518686238) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575583) (lf 9371810759746200797200) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 9150666023434607001652) (lf 15906676901) (lf 15906676901)) (node (lf 17249018081) (lf 9076861010750892507148) (lf 17249018081) (lf 17249018081))) (node (node (lf 3154468875) (lf 954870335063883822) (lf 3154468875) (lf 3154468875)) (node (lf 13490512069) (lf 7896026205547059920926) (lf 13490512069) (lf 13490512069)) (node (lf 16175177963) (lf 9372062998708729348180) (lf 16175177963) (lf 16175177963)) (node (lf 3162407) (lf 1098987168514752534) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 1071953479344177188) (lf 77978150488493595035746308)) (node (lf 11068532865973856010252) (lf 900818892459933748) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14966988999) (lf 8855392005370522796062) (lf 14966988999) (lf 14966988999)) (node (lf 69826438324271) (lf 108859906113544) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3020038157) (lf 3195235) (lf 1071984262045827128) (lf 3020038157)) (node (lf 7084346957107568115856) (lf 1008916280780783688) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12618104422856248672278) (lf 7822230229749414133804) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 891820486613844036) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371475) (lf 954852740864573456) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 9371702673355143708688) (lf 35737953558581) (lf 35737953558581)) (node (lf 193520556802128) (lf 8855337970971087274030) (lf 193520556802128) (lf 193520556802128)) (node (lf 141303956300009) (lf 135251742343176) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 30239724216359) (lf 1008913530189774888) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 9372026932528314974224) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 9150593966940080570422) (lf 16040911047) (lf 16040911047)) (node (lf 3383707) (lf 747675607227482126) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1153035864822644772) (lf 1089541)) (node (lf 8707709976289488437388) (lf 864791188308672547) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750363153) (lf 7084324435803647606824) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 96767426281486) (lf 17114718439) (lf 17114718439))) (node (node (lf 25840603766799) (lf 3457393) (lf 9076734941847163109446) (lf 25840603766799)) (node (lf 12282388627) (lf 1008923975214694486) (lf 12282388627) (lf 12282388627)) (node (lf 2040023) (lf 7896071249239915102252) (lf 2040023) (lf 2040023)) (node (lf 9150688575524852891828) (lf 1107994368239648838) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1279072875734794252) (lf 1116971880478695440) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 417835) (lf 7822203192758487072784) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 9372026949020989390894) (lf 1876163) (lf 1876163)) (node (lf 17181868220) (lf 140751447654408) (lf 17181868220) (lf 17181868220))) (node (node (lf 8486285992611741450374) (lf 900814488306475052) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369543813) (lf 7379472335485979164702) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803303) (lf 9150548936441364922432) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 91263223513108) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 9076861025044543668262) (lf 1006706695)) (node (lf 131403519221927) (lf 900825489529700416) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948497) (lf 7822239234749645635624) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363561) (lf 90168208326692) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222791) (lf 3187075) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 1144037459110920259) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1007711) (lf 9150548925446248644652) (lf 1007711) (lf 1007711)) (node (lf 136905775538391) (lf 140753998143606) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 303139) (lf 878301993499017246) (lf 303139) (lf 303139)) (node (lf 532541) (lf 7822239221555506102288) (lf 532541) (lf 532541)) (node (lf 7047258149) (lf 8855337974269622157364) (lf 7047258149) (lf 7047258149)) (node (lf 1153061708313116862) (lf 936845488912203788) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 97318121824421) (lf 1144021519279570988) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874311) (lf 9371729702649489375262) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 9150593976835685220424) (lf 7449976939) (lf 7449976939)) (node (lf 3522845) (lf 135251742343190) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 140751448440912) (lf 40134926016521)) (node (lf 132503030849709) (lf 1080969474624847936) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327135043605) (lf 9150593959243499175976) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107210014928) (lf 127555161251944) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11879456909) (lf 878294295977984016) (lf 11879456909) (lf 11879456909)) (node (lf 65424767508503) (lf 7822131135164449013776) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523603999) (lf 7084369475098456277038) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968232630) (lf 90163711868936) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88255274414891845003001860) (lf 1116979577060089886) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 8855337954478412857360) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 7822284278442500816950) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 738668406630432782) (lf 17248821441) (lf 17248821441))) (node (node (lf 11611234443) (lf 1008901984982138926) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 9371765731446508404766) (lf 15638012103) (lf 15638012103)) (node (lf 15906726061) (lf 9150666042126304673878) (lf 15906726061) (lf 15906726061)) (node (lf 3309863) (lf 1071971067906097174) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 936838887815708708) (lf 1335429)) (node (lf 130303739125925) (lf 963869282075697204) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730767) (lf 8855401012569777553438) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735787) (lf 135250333057032) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9731940491) (lf 3178857) (lf 140753461166136) (lf 9731940491)) (node (lf 8855301943827497287824) (lf 963886874261880899) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16577716439) (lf 9150395803058917769260) (lf 16577716439) (lf 16577716439)) (node (lf 66528305913909) (lf 1062957274601717828) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10256632915856606773254) (lf 963859940119330832) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524816023607) (lf 7084324422609508073488) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821457) (lf 8265096203806836424750) (lf 17248821457) (lf 17248821457)) (node (lf 17249018101) (lf 114354578456584) (lf 17249018101) (lf 17249018101))) (node (node (lf 88859811120685952419553314) (lf 1144021519011135528) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 680003) (lf 6715371534432717832222) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 7822320312737077985344) (lf 15503777959) (lf 15503777959)) (node (lf 3260681) (lf 1098975075632054286) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 1044931881714122790) (lf 4630585349)) (node (lf 61026049810447) (lf 900819985864613942) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513262256791027728) (lf 9150359772062875484200) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 9372026984762366017710) (lf 140747891392526) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9961448974183116652550) (lf 3424627) (lf 9076861042636729712710) (lf 9961448974183116652550)) (node (lf 1482805) (lf 1117010363385823299) (lf 1482805) (lf 1482805)) (node (lf 16711852233) (lf 9371810775139363586092) (lf 16711852233) (lf 16711852233)) (node (lf 69827109511271) (lf 1062963871671484496) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 157236471259150) (lf 1143993478645571600) (lf 157236471259150) (lf 157236471259150)) (node (lf 1548459) (lf 9150368766067990708240) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 8264961099116549947444) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529118) (lf 792711609138135052) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31338833174565) (lf 963864884029186092) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 8855211861385427648542) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789388457) (lf 9371954901322555981888) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277077) (lf 96768029392918) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543626759) (lf 3457353) (lf 114361021104184) (lf 1543626759)) (node (lf 96218744414351) (lf 954868685058244672) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948497) (lf 7822284270745919422504) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363505) (lf 140748495216676) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 103366241173668) (lf 1117024662070427760) (lf 103366241173668) (lf 103366241173668)) (node (lf 1826971) (lf 9371954890327439704108) (lf 1826971) (lf 1826971)) (node (lf 140204444672183) (lf 140746883694600) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1351843) (lf 900827138461597726) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 9150404794865009737744) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 8855392017465150701620) (lf 6778560549) (lf 6778560549)) (node (lf 17249067233) (lf 882782497342423052) (lf 17249067233) (lf 17249067233))) (node (node (lf 96768366002340) (lf 819750800632234030) (lf 96768366002340) (lf 96768366002340)) (node (lf 44535120437257) (lf 7896017198347805163550) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 8265105231896812109908) (lf 16040943787) (lf 16040943787)) (node (lf 3473695) (lf 17180327958) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205152082650513412) (lf 3391835) (lf 1108015262517346412) (lf 9740205152082650513412)) (node (lf 106114751783057) (lf 1116998271643877440) (lf 106114751783057) (lf 106114751783057)) (node (lf 102762974726246480931749908) (lf 6715398563727063498796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818464106941382832) (lf 135251742646390) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 936845489248256140) (lf 878297594512916496) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65424633159703) (lf 9150296708473952649232) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827031) (lf 8855256906177794457646) (lf 1827031) (lf 1827031)) (node (lf 66528440393833) (lf 96768163627016) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99517145063557) (lf 774711505823563816) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 8265096187314162008080) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 9150449851752004452406) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 882783596853772302) (lf 3195139) (lf 3195139))) (node (node (lf 15771984011) (lf 1116988373152940067) (lf 15771984011) (lf 15771984011)) (node (lf 15638077641) (lf 8265006123018195828766) (lf 15638077641) (lf 15638077641)) (node (lf 16175177901) (lf 9372063005305799114848) (lf 16175177901) (lf 16175177901)) (node (lf 3375405) (lf 1108015258624950294) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548869) (lf 3408175) (lf 1153012775078117412) (lf 548869)) (node (lf 59926403964941) (lf 1144009971319988270) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906513037) (lf 7896107270340352737310) (lf 15906513037) (lf 15906513037)) (node (lf 1941677) (lf 85221680726024) (lf 1941677) (lf 1941677))) (node (node (lf 11476770955) (lf 3408225) (lf 140753998577782) (lf 11476770955)) (node (lf 132503030833321) (lf 1144019866924638272) (lf 132503030833321) (lf 132503030833321)) (node (lf 134154714497220) (lf 8264925065921484406828) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577896691) (lf 114359611818040) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556941843) (lf 878301992559493136) (lf 3556941843) (lf 3556941843)) (node (lf 135802505322663) (lf 7084306408210998558736) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587295) (lf 7896071250339426730030) (lf 17114587295) (lf 17114587295)) (node (lf 13872496543863466164280) (lf 11811618824) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125906229436549) (lf 864783498371137576) (lf 125906229436549) (lf 125906229436549)) (node (lf 21475369016) (lf 8855401004873196158992) (lf 21475369016) (lf 21475369016)) (node (lf 7986798631) (lf 9150485880549023481910) (lf 7986798631) (lf 7986798631)) (node (lf 3293443) (lf 1071934784021905422) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3277113) (lf 7674728330355460833316) (lf 1597575)) (node (lf 130304812884133) (lf 1008913530995081268) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783577286) (lf 9371954882630858309662) (lf 130856783577286) (lf 130856783577286)) (node (lf 132507192058031) (lf 85221546852364) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11610988677) (lf 3178861) (lf 8560226106682844512324) (lf 11610988677)) (node (lf 7717953587) (lf 1080980466318344259) (lf 7717953587) (lf 7717953587)) (node (lf 15101255893) (lf 7896026213243641315372) (lf 15101255893) (lf 15101255893)) (node (lf 16443662517) (lf 936857584546742342) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302683) (lf 1008913528579162128) (lf 1302683) (lf 1302683)) (node (lf 66524816023593) (lf 8855211853688846254096) (lf 66524816023593) (lf 66524816023593)) (node (lf 843843) (lf 8855401021365870575662) (lf 843843) (lf 843843)) (node (lf 1007731) (lf 1107993268392067080) (lf 1007731) (lf 1007731))) (node (node (lf 127005338443943) (lf 819749701120606252) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940559313576148996) (lf 8855193846986918133790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227529) (lf 7896161332227578953792) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244301) (lf 1153035863346249742) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 936839987327336486) (lf 4630683653)) (node (lf 1360147563759878158) (lf 1008906378532118582) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1712329) (lf 8264925063722461151272) (lf 1712329) (lf 1712329)) (node (lf 13577312605488510992464) (lf 129752774836244) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671497359) (lf 3309943) (lf 9076861061328427384936) (lf 10671497359)) (node (lf 64324987412517) (lf 1080987066810892384) (lf 64324987412517) (lf 64324987412517)) (node (lf 2040033) (lf 9371846803936382615596) (lf 2040033) (lf 2040033)) (node (lf 69826975260727) (lf 1108013062084804712) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1581215) (lf 878296495940796446) (lf 1581215) (lf 1581215)) (node (lf 1466539) (lf 7896017190651223769104) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 7896071253637961613364) (lf 1990851) (lf 1990851)) (node (lf 141304358953183) (lf 7305649320498383061004) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 57727112241161) (lf 1080971124496269356) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036103) (lf 7084333437505344225310) (lf 14430036103) (lf 14430036103)) (node (lf 136904835670185) (lf 8855392028460266979400) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293463) (lf 891803990382395414) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 135251742343224) (lf 4765048839)) (node (lf 8781442908838841073806) (lf 963875879145463872) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309199059) (lf 8855337967672552390696) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347153) (lf 140748629696550) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1225023080250851340) (lf 3539327) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134153036538020) (lf 6198817656675055681552) (lf 134153036538020) (lf 134153036538020)) (node (lf 761941) (lf 7379508373079091216430) (lf 761941) (lf 761941)) (node (lf 135805995245751) (lf 3758260232) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29140078370853) (lf 1008893184392323102) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548461) (lf 8265006115321614434320) (lf 1548461) (lf 1548461)) (node (lf 15638241445) (lf 8855446060660679245876) (lf 15638241445) (lf 15638241445)) (node (lf 141304358904033) (lf 140746884055052) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1400875) (lf 900815593925050414) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077023240) (lf 7084369466302363254814) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1639371844329750628) (lf 9371954912317672259668) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227941) (lf 1044943972181000214) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548871) (lf 3277107) (lf 936845490522816548) (lf 548871)) (node (lf 11068532865973856059428) (lf 864790095440904244) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 129756332327052) (lf 9371846796239801221150) (lf 129756332327052) (lf 129756332327052)) (node (lf 69826572574823) (lf 10402332680) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957195) (lf 3514795) (lf 140750776483896) (lf 1140957195)) (node (lf 106114751733905) (lf 963880284506996808) (lf 106114751733905) (lf 106114751733905)) (node (lf 65426780905495) (lf 6715425585324827770924) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 17181139000) (lf 16577880243) (lf 16577880243))) (node (node (lf 5704687637) (lf 878307490117713936) (lf 5704687637) (lf 5704687637)) (node (lf 135252212596902) (lf 8264898028930557345808) (lf 135252212596902) (lf 135252212596902)) (node (lf 193520556818524) (lf 9371810776238875213870) (lf 193520556818524) (lf 193520556818524)) (node (lf 141303956300021) (lf 127555160834056) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8412526037914533249156) (lf 1008898681950502947) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559293) (lf 9150593946049359642640) (lf 17248559293) (lf 17248559293)) (node (lf 15638257863) (lf 8265105215404137693238) (lf 15638257863) (lf 15638257863)) (node (lf 3482023) (lf 738668407972724750) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3473723) (lf 8781587017975575740452) (lf 1335443)) (node (lf 8707655931444491223180) (lf 1144013272338382900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130856783495310) (lf 6420241649148895789096) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718443) (lf 140747891376140) (lf 17114718443) (lf 17114718443))) (node (node (lf 25839664226315) (lf 3309935) (lf 1153049061109858372) (lf 25839664226315)) (node (lf 12282405043) (lf 1144030862041055299) (lf 12282405043) (lf 12282405043)) (node (lf 15101255881) (lf 9371765739143089799212) (lf 15101255881) (lf 15101255881)) (node (lf 16443547861) (lf 1062958374113345606) (lf 16443547861) (lf 16443547861))) (node (node (lf 156134677839884) (lf 1080971122617221136) (lf 156134677839884) (lf 156134677839884)) (node (lf 499763) (lf 6715398548333900709904) (lf 499763) (lf 499763)) (node (lf 1892581) (lf 9150593962542034059310) (lf 1892581) (lf 1892581)) (node (lf 16443613373) (lf 140750776483848) (lf 16443613373) (lf 16443613373))) (node (node (lf 127005875364007) (lf 864785690951942188) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495621) (lf 6641602572536254922782) (lf 13490495621) (lf 13490495621)) (node (lf 66527500509225) (lf 9371900858127027437632) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375377) (lf 96768029392916) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 140748628885542) (lf 13221798021)) (node (lf 131403519221931) (lf 1144014371850010678) (lf 131403519221931) (lf 131403519221931)) (node (lf 16174948553) (lf 8264952085320225423400) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792527921232) (lf 747687708499165220) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 11745222795) (lf 3424633) (lf 1153056760375722092) (lf 11745222795)) (node (lf 64324987297813) (lf 1117015865977405536) (lf 64324987297813) (lf 64324987297813)) (node (lf 761939) (lf 9371900847131911159852) (lf 761939) (lf 761939)) (node (lf 113039213253971786519593014) (lf 1108015258960576620) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1843345) (lf 810734798842003486) (lf 1843345) (lf 1843345)) (node (lf 1548349) (lf 9371756716550672252944) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 9371810779537410097204) (lf 1876069) (lf 1876069)) (node (lf 1153061708850118878) (lf 792724803277864972) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 57728185999369) (lf 1144008871808172067) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 8264925058224903012382) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150634525732254580904) (lf 8855401035659521736776) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440925) (lf 108863462883350) (lf 3440925) (lf 3440925)))) (node (node (node (lf 108862792384647) (lf 3490133) (lf 1044943977013116998) (lf 108862792384647)) (node (lf 97318524526761) (lf 1008911876090257472) (lf 97318524526761) (lf 97318524526761)) (node (lf 16309182611) (lf 9371900844932887904296) (lf 16309182611) (lf 16309182611)) (node (lf 141303419314353) (lf 108863463579718) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 97316511015053) (lf 878288798419763216) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508531) (lf 6715326490739862650896) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510338079) (lf 8855247898978539700270) (lf 6510338079) (lf 6510338079)) (node (lf 135805189939383) (lf 127550328324104) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 55528894341157) (lf 1080950779504255006) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 7822320286348798918672) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 9372026952319524274228) (lf 16443547845) (lf 16443547845)) (node (lf 17249018049) (lf 1153055654421626892) (lf 17249018049) (lf 17249018049))) (node (node (lf 7181033515) (lf 963865983540641827) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147973) (lf 8264961087021922041886) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873069) (lf 8855446079352376918102) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211559) (lf 1107994367903711254) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1098975077108449316) (lf 1106053)) (node (lf 97318390292645) (lf 900818886352986164) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730823) (lf 9150539910550412492830) (lf 16040730823) (lf 16040730823)) (node (lf 69826438291503) (lf 114359611817992) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3020005381) (lf 3309923) (lf 1108013059601662008) (lf 3020005381)) (node (lf 8855301943827497320616) (lf 1080973874818842696) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134471) (lf 7896017206044386557996) (lf 14430134471) (lf 14430134471)) (node (lf 66528306159701) (lf 936856485035114564) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 47832446984211) (lf 954842291477438480) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339772813353) (lf 6420241635954756255760) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 9150485876150976970798) (lf 1843423) (lf 1843423)) (node (lf 17249018103) (lf 17181310984) (lf 17249018103) (lf 17249018103))) (node (node (lf 30239724199943) (lf 1080956280485314600) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 9372062961325334003728) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 9371954895824997842998) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 96766553161742) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1153049058962374692) (lf 872488965)) (node (lf 1433647) (lf 864791194952532022) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 7379472340983537303592) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452463) (lf 936833944174329870) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750411) (lf 3482023) (lf 1153035867104346182) (lf 25840603750411)) (node (lf 16308953267) (lf 1008923970718318659) (lf 16308953267) (lf 16308953267)) (node (lf 15101239497) (lf 8265006130714777223212) (lf 15101239497) (lf 15101239497)) (node (lf 2023543) (lf 140750777180230) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 1116999919636250640) (lf 1302559) (lf 1302559)) (node (lf 1414197357230571562) (lf 7895990169053459496976) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 1876131) (lf 9372062977818008420398) (lf 1876131) (lf 1876131)) (node (lf 17181802684) (lf 1108013059601661960) (lf 17181802684) (lf 17181802684))) (node (node (lf 8486322021408760414342) (lf 954857684640038947) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 7822194193255813709854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404841) (lf 9371909865326282195008) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522833) (lf 11811618836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 1153056755678101542) (lf 1543577607)) (node (lf 105015240155279) (lf 900825483422752832) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948553) (lf 8264961092519480180776) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 1044925283906158628) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745353871) (lf 3219847) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025196665124454420) (lf 1144037463741677664) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1007699) (lf 9371909854331165917228) (lf 1007699) (lf 1007699)) (node (lf 136905775538359) (lf 738667307118723080) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 319523) (lf 864777994370547742) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 7896026197850478526480) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 9150485879449511854132) (lf 7315693637) (lf 7315693637)) (node (lf 1148553160883421374) (lf 1044931879969292300) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 128104447402149) (lf 810743601377476654) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 6715425577628246376478) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960523) (lf 9371954905720602493000) (lf 7449960523) (lf 7449960523)) (node (lf 3359007) (lf 17181310998) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740061023700435124228) (lf 3490135) (lf 1071984266475061352) (lf 9740061023700435124228)) (node (lf 106114751783081) (lf 1080969471201927232) (lf 106114751783081) (lf 106114751783081)) (node (lf 12544308438262509879364) (lf 9371954888128416448552) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445818464107210014896) (lf 129754184507500) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14026940557) (lf 774708755769425936) (lf 14026940557) (lf 14026940557)) (node (lf 30239992635415) (lf 7895918111459421437968) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 7822239238048180518958) (lf 1843423) (lf 1843423)) (node (lf 9150697582724241866934) (lf 936838887815544840) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99517413531813) (lf 1116999920575774750) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 9150485859658302554128) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 7896071254737473241142) (lf 7449944167) (lf 7449944167)) (node (lf 9482770504547611443392) (lf 747675606019391502) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 15772000427) (lf 1008901980485607470) (lf 15772000427) (lf 15772000427)) (node (lf 14027399365) (lf 7379562407478526738462) (lf 14027399365) (lf 14027399365)) (node (lf 16175177957) (lf 9372026971011221946454) (lf 16175177957) (lf 16175177957)) (node (lf 3326247) (lf 1107999865461932054) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1044925280483213348) (lf 1597573)) (node (lf 97318390243469) (lf 963877534721294388) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845511) (lf 9150548917749667250206) (lf 16040845511) (lf 16040845511)) (node (lf 16175194347) (lf 17181138952) (lf 16175194347) (lf 16175194347))) (node (node (lf 11610988683) (lf 3211625) (lf 140753863868472) (lf 11610988683)) (node (lf 8855301943827363070096) (lf 963886881576763476) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16577650887) (lf 9371756731943835041836) (lf 16577650887) (lf 16577650887)) (node (lf 13724918087124272316468) (lf 1098986069473263684) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10256777031044682629126) (lf 963849490866397200) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524279136297) (lf 7379472327789397770256) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 8855392014166615818286) (lf 843877) (lf 843877)) (node (lf 16712114409) (lf 127550328602632) (lf 16712114409) (lf 16712114409))) (node (node (lf 88859811084653856798556166) (lf 783720904101576748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 7084306415907579953182) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 7896107289032050409536) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 1107982274886811662) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1098975077242667046) (lf 1409392645)) (node (lf 61026049777679) (lf 900827140072210486) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271052884049936) (lf 9371720700947792756776) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1974385) (lf 90170355646484) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387275) (lf 3506547) (lf 9076843033735778336848) (lf 96216999387275)) (node (lf 31339638579237) (lf 1117010368419266646) (lf 31339638579237) (lf 31339638579237)) (node (lf 1745097) (lf 7896107278036934131756) (lf 1745097) (lf 1745097)) (node (lf 69827109511255) (lf 1107999867945271376) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12819095695) (lf 1144021517400522768) (lf 12819095695) (lf 12819095695)) (node (lf 1548443) (lf 9371729694952907980816) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 8855256909476329340980) (lf 1892515) (lf 1892515)) (node (lf 1720444884832141422) (lf 96766418649100) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 22542605918217) (lf 1008900885470511148) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 9150359766565317345310) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899561) (lf 9150666030031676768320) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326229) (lf 891802890870751254) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 127555160834104) (lf 2617368583)) (node (lf 131404458746023) (lf 954868679756505152) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 8265006128515753967656) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 96768164585510) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 44531361898509) (lf 3408255) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098981675319574692) (lf 1144046255204073539) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728667) (lf 9150666019036560490540) (lf 1728667) (lf 1728667)) (node (lf 136905775440055) (lf 738668406630367240) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1368227) (lf 954849988058832926) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 9371765723749927010320) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076773038304034852) (lf 9371900851529957670964) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 17249067201) (lf 891789696731381772) (lf 17249067201) (lf 17249067201))) (node (node (lf 1044931881915957412) (lf 878301994572759086) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729259970569) (lf 8264952079822667284510) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857723322538) (lf 8855401042256591503444) (lf 130857723322538) (lf 130857723322538)) (node (lf 3490079) (lf 891820483057057814) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205152083120300038) (lf 3440987) (lf 1108016362028974190) (lf 9740205152083120300038)) (node (lf 132504104607919) (lf 1116998268757762112) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916741) (lf 7084333445201925619756) (lf 14295916741) (lf 14295916741)) (node (lf 9445818463007429755056) (lf 17181311131) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1543675923) (lf 810737552788455440) (lf 1543675923) (lf 1543675923)) (node (lf 11437512781245968695334) (lf 9371657637358869921808) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 17114587351) (lf 9150404811357684154414) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393785) (lf 91263223513096) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 125906229469349) (lf 878296496611885096) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223011896) (lf 8855391997673941401616) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986864231) (lf 9371810780636921724982) (lf 7986864231) (lf 7986864231)) (node (lf 3219847) (lf 891790796242731022) (lf 3219847) (lf 3219847))) (node (node (lf 8633859947400709554314) (lf 1116988376039227438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747652) (lf 8855301933377975222302) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175177901) (lf 10402881556) (lf 16175177901) (lf 16175177901)) (node (lf 3391789) (lf 792724804888477732) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p42693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c22467c35507051e363c688ce874f0e5c1d34ff191aa213a7f7c15502e53fb61ef8b089fd70e5c2a983db074d3fa634484e0808b0b242aa804502e93f9e19587ed11aa208a7f2c1f3011203627efc6b30e693f6e28081429fb3141c1bd87549f9f3e1c2874fc9875610327e3c4ff0dda1d4a7dfc6af0d4a15327d6c7250d7e1cf27c5c5111f0f0e147c2c88d111e20fa7c1c1f304e209a27c0c4e30a153dfe35587389ef70dbc3aa4f79892a44d43ed4f778a0618bc3aa83430bbd3dd639a87370d0e15a42a64e318f321dfe00a877f0ef922ae28887431143438c442478586f21d5a1f5c56703ae1732039c55502e50036071805700b601541f58fe51efe003420e8fea801b015c1f5805b00a601647e38fcf00aa3dfc129916f1fce057c0718fe500e6023400686fb1fb21c0c38087851fda3fc47f78519072219cc3bb859b0e5606e43768413090a132a3c2c05700b6014c02c8fc700aa3dfc129916f1fce1c0c7f68ff107ee3f7c3958fe90baa1904455400d80ae0fac02d805300b23f1c7e780551efe094c8b78fe70aee038c7f280db001a1e147f8482786ea1d423c2c3910ce60a72006c05707d6016c02980591f8e3f3c02a8f7f04a645bc7f380e31fca38c4038807301b6003400081d51f7e3f642aa85b3113e22843bf87850fca209c0b9832d0402082c1be829b0cd63fa21f5c0e300e201cc02b805900aa014c1f58fd11f023f248ac815f0b3a45bc0da8ff303aa3f047ed8f771eea108c7fa4f778742014c3808ff7093e0f2c1f68fe1225e3eb27bacff30aee15547ed800d000216cc44f877f0fca05d41648fac87d7015c02c805507d63dda3f5c72b08250fae1f5805700aa106420b8f8687d7167402b805500a63de41f5916f0fd610647c547eb9ef2014c0af859d07d606d40ea916f1c6201c403980db00ae0154006800108323e0c7ba8f7b0aee15542d9889f11421dfc3c287e5104e05cc196820104160df414d866b1f090fae7bc859d00ae0154029825307d61bec3f581a322ea3e2e7c18f8b1ef545d633883f30ba13e2e1d087011f160fc4894c49f07951fae37d859d02be06dc0ec8f830fd63dea1f5cf7904a61674038807300a60fac0d183a107e20f2c25a8c6887d73de42ce815f00e201cc02b805500a60fac0db81d922523e0a7bcc05700b601547bc5173890613828b8c50902a545be0af859103b206d2897c2c9225d148e36885230b6545b6157830a904b458c4124f8984020a6a7bec8ad104d38c617480e300e201cc02b805900b60154029800d00023e247188fe51efe3f7c7e78fc704a6057c0dc81b10aea166c2c881d51fde3f9c7df8fd90aaa1c042d9889f0efe1f940b9820b08063fa2718c2e900ae016402a80531c623f447e49159228138c6174805700b201547bb83eb8742015c02a80530b3a45047be83eb0796106420a8e311f9b125c2704f7d9efa3f328b4c39f22d145ae1cf815d009e00ca8b4c447076d459e46b87baa2bb0d740a94f899f120ba4071805700b2016c029915d1fca45047e4515d9f120ba4038807300ae016402d805322ce3f1c0af81b90b36165c2c88fef1fd63f9c8ae8fd8a2cf0ba47c4805700b2015402991411eef10647bb51658a3a054a8b1c8d70fc945763809128a2a31a1c37b4f8985d2038c038807300ae016402d805500a645448ac915d0832105c7bb8f8702be16740db81d91f063dec89486fb0fd71c043818f8b1f121a1c24f86f68f171e2c3f5408b8256022a8b0c0db02a5457e128824b06994546071805700b601548a8515d9efe094c7e3515b8aee15e483f51599f02094c7e451578b2a16741325155889210328a3c17900651f5e8a387d6a2a7182413447958fae1e544428510a2a33f447bccfcf08323de27bec2531ef9453e0dc85970b361d5a8a6c15f0371452e4438512a29318ec06b8268a28f2374442514583e609a28a1c5030c761d528a0c15f0b3a06e23d3c8c50f4d44a62bb91288f7b1ef4088513f915a1ef2455c00f0002155c1d388ab0bcd20662fd860719b11e4e3c98818a27b0d9439b484591ae211289dc59d036d22ae45588c5108d44e6442887391ba21ca89bc7cd110d1ffe46c87fe90ef223c43b51358f1a21d2899c6010a9944c613b8392a25f003c00680010aba0e9c0ba884b9096220c3f4512d86be445a895c81511a21f3a894c00f0002154c1d385b3108a235c44f51278b5644960b39010a24722d4325512183e6099288fc58d0b91174e0f9860502f608b22e8c5d10a5e174a88ec5930de522d646d88dd11651e3e3c788b4a2370c4c1a3826ca23305840b1834ca22f07cc118511586ce181c39c51138f1e1ed4073511190721f3646c87cca21f05dc1b1822aa21b20e4409c8d91025442e1d184e0a213118423d510788c21252882c0a7030608ca881c2af220307cc1b1834ca1ff0a8c18050fd8ade0eda87dc7e321f323543f650f7a1be0e1a87ac8e711270e04420c79310811dee3bd88930a5943c68788742a1e7091c878c8e3101322dc404480591ba2012877c17d03c143b61c290eb827a43a641b90e791ba1f5a872c8e50fbf223c3ef50e391ba236a870c38521bf236c46e8836a1bb0d541c2809521b720fc09987918f221f4a86cc0950266039c3e688d90f61435e272835502611456277813a8a2714542668512a1ab177c869c34b09c1) (q (ReplayFast.packedGroup 6 0x1a0c37f883511921b42196c473090a3ec481880ff23b101c68158071065a01b4801806b1f223bdc0298017004240746a881c323e21c6403e90330f3e478403f4d51a00640747e0900f1aa2161c2c19033205e19648eb51ff8b1e47fa8ebc58f07ea127c2e4853323ae1bc26a8c1c305e2403c0ab858f2302068406d80dd0fda3d2446a879700fa00f4813856524020fbc2e4828701510cb6038832d2055215634386f09093487c90647bd8a3e461a196cef720523f04196901d00a647c41fd84c9096612fc8138d5123e240741cc80530b223ec407f87bd2066123c17a88548f7b3ec480e922b2452212481888ad059a11d43de522b9f6248a4818855b08ea0ea2914c5630d0e1ad437b9227855e0eee1b282dc865b3f0477b9029065a407402991f10776354680181c300fa45fc91243bba03a16448e29031201e3ec417182cd07761c6425a9033091e3542196c1bb1f823bdc80e805323e201f43cf88830fea0cb4912c2f123f101c60388ef6a277057c89d520380fe1a0c36892030fed488e370830ea4430e7c1db521f817a470c42947c18b1a172a040c8d50f8101c68158071010148662c7854f03b2481c9009218a43b0bc40d05219a05a155c81340718f5a01c203fc15700fd483e02d9212a3df0bc47e0518d91ae1df4111c08f002901c61118071231947b607f812280e3088c03881bb201e47b41fa83baa3db47ac817859102be06ec0da8237205247b49078581243240b2111c22300b201548f7900287770ef42e84223a3e2088c1dd9028a3df403c1df8f9087770eec03e43bf84a645ba111d1ef044600f41df8409204d486e29e853f006547be02d91ef206640b490d90031f8248561cc82fd239247e442bd1e110ad088e8f7903300b6088c90a521ba3de40cc2c2805b201e45bc8f58237241e40bc90cc8570baa220c457861b0c321cec31f90350722146c3bb52158b0a461a8f7d1ef242947fe2b291fea42f1284270521189fa13828f7d211200601648f79212909f4624111c223109d48469089215a05244a61d0858d07ea44a2908c05b2422484e8f8807ca423016c3d0883510b2403c907d1eb205e48362c09186a4171b4c2a652098a061d5a903c1d90cca172a183c305060e0d328eec51f22f90cb68ee9002810340ac040832ca40b0fbc2e65203906a23228f6c561037647b20dbc15f036d02063d68080a403163c1f785650b9d020604081bb07ea17441de900ea31b400c0e1901c8007000c05e47ad8e4240d2040c08120390ef63379034810340a402d83990376070c801900f02be16440da91eb04a608dc8178f910b020ef4427885311aa23143cb87ad017a000c03c407f8b0e4632000c07f000202028ffc3ef0b9147f681882cd1f6147b62e5866120690cb681591ed065947ee3e687d8a3eb07ec1a651ed9f82015c03f83bb8f2e23543e0858f07420fd41e5849f20663f041dd82f520390eee2c783a107ea0f2c7e080570912048c07f8fb0865b40a4815805b23e201ec3cf88830fea47b417491f92006164419686fb0f4220d442c83991f82472481991f50b0240bc81a87450caa47ec0d185cb0a660eea8fdc3990c7a15041ddc3bb09121bc28fcc1570b1206828f6c05b23e201ec3d0883510b247b48c49002a3ef475c817432da3e20cb481991f38b0a45f2196d1f32006016c8f8807b0f3e220c414871923da0ba480e832d06fa47d42c0902f206a146c3a286550eed47d68f8917ca3db16440af91eca3e7016c8f891ef00f547c601c8fb0a303055c178918100fd47be3d0883510b246228f6d1dd036d47ae12a916ea3d30bc438182cd1fce46fa8f3c017004e15bc24283b6a3cb476c03e422391aa1e5c03e4219844608641a651e3908a21428f0c8830fe9464e2c987452326477e2a0863ca3bb076480751db8f4220d442c9186a3b30b3408851d78e8a40d28eac3990775474e2bc81cf0da20cac34082bd0d694746343856f0a9921568e48855024543f61cf90fc800b015c091800500f9473e01e807ca39b0bf48df51cb879a0fb42d98553204d0efe01d80371e91047e1cc83bf023e21568dc8854a393161424783bea38f01f4188c8830f3d0c3e1878341062147162b1871f0b9d01160aa8044a37f055c8df51c3918a1eb28e0c1570386067c8bf807ca37f15f403181a0a37b055c07f82f1034246ee09187f3237322b43e242e782fa0b8e173833b05c546de872813aa27701b489d51b58a0618a43a7514386f2450a8d9c3f90aca17228d8c3750ea546be36e8826a35b05740258188a35713bc7e751a986721d743aa4801916e20028d3c1e9048d46962b98190a347021405451a186e20c228cfc52f233b14c431e50f1848e1c94878519b906a22920b9c1550082082c0b946f9810a036237ac6f50a761be20dcc15f0b3606e27c1c36b1f0546664738833866e210c419519786024656470881f91a2207a8c9c5930e8a1bca8c8c4670d25230646b88c0a31f05840fa8032a2fb016c8be518d85e606828c5c0250a9946262c4918787320ef23a5c2590e9618f28c2c2af0699460e0af85970a9946060d0917fa1f21e5a3f2c7e511ae1e628bec399077a01ec8bdc84f11aa1e5a46dc8db11ba21a28bcc1f304c521b6468886ca2ef18ec06c8428a2b3153434684e0a25f0fec2e44ff78b16172a7fac337106e237441548cd919a) (ReplayFast.packedGroup 6 0xea27edc50506e6050a3c0c781017919be390866e90af0bc442b4fc78caa17227e0c58d0e2221527d8cb5b02322e1a3c0d1c30f01211e43388469f5b15ac208466f8cde17427c8c50702853bde8dc801491bb0dc488d47bd8f7a0e9a46cc5530b6123262ca83ca90af232442b8ef691af16fc38c871f0d26153246ac3710615234612a88c58b2e06d245fc59d079522f62c783ca917702dc3bf48b789ca143a08fc065023d22b602c91c09137070c8c0489986b643621dec5930779225e0af914e911f1584903488d873e4742441c067242922061cc91c88e9719743a5407382aa01ca43ec4f11f5921ee2b2912e82e305540b8417582aa05d2421c31521fd066e0ab819a833f055c0cf419d82ae067239fc7250e7d1d0639287408e7b1c9439e45d384de174a3a1c7250e851f8642187e08fab210c3ea47b790861eda437c88f111920d6447886e8f1320d43c447a1906a1e82407c883101d1e1e44187868f8f220c3e3485d916e21723fcc8b70ff11ed645b87b490c32344430485b91a2216a40ac8d11029217e46c885e8abf23642af482d91b220b23fdc8d90ff520be46e882e9037237440d4783915a1e0a433c8c510cd0ab646b82ac8f4b235c3d2477991aa1de2342c8bf0d09218645e868490bf22ec342455f9136157a296c8990a5920c644b852c89b3220426c482f90f61362416c87d09b110064308400901f217c200433790620cda406c82f066d1fee4168336855b20341564783901e0ab20f8c7fb03e100563c180148f031e0400a47798ef200523c3c78700291e263c480149e9301849064ef780ce47e262ac15d234905ce2ac81729193019c8c448b189f246a2455c1271fb501160e5804487d716441f54105825204120ffc16103fd06d60af81b48367057c0d9419182ba06420c7c15d031d062e0ae818a831b05740c641b182be06c21e5c3a107950aee0b182ba88e30e8c238418982ba06220a1c1270285088e2818222877f01a41df487586ea3f1a414c06d22811fde1a3834306151f4e019853d036908d63558776845f08bc19e82348f9318b433c47bf810602f23cfc37122051b463e98337111e20c2341c8350fed186e0e288b08b0f164c45545798b2617642a64011838a47a2002c0111dee00140e7901c891b08dc05e407f8a0a109a002cef70f3e407477b8fb1007200141e6801107be409c1ec902910ea3f0407f807f0912127c819857905ea1efc09187c90f8e20d444188c910521b4434190310ade40d438e91d280ff00141e680111dee0f64814901d1f620f7c8138fc10b0e0e7c2d083cb0aea16642ce9033061e400c0f082f500fe46f430d848b091a131c2608c5718aa138c28688a588ee221c435c8d910d521d61cf80110e061c04818903323ce127c2cc83ca90b344441bf45238a0a054a1ded1df0de1001677b801110b20ef4244849f20663f0480e870105ea00142bc852287530e5c1d443bd877a1e7c77b43bda03a0ef49098ef6877b3bdc1de879f80ae3f020d0c15703410ef63cf88830fea1e8441a88a510b20e840088fc110ea22c4801806d0b3a0ef41e590330af2472a458c1570afa48721dec8590b323f0443a879f110620a43d08835114a0e84807801100da0f2c8e58577205e09548a082e906560ef445891fc90eb1e7c44187f50f4220d445283a100221c0c3809031206640d42cc88751e920ba481791bf0aee400c03683cb07da409c2a985b10c821cac816485990b240a27a4c0110df61c0c81888b1a06a1a1c455c7450de1216677b805b10b220d43d0920e90ff037403d487580221bec38186f70d0e40c242cc85900221fb62bd91868a4722944648522800b20d43d087c900091eb606780328c3740741d080111f82161c1e585990b3a40cc187870105ea31622c3c01100da479c80191e92061128e24884d910ea234443f43bd8e2e40d21dbc7a1233616c2196d19b0f41088e31d878480e3128c90b4003800601da008d02b0f5a0044801901d1dee0164111902b077a01ac038856320620cb4819807f1f610cb68158561205a14cc80e8fc10022400c1788f9103860164111858f093e1bc439d91f702ae160c11f85d503420cb430d4071a03a3bdc11183bd1f82004480182f100d63e440e1805902ae40ac2c78071079a173c2e481dd0c7e1964332902f205a160c11f85d5076e06821dec0112006407477b902b0446163c1d08071079a0f2c24491ef077a40c42c391292065161e0e180590b0e1bfc90143bd844601c41e6902b0b1e00442b185cf0b920ef40ee457f89da22aa008c7ed1dee40ac111806d203a163c03883cd07420f2c244912920663f0417a8057201e48640ec91eb240217448e2902f204e19948188397205a1a0c37f857f002122a61b4830c80ff0b3437f807e912b235c454422384461fb63d6902a80ff070c1798fe700fd1eee05e87a991aa1ea23bec05b01fe0bf424791bb23f1088e1118ef6876f1864196c7f7106a22c2111d029112a400c7e0902b00e20f4c8138565073e40740e191f100ce055c1cc83cd244a1fbc3f688d711aa1df43dd8797065a01dc1db804d1f623d2407f82229aa3140c8854895a056164403883cd201e07642e78565204e0f4c77b482b91ba20ac19b40118baa1b4446188c911ae20d444a87c90a5a004409147c58f8a22b43ce47bf85ea121419690310f7e))) (q (ReplayFast.packedGroup 6 0x209606e916e8fe7000c8638f3b0fe60f841ef91e08fe73cec3f980571ff91fce00190c70fe640e42aa88250f763cec03e879922c605d484d82c91f751fce41287bb1e761fcc7d4805500fa1fcc7d48f7d20f91fce076804b0fe53df679d80550096000c86390cb0f2e0c4487c88a31efa41548bac23f23753df68658003218e15dc3dd821f03aa06342a78571213616cc38190cc904b3cec3fac0391f751fce8d1821f20f9000e001907c8ce3219c3cd466f8ac61c6c2e440f980ee3cea001c7bb2196000c7b680f903b6076481c909b20aa160c79d80370fe63eec337922f00ed19be164922b1e7600dc3f1809502e1125e2c1803701ba45fa07cc0f90cdd0fce1e9918681f303e481c83f3079a3cec0018f6d006e1fcc3dd90cb01c601ec3cc884504a23df485842518aba0e9a07ccf3b00063db401b87bb04a203e42ba858f217a1fcc8f28f3a81f3159c07c90c30ce2173407c83f3a186094479d80031eda00dc3f987bb21960fcc85e858123c903e607c80030862103a07cc25101f2159c0018f6d0f76432c79d84970fea430c07188251efb0fbc85e8b098b021052412c5cd051a2c223fac67107f30fe42e6449784a2000c7b687bb1e7615d42c78591217a415420a90c307f2487a20ac03701c645f2128c3cd0cdd03e62b3818d0316005c07c90550b2206d40db825106570abc18640f98ace063402790cb0b0642c40018f6d0fe61eec07c879721f2067c11b823f1f52103c33880f381e60a6207ccf3b006e01f403b83dd07a60374861916f2179000e79d8497000600d401d92132071000e00184970ce203e43f987bb21963cec19590550b061fd43cb807d079a486485e858f083217347d48567047e40e420a819e8feb432c2c180030fe61eec87c8ff1033e08fc7d48419217a48648c3432ba136000c24b86710fe61eec8658f3b0b220efc7d487f500fa1e5c3ce8ff11efa3d2485e83f322ea44ec1f585cd0df60ba481c856306560b2c86647f58b220f3490c85d107d6173485e86fb2072153c2b1913b219a0ba41658175104a0caa3f9cf3b00b2015482a83bf1f51125e86581d920aa160c79d805903b640e401d800301f21eec20a819f047e3ea420c90bd2432213a20acf3b00761fbc3fa9163062201f41e69219217a3cec01d8ecd082a101427090b1092e157445e8fef0042005c10080a880071eec8658f3b2186000c0ed81d92072426c82a803b0b06485c1e683dd216201342b292211f7611cc7fe80ff059247f4088913f0fe5485e865800303b241542c18f3b00b2076c81c803b21361eec9194f899f1205c2001d0c31e76000c82a83bf1f52038490b8f3b077e3ea402a85910f76432c90e90b1007a01ec3cb8ff11e9242f41fa866ea43b01342b283fb244213042e752179e760f341ee83d7216242f4026856524424804036921680071eec8658f3b00b2160c90e8fa901c208fc0cf87f10fea470c1888002a43b432c2c18f3b00b2426c3dd921d243e48a485e83ef216200f4919c07d245f1e5c915d0f923fa3ff2914c7bb10ae3ff290fc19321363ff418782f118a5487679d83cd07ba0f5c85890bd009a1594910922b00d6485e25588bca41f159485851d78b060164070917f847e01ec8bf819e8cdf19bc86747bb9e76475c90790c7242e1eec7b6804b243d485e00b801b00323cec83e921d21620f7490b86712185487679d916b243d485e1e681bb1e760f4c85e858f0b9a426c2b381c920711eee83e920f218e00d400b8f3b0f7648a28b7c4191f511eee79d83bf22de3ea411b80550106037403c87bb0f2d483e9178f3aa3af432c79d92171eda483c918921d20720f340dd8f3b1d9a426c0e1907d20aa475c1f5806d0ce242f41eb90c2a43b487479d522b9e7648048ba90b107ba430a907cf3b006e483c85e922b1f52015406e80790f321e5c3d287a924623cec06e808300aa48cc81c81bf20aa41f4036848d22dd48ce79d80370376159c0c68201013148ae79d92332456431a919c06b03763cec0e3905520fa094c916c59d0369483e79d920f1f5248b4918d0c7245f073c84d522d9e7648ae83e83bf24534154912c1c32135483e01b80dd241d45ee8bd9186a42f3cec90b921fa07248760e4909aa4333cec1eb83d323c1483e02a920ea42f426c90ac1bb1e76073c83e90c72427087c8f7520f9e9245ee8bd8078a41b1e8c04c5207a30e478c1d35203808e0b240ba51fd80c60bc40d051f98ae2063a8fbc2af06e20c328f8c363222d47be2b3818ca3d3119490851e1a186476620290b09f8f162c7e351d78b22159c8e9c1b7036a063c3cf818ca3a315cc0c751cb8ae606328e4c4fd085947161c890cea383197486751bf843e02a28dec3cd07da0fc485890c30c8a23628ddc57d038e067a8d4c5ff0cf1469613085972299231613088c4a3370dcc186446f88de1a3c082518981fe04728c0c39102a5453e350854ca2832214287486586d20e4a21fc043087d20b6400880c8f7b143c4168886887f10fc4328863108a3fc43de512f8c8a405288dc2af05b9440e2cd81b4a1b30adc8c8503583f61532819c4db085940c626e8428a05f14140a1502d8b16158432885caa05715842e5502981fe047a813c5630b1a1c442e5501d8f9a435a387c1150efd161e343870f0b0d403e2a887030b65400e0218fea9fcf0cec18443a98ab6) (q (ReplayFast.packedGroup 6 0x1adc187520583520c228f5c4f5118947962d5870aa3c3064c17f51d9903e1f6a8eac59703653db636087411eda1c1a8e2c5931ee947068718742a37b11a408251bb837e40f28d2c7d510e1234e42088d2a2ff1dc484d51758d7e1d028b7c5ab0c9d448e0bb90cd219f1cac11650cd82ee0b7a865c69505c1431e0ca82fea1870d0417050bd863e417a858c069006541f6309907ca13717f439b507da2461d0a82ac80904853d2639286cd05463d2281cc74121ca04f27fec5930de13f367f486b49f771b043668df49f530d1c1164f89868608b27bec08d045d3db63c688e09e93466439e4f3b89021382767c11906013b363668740918b1b043a048bb854620aa43fc10f026921de2c881b2909f21dc47247f58ae2062a3f2c6b70619197e0d182628a3f159c0c5418983160624297801703690efe2b2920480f3480c3f2800080073cec3fa800300f2108c85e8f3b083a430c1eb907d10fe01e41df90550cbe147c0018f3b0846213c85e465f800601e432f8f3a90ff01e40018f3b10fe197e02d865e90ff01e4001865f1e761fd479d90c707b215ec8ed887e87d70fac1a648ad80d2469243fc51f00fa3cea412c55500761e643cb916321f201cc0ba91bb06ae07a43d240bd817a01f23d2c57d00b246ec3d281a08fe7201c12347a585461c3e12388091019197e21190bc875311d41d4451f80f2000c0dd861b0a3e415230dc0691189147e9128f3a833720ac3fe821281f3105c208407980f2415479d8fa900aa3eec01c909b038603e406d8077025a3ff20b8c04b031904b63cb808121f21e640ab91fd05e203fc293819b1176462207cc0f9238a41f207ccfbb1e76426c03c9055038600e47d480550c36147c07c90c301c201dc3cc879722c643e40cf907d046e197c14d8201025a05c481c465fa382000a096cf3b1f7600e403c90552136070c7d4805501c201dc3cc87a50402087c7b68083013103e630d85250a3e3eec79d909b00f241540e1803902ae3ea402a8ecf0cbe41f407c807d115a1e643cb82370472458c87c829d0536068410082eb02e240e410f81771eda020c06e877f025a041c4158b430cb320dc1c24171859205c207cd07d1f76197c30d854f1e76426c03c9055038600e47d48003079a1964863858b01f217343cc879703b6458c87c90390e1e0b2411b8f888cb30f342a785530aaa154485890391e92433230dcfbb1e76426c03c9055038600e47d480550cb2430c3f990c70c3601dc03e80dd07be47647b6461b80f241543f990c71e76426c7d480550f2e43e430d8ffc8fe71964861907d1f76197c79d909b00f241540e180391f5203e43cc879722c643e43f982370e1d03e679d8055000603e403e80dd1eda486443f470f80f2415479d81c31f520154001819f0b1221fa32fc0030cbe41f232ccfbb1e76426c03c9055038600e47d480550006038403b831111461c3c31f907d0cb2431c2be83e10b611c3e83e870f218e3cec7dd803900f2415484d81c31f52015407080770f2e43e43cc91630fe608dc0cd82f11ff91fce14e829b03b608047f790388e1f3cec7dd803900f2415484d81c31f52015407080770622228c3cb90f90f32458c2be804507c246ec0d0903920fa16cc11b829d05360c6418e8177168515ce2b988248a531a2c15d448d8ae6013c8e9407980f241f20ecc03722f901e60018fa91e76076403c865924610fae2ee81fe80f3000c12a8597037606d403680171e7648c485e83991ffa06ec79d80551d9a426c0e49039242a3db401b808301ba01e43cc87971fe21ea48c391d5017614a438741d98006165c7d4848d218e47ac0ec865900da42f476687f30f32458c1f58f7d09923fda7becf3b0a9e159c2b18f7d20710fae001859703b2196479d83eb0b9a40e42a785631efb00ec8ba81749d9b3cec1e683d3241e1732246c0031f523cec24687f307c20f64861887f882e42f23f9cf3b00aa10547b687f3207200ec03e47f39e76075410f804b031a15cc8e790b0891b000c12a85971e763ea402a87971fe21fcc81c81d509191fce3cc9163213601147dd47bb8a8214c435a448d836a01b485e83d90fd9000e0018ffc81e7094c0794415806e015443f40bd801a0002001cecd1e761fcc7b680370f76015c03e80bd20723cec02b8ecd0fe63db48658003218e15dc3dd879906222114451848d218610541db9003217a153c2a890b1219a013c8de848524411236246907c9e931214412c04f244112363cb87a91fe243e405e90391e76015c76687f31eda1eec86588251f523d2404180dd092e42f482a8fcd0b3a075424681b4904b1e5c7f88ecd2196000c86385770832461c85e40bd9e76015c76687f31eda432c00190c70aee1eec2aa83b7218602f485e91db0f763b3479d87f31eda015c01b807c876f00dc2bb80e30c8a0edc03d40bd9e761fcc7b688250006431c2aa8f3b00ae3b343f98f6d006e432c2bb87bb00f61e643cb831122c61ea445180730b62080483e863f219e10647d48083017a08dc07d839105353b367fe87f31eda000c8638f3b07c2430c1ec90bd1efa00dc3dd805700ee3cec00190c707b242f4766879721f23f3424d916ea2eb3eec16790cc9f9b000c86390cb1e7601b40358fcca2df3cec00190c707b242f41f090c3079a432c45f84191f9b41548ba8fa88937126c7e64f7d9e76) (ReplayFast.packedGroup 6 0x10e0278e51008a3902020c04100ce39d400484031cda04ac09482090066383471286571cf6010c20cc1cf1cd1010e1d08e6f07a238340218e410f420ea2104c0090082100c73680671cea38941a5833f02ba08ac10483df1c19082673a815d1ca2057c72f81c103be26244be809508b223c2020c0671cea38047128009025204ac7398419006605740af8e511cbe01042aa857d038210343be87d70b62227c44e88a322c643e41888fef02ea082410188250ad60fb47068e6f161210543d24825890a39041678e7a8faf0f84706477d8012019c73a812b025210640198537067e0574728840d1ce605cc1a48e7f0e5639ec3be83cd07aa16a49108e6f0796390417284ab059e28b23bece731cea19140ae8e5102be397c0e08e250082380470681df01c60164478807b01fa02ac4124419873e1032033c1290256019c20c8033073e1df420647a789de13943eb477d80ce05cc0048663067e1df220cc06702e6002419f84190cc61df61fe91b3087f4b2c3be4419867e0d2c0ae822b00ce00242b08e251ce610340ae8e510082057c72f833f06920fec7209221090a39ec17282cf134a025420c8983037a39a220cc15f1cbe06ec3d38e0c82e704a4095921a80cf383420c81bb00ce39b4712800909ba4b1473980e307ba05cc1fa8e6f00b610fc2c58426887f158421f863f25a6172a0b9ce0d0012106496281bb0ac205cc26e858b0b1e109a962c1bb0ac2198c1fe85cd11af39a42c881c31cbd1e8642687a10179195e3958e7e8833019c73680351c4a0d2c1a286570aea162c2c8858f04ca39bc706841925891a063c5852c8caf019c004865711ae0ff420646579c82019c7368035001215847128e790cae383496991b31ce6038c1ee8b091cde0fd42e7868103ae397a8d9c5610cc644a61fe85c88caf0144033c0090ac2013c7288e0d02aa0fec32b806725a6172246bc01d003e15841a484df0fcf19442ec85c911ae17323d3c6811cde16241eb917c8efb1c8439a468180b222f48948e49091239f407f92cd05fa1f1409146579c8238342c8858f0b1a397c32b8e6e883304ac09380db01ba036471a41738b9a019e3308e7e8013019c9688e6d009e3944706800902ab0724734400980ce39dc71292d11cda013c728820b1c1a00d40b987e70fd21e9c18881551cea106473980e307c20264004807a883339d472881730fd20c4470684191cde0f649644155809e394473b8e2502e61fa41888e411c1a00d400e801f082210640aa8e6f0b22163472f86579cfa1df472441558aca394473b81730fd20c443f1855902aa106473786810cae46cc969c7211cfd1a061cc8e7709ba137c86a8e790a9a17542c08680883310647248e3501ba4b32964d2c902e54b461d28412a59f015c72452cd80ae01da965c5630e3e1722964c7e9062202f2340c6810ef54b0e27787d687f3127c1864067a592019a07cc12b024e03e2033c067067e0d2c1188129068a04ac0938e771c4a39e4728820b0822104c1cf803302be099472f92c3047e38d407cc44d01b1019e19f834b046204a40958e771c4a4b24728820b0822104c1cf803302be397c1fc81bb01f205cc73787e30b12019c87c819f024e251420e844d1c6a02d447b43f982be397c29f853712fa070473a865707f14b26094812b22d6104a963c3ef03bd4b161e9917ca58704a409589a1133e00ca7efc3651fbd12362ce806d09194b060d181e2a57f0e0c95ec81f10754aee0fc8268a57317dc2f6854ca56f1a9c358854ca56b13b446288a10a1d4ace27584ed1b6d4ac629d852f0d694abe2fd8412a55b139494b52aba2e6102a954c4e5252e44dc28752a789ca4a9694b92a3a26e1442950c51301ce1ede3db88908faf04f410ac7d70a1d084610a833104214a4e13d9292a53f438c8739261027a182494ec0ab085d4a6e27e842ea533112c216529786b60254099529589da13bc60150a786da0dec3bb4f31a14e3cc41e990b2a527068c1335291818a0f1c215528f86a648f2946c57103214a2e0d481dca5130cd416b528789fa0f1c217426b8db613fc3a9426784d60d0c1335285819218b41408268a50701ac1e552818bf6102a93fc1a3061d49f63159270a4f71adc18552798dda0c326abd2791aae0c7469d527986460c546c35277834649d63fb8264a4e71684382527186f21d52937c38121be1d02936c59b036549ae2368104a4d3059c19285ab203d499e1b08736a4cb01a40d852638c26498627a8742a4bf0afc415525da0c21cac83242d986ae059c19282d8a4b715b40c651df8a76477a92cc1e90335495e39286c1054646643a052558d1a11c28a9c0ab22a5494e3fe820ea4a31ab416f524f9016091a926c5031ef5492e2b6818aa4931b743a9480b8fbe202a923c1950481491619a82d2a487184c39f524185460c64169523f831615c42b68738918b13b4462523d83d2084a91dc1a500650f261e4842aa4731db491bc6ad0e6948d6269847aa467064c9075231835a4682917c787106148ae2fc85ef0a9948a62789174a38b05dc15882dc91b7118435f847b11b61d028bfc36709f21d741ba87370ea61d542f991c481430d9c8bf409b8142026a912c17705b9487e30987428137026c019521d82ee077290cc2af05c1485e23b83a5081948562d5905e8ad715ac910521385aa1e4e3c98870a41f)))) (q (q (ReplayFast.packedGroup 6 0x1c4444f4055914616c41d0800101e601dc4cb807300aa2134094812b00a60164019815d1c9d015600088a300e616c41d0899701e605940ef878b00f6015446b407380ee04ac06d80a900e6212c2f748d791ae01ea3c5c78b00ed235e094812b00a601640198e3301da23c2451c00102aa01da2d8c00101e601dc737805b0b620554426c07b0f171e64388c8450bdf101c2048e731fd639b2039c0f300ee080411480731ca116c602d807702aa036c0798077025616c420380a9081239cc10082291cda3fac728884d0f1601ca2d8c04d1cda01142bd92068b07101c7394155807a1024736400182aa000473741d989ba0d141a484df0d261cac3a940018012014c70980f31cea0f642bd81d90af60f648ed80011c4d15462ec87450ca618f220bc6ed0949105673a83df1cd90c462c1819f047e38d20aac00900d601b402980f300ee055420b84031cf239b472f8e351cea38941ef849682ab0d14004806b069601b4131802501e601dc72f8e351cea38947248e730afa00dc1f091d7082a39e43cc8797062217642ca884521f2228c80191cd1cda39f44468e7b0aa216c431f863d0e8a39fa079c07701e638340aa8419883239d20aac1bb067e17bc0aa902d0e2a1c4439a41559cf206ec0aa83bf1c1a0024704806d1cde17bc46b858d0ac20f3438c85ce91af16040dd8155077e383471280370012014c709917a8bdf383446b85ee9c13397c0e18e688bdf05540dd83bf0012005c8f78561004e13742f7902d0b9e46cc1fa84268bdf05742b0834909be1c7c349854d0bde132480743bf80960efa0aace0d02aa394242bd2b705c103ce07980768ccb01a442b40f3837603cc332812d0096013c206489d9c5a386470581c51c1d199607981bb09ba3824714889d1c1e386c3328e18913b03cc0dd8e091c52137444e86651cb1227607981bb1c1238a426e889d0ccb19941fa84289c1339947048e0b037a383a468c0f508190fe672b8e471c31062e051840c81e703ec07981270a32054c1c88e1e81e719ac0dd8e630ada04b4110804b002e062c0dd8299046e0a7c19f834905c239dc71680f311a20fe41c88e8e87f3073c7158e391d8a0374041805507f20f341f888491d550fe626e83f9085d38b67168e4c9cef0ff438f85d09cc706ec73183fd0cca399673281c90386393a732ce61037e394a731c89d1cb33a240e68e52913b073c44e4e579cb2398c0df8e569cb3071c0e68e4e9c9b3a240e38e609c8f382c0e08e0887f306ec1a28349039e070c731859d227601b41fc83ca9c773aac1e98e989c5b073c0e18e629c37072c0e78e08913b38640e48e5683b7076c75d46658cca164480748578256049c12980d8877f15b4114818c83b72274755412d8442496a03bce7700ee3af409380fb0a32054c1c88ed081df121435a40779d161df41cf91dd1c5a013442b89971cca386c1df80ef1c76015407081db1cb200ec7268e47025a01da4cbc1290256057c036803290af03bc26e843108510efe0dd80ef03b6396421884dd037e39dc732806d077d1df6218840a877f234421640ef83b639648ee8e2d086204ac0938e7701de46fc100885700d60efc06c8e9d046e096c12980490aba3b2c73285831c3606fc02c877d1fdd215e8ee8e2d1cee03bc0ed8e590862265c70d80691cca06fc7578e1b07ae393442b8e8a932f1374095812701b2096c21343bfa3ba38b4026839f086239dc07791bf03b63964094812b024e01ac06c803302e6096c129827504de3b2c73283bf1d8607043228996a37f04ac054889b809a102a0edc431025204ac96281db0862137421491dd1c5a012c0958e7701de46fa0edc06b1c36014c8ee8e2d0862076c968821f1ced076e71d80e11c9a4b248fe8e6503b63b0c2be889b1d15076e0ed8e76a59347f473291dd1c5a012c1e692c900a6386c1eb83e107ba3abc7618e9d1c9a01ac8f38e3b1c8e038401c92d503764b340968e8aa5ab159c19f834905c2063a964d1dd1c5a012c0ae8129025645ac01983a11d3a0f3c75751fd88621374964806923f94b4602591cb081500060e78000a59304ac2188129258b45ac2054e2984a601a44688e28a45b0234208521b837e01ea8fec06d0851477604684310821463627a813c908f211c1d34e378b320f2a714c4dd1c2e109a711d0e90705385e036922c9c0f200441e4e059c0e381406e80df1c2d381670280e11c51381e7038e2301c638da8b2c12702a5458e1be81528fcf158401280270692137c2c587e6a1f7049c8b250398cae3862807c5610b99384e0048e251c2638d406e8e0c9c27014c03580691c1a39bc72f8e490b12055c1cc80371c8239a407f81c323fa46343f74e1187aa0f6c7494e018742109a4c4c6e10619260e3ac8734913b0f3c74c443f887e1722412c609084d1f5e03d8799108a47741d347a58d421a4a3d0c4f520711df687d819e887f0cfc21f4067882e195c1ef83d900cd195e70983d11c2115562aa83df07c23a5a2aace1707b63842104c79900ed02f6371875280cf105c74940418bb2460a004c0671cea002420c8e0c8013019c73a8009008238341ef83e1008739b42018e728083019c73a8041006a38940048e0d017a010c73440458aa61554736804f1ca1010e18888a30f32458c42280431cda400c73980450aee15ec73c84171cdd011680786571cf5) (q (ReplayFast.packedGroup 6 0x594171532190720e1298fc0d725314c760b191f2a63718ac7ec5153a4c2454c8c6531981b6482a98bc34105b94c568b2879ea62702ac817531183ee0d328ebd0e7100a475c415530f99b647ac5dd530d89ea45ea705ce0b04854c2e1a0833905c1224e7158892a61312b46f953078dba496a982c5a103c53e4696a8f90a607202412452d7a5ae34b2980c5030ea9444e88987dca5ff170c14a52fd82864b5606992d4a5f70464279837f21d204ea97cc28710994bde150882aa5eb0cd411d82fe8f5b03543d6430382520ac488040d184820cd418140cb81a2032a979c18305c54bc68288ff905e2424a977c17703c14bb67cb926520754bae0b282dca5d302d476652d191464b440da52e790021f42972c0ab0b054b7697292dd18e94b96193831b1b294b8e06681fea5c3418c81d823b10554b7e8fe854d03d227e296ec31d18ad4b6e8888384a5b343a41c252d7816a308a93ccc8724f232a296ac0cd00654b4e44b92d180d2160a967cfeb02a54b26218840ca58b079c1a65279832a0c6c81d525b8a061d4a922c31d17dd482e71481528197032c0195207868e0cf4170520385661a4a8fec9bf13861532563cac7159615328f9c2b1006547be318863706f2049c283910b23bb0d8c880911923b70acc2a651d784820bdc09c4f798dd63de28e6c503084e0f0c1e08ec509c219141bd87570d1a1bda8e1c265238609a2250c78509c2166434684a10ded46fe8df8410a06b446481a834ca397012c8f751c78096468a8e1c069036d46ce8888386a36336a48cdc4ad1b61462e0f38232a28b0de48a2517d85660d328bdc0b50279433669780b5184942c6299852f0ded3a2e74582e4a01f0d3488c81f70a99400e19a82429fdf0eac2054089811207fa7f5c50706f61d5a7d6c6370a993ea613d81e29ef31b942a64ed183ee177a766c4f302793b2e2238fc89d8b111c2084ec38c62177a75ec84107093aee1b9834c9d5f0a1c0bb8eab909a0b72753c2af11453a7608c8e9989e604ea74bc2af1c993a4e30482429d170d1c1194e8982ca084273fc6d70dbe153273dc2a105c139e640288369cef187c312854c9ce70abc8cd4e6f850e39b60bb81e49c330d8c13a8185109307cc116457f8c42189c2a643b787c20eda2aac7250afd019e033855480c30184424449780be125a0edc2751c3101ee03d81da87e7016c1f94e6586ea49e232bc0392599105620a86569cc70d8c86646858e4e1a12430c72710c1217e393885e8f07056c3c142ad82b60ab20f8c15903e110061cd8400901f0e6c4074e5984de396271cc4f50e81227e27b8e388fd30d9444f43a98a061fa2023c0470751223e2c8888e910301944404e298a0a38a272fc04f239522fe03688be98ab013c62a457986de3dec2bc87529cb30de431b81a72241395e922820c9c9f0d9435982e09c9b068c8d04e4789e23b32720c4f9236138e6224842c9c670d4c1bf4e2d89ce4a5a715c4f521ce438c09d82f50e8138a61bb80d70285389e2cc84a107953896276850e9c373eb42064e19834e189c8904e1189d622da707cf790275382e871873f05f220aa704c4ef0e4a14442bf88850c12439c7c180ab02792c2688a860708261044117856f009e45a4359818e932f143c46cc8a10e81197e1b8865e91af141c1bd875291470dcc184489f8d5a1cca441c6291fb121361a3833b02ee08b2425c26504d2021485847f186c63ea416f47e98c6a1b643a747e7889210420dcc06903711916322842c8faf139428847bf8c0e1cda3c5c62f0a991c663ca813c8e23112c20846458df201ac21345ef86f218ac3a845b18db2482a2c1c37b1f2115de0f4837f066e0bac12045518ad2010202ac1290256015220ac3d907be3a4a188c44708510946355873482ab1c642e4400180023832024c55d009101ee7088ea707a23a5a024c049082901e6024855d1fdd01ce03480d8808b009c8c540438bb20cfc0ec87451ee9000600080f300ee01cc737804300f239cc0aa82511cf20114004807b0621011603b8155008a01cc737804300f213742048e6d0aa203b4214455181e601dc09580a9040208a4728855d0829094603b815500f239cc02280731cde010c02d80f302561604584917d230e389406d8851081202a44228e6d045209447284155806e05547124415874e212c7f743119cfa0c440708e3500d2397c4418e48862347cc73e407b8b1639fc26e855101aa10a203cc077080639b401e80731cde010c02d80f3080e384c3eb404387a60f5c021407380f20f34039806b1c6a0e8402289971cbe016400080f300ee1f9c73c8311047e1fc48e1807b1c261efc712407b881239b41ee858280f301cc0358e35074201144cb8e5f00b20004079807707ea1f9c73c84971c4a05548eb858280e70e8402289971cbe0164000858f01e601dc094812b001200cc0aa840902ba39b4728807300fa1e64422825080e715841e683dd1ce6198c21f4045800201dc00b8009009a39b402283d307ba39bc739858f25a646ca022c017001239040258e51009a39b401a80f31cd24b3c02291c70fd101162ae9202800301dc000804508121052022c0451ce901560ae804b0065011602280011ce6101c03b4045800216c44518055009a01cc02580f31ca239b40228e4100f239a2039c0f300ee03847368e35084639e42bb864511b2) (ReplayFast.packedGroup 6 0x4a3c1a987ff26410f2631c80330f5a0f229bdc38526f60d4c66d537b870e0e1418e835319514de639c92b726ef07ec2ef5375827204f408c84e91be60f0421353738c86039a8e6c44723994bde73592f705b94dbe3048248a6d31adc3ab53538c5e177a99dc0b51f41381e7198e07251d4b8e87380b523df475c26a813c801b036c00682af23de0dc41b28e4f26764c549718cdd1bce0d5404a8e2d22ca1f441a6880103ce4d3e109933d8bc21cda971c2af06ca036c971533b801a0abc99e91ef06ca036c3bb92e382a60dc409388a3069a09742c151ef801a0abc99e8e4f26764d3c06d91ef055e0d940a98375024e3f641a685830bba4b8a99dd33d001a4d6c8f7c0db23de1ddc0a98375055e0d9409388a3069a160c0c981e701560d541c28837107220143e687ff04824daa8f7c77701b6054c2eac37506ca0abc09388a30a0e44641a6830d0b3607dc9688e63025b442c95b4087a2163dd2006c087267a04b400685d523dd003699e8087025a00347ef85d519ba379c1aa84a08bab00348a144a186fe4444716400d8eee00341b280db0942393c8b2835506f20d340f385d526414bae975820ca26705f416e45d586aa1f343ff936505ba0c740b28cdb012a0832250c2b10692058c96e85d50e56140c31d910b094210bc17387ac8bab0ac41598349068e058c1b287391d861acc28182232216138495b86e908e100d62f0872b041e059416f400d870e20e43e6883706ca1ddc1bc80db22ca0d549b48e6b02a6003401a8e4f069a4d940f38583105609749a940358a0e442c1b2837922320d1c159936f006a17c48994035868e0d9439c8ec305b64cea006c507221639ac1c388390f9a0d5441b836506f244649b98e4f069a0b8416e936503ce07ec34a86b11cbe063495b925d20b200d4025882b0aea18dc1cb85571ea63c1c0ad82a90556418c047800d0baa48ba9b9c36506f20d1c159936f238618c42a692b70c021ce29b7c3790c6e09942cd8feaa6d30d943bb80db053e4da49b793718e560b829b7c36506f2036c8b2911926d21cac2f8860105c60ac4159834722ca05f40ea815306f2141c885854d019618dc136536986ca0de406d916526d20d34126936d8b06054a9b4c3650e7245941a382db1d86054c99dc36506f24464283910b256e18dc0d38feb0b1a0782967c7ff0f9a0d9466c9279012a4da28f7cd97063a37f2096c363267a021c09687bea28b1c1c35b8222825b07cc1b1812d228a4b744269122a28b0d543bb837903e60d8c06d83871cd220e40a9910122321f3499d9145259e2136303884ca28b141c1b1837922320c0c35992f305c6442c065818523de4512096c3550eee0de40f9836301b609bc96e838710721f348b2910122324cec96786b325e60b8c0968738a59f0e1c41c87cd06aa07cc1b192cf1bca445430384e705b604cc0468232a59f0d541c388390f9a20ec3c680db03e60d8c88a86070d2a0b6c7618233011a04cc2738c6d154a16ac95b87070c6e1adc967533b86c6080440c91150d660b6c6f1933b046521de0468132810f4cf443b80db0536021c1aa92db1fbe41a49b2831d19b638b46f25365995238b46c5527999b238b46f1408786aa0e1441c87cd0ffe4dac93c8355070a20f43c788390f9a20dc0439367063a32a4716929703d24d946c5536799b638b494b81e91bca4d962689366810f1ddc06d829b1cd6054c283837b26ca4b4c0438ca91c5a07a49b38d8aa6d70d9464380951c5a34749b4c6b31d131ce417185e11d11021e1b28086a6cf4d84415408783ba40ec7348e6b01b605f49b38f530152468c0438f97069a08e497b5367a07639ac9828f0701c619343048fcb05ee4b829b2cd2d19b207a4716882b26c2378a93cc355070a20e43e6883706ca1ddc06d829b25ba39ac0a9935f20764d8c93c80951c5a3d4c9b286b305c60efc39c53659a3a06546c55363988e30ec0f48e2d105631b49b0c2a11c9d4d7e1bd850725a521de99e836310ee4d763bb87bea6b70d8c3df5359853a41a2306c1ef0c1a091a43bc0db10ee054a7c8c72b05c521de43b81771f214d5e1b1935504653e461b1837b024e4464283860722164d541a682330562029c7c85355868e0b7243bc355070a20e43e680db25ba0a741aa91150d664d54046813309ce34746f28d8b1bc631b40ca85ab207621dc82f5355853a2c229a9d03b05ee3f2a99ed33d06ca4d0a9a5c62926014cf699e82af06aa4d2c98a8e4f0eb633746f392db1c594d460d188a2a62b036c98a534b855e4d2c727875b269f33746f3934d89ce43729a5c2af01b60d8c88a82dd0d4e1ac40bb934982a6049c4518373069a0c342cd81f7008a06d29a3c75b22854d162819298a68717ec39b533da6864cf46cb83650eb60d547ef83851b1620e427387cd252e426c65453439bfa0d541b2875b070a3f7c41c8de50f9a38b484d8cdaa67b036c18e933d070e20e43e6934502a6220c9a153458eb64d0e66e83650bf638b46f393418d661ce299ed33d06c6426a99fc177050e0d8c2fe8eaaa67b0c741c388390f9a0d543ad85fd222a112c35984111bce4cee046933989ce04ca99bc6b71fd54cd60559298a66747ac5d25331988e02d45d2532f899a1d02987d30f19514cb641e837ea65710ac89d826ca6531f9471c531f8a0a18b498f53278b8619da992c20d2647))) (q (ReplayFast.packedGroup 6 0x3092788c1b323aa16447889063039e41da039d40900e64f1c6234073a18650241b187bf0ede0e2c9e582af00e634c45698ad71bfa37ec05a85ab27664fd40da930300d20b7c9db93ee80e70abc1b180db2766064c9e180b5261a01cc3ee880925894f0e0af82af13f234b469785ab27ea4454981c6b106c64adc2e58e752621430e861940927914b5e3b99342a1870ba48618193105206cc8ea92650b224fc405a93d8a1870ba4a0490c328164c0c18f86c120ce1e8496b85ab20be16349e186f2a81734c49f08dfca60737e469781952605430e1b186ad0ede430c1c9540986c6501e3b9909aa80b1824930540386e6054a78ad0671e2a073c83c531786c64c5a36ac3c308551a8e23586d50d46480a915d22b0bbe15329f2d3e51749500631d826ca36f13d48db9260a7ff365435f8d8ea17b308c5f78c250b5642f29fec4ad1bcd3cae1e88f2a8c0b0d8c0c2860504594fe606d93f902a64ef69de93fb855e4fd40da53f99a12317c0d992650b224fbc05a902f17f94fde06d8ea702a53b8681e81cf1df9038e7708f3d01c63e62962d2c504814f1e9e38c72a7bf172c1b193dea7df3b849f78f969c1b106470653f58b360c329f9cee11db2037c78653f19dc24bb49f7c1cf1f354fb67fb85cb27d716343ab53e99fca1be411853e785fa3f2a9f2cc7518ee4f8e36087a0a7c3065418f903aa6b30f04772c4fd084d3b8e9ac8f049dbf3b7c77181cb1dc94f7e0c2856305bd4f7671e8e1f01ba38ba9edc0ab1fb54f6694d93cea7af18242154e899d123d9a9eac5cb1fee16343a853698c124da29e9c4370b5219329e5d3cb19f54f4623884e08f17140c1d4878b0ea94f3e67d8d251a622f3c9e6c4f31c8e04648db53cb9b262fbc9d68d96a793311c6398ba5278f4eb463b53c5932a264473f53c38a66172a9e0d2d505620d3297ec50525f94efe8278f050392401a9dec069205d4eee932902ea77318243aa53b7830a172a981c0b5261a184c98187dc9c6b1e7c181812b1c26029c0194073825601cc71a53b586d20c229d9c2af06114ec60f98263224202ac30490e5a1ca46329d7d1d524da1d429d6c613261a43968729260a7574c442a68e7f03560c2a9d4c6dd11ad4e9e2f0864ea74b13c490f537b9b2636142d48d949c330ddc88045f98bf238629b5c37526954d9e0f7861504854d6677d81c11e711a0e60d91e918250676341819ca6671bb43ab52f98c521d5a97bcc752666315a967c26d03aa09a2927c613249d490e8309009040a4bda24ec837070d087e697930d18490036006821f093a4c641aa8385248620dc41c90e721c61f343ff92cf055e393c9b5930d0c264d8c39f83730fc9490e1aa838510724b3c1c288390ffe1f3441b90e326d6184c90f873f099a13c486e8ca919a21b0425a9366893b003410f849d06aa0d949a185fb0e721dac3598385106e20e487187cd24860abc7268365055e0b742fd87390d621acc0c6804b2641490e9b292f9252e336c3608e39263e4d8a24ec21f06aa00341c28365268617ec39c876b0d661a9c9219359055e20e43ff87cd106e439c39d936b261a4d8c451837303560c343788499093a049c2705363977638b4609535986ca17ec39c86b30d2a4d0c3b58355070a20ec3c688390ffe1f3441b936526d64d9c18e92dd8d821c22921c21f06aa003406d829524860abc3928385106e20e43e687ff06ca17ec39c86b126861dac9b1936b05ba4d9c0c68e5f064e012c2078f071ea6115c03a80951981490e1b285fb0e721acc9a1876b25ba4dec41b883921c61f343ff835524864d949b5819526ce4d2681d86c124da419a10fd383043d4cd61b292188fd317f43b587e8a62b182499a52f989ce379426684e70e821b046c5524398ae4e9c9d551a9907217ae3e681308bd31334098421f843e4c541b2821f055e0b740bb82e10d621a9c06d93488a4317ac29085e8843f087c1b2800d0e76036c9ae916503e60d942fe8275045a054c1bb910120530b6c88a421f86ca003439d821f02ee0b74814877726b5456e3609242a05317f497c4f61a5ea1cfa10fd3a925ba003439d80db070e20e43e69359043e0d5409984e7222a1acc6c5421fa5ba0e1c41c87cd106e438c8738f61261a087a7b0cd2f0d820d54997421fa5ba0e1c41c87cd106e206c871836506aa4eac10f82dd05c60a8435990c70d824ce46f2421f82ca4b741c3883721c6391c41e87f910721f349d5819503a607442d08075235203847b0821f1f6e40ec89d91d524da416c8ad90291f953d867a98f670ce63d828d4c83721c620e43e693ab032a17f441e87b5100a039c9d282490862087c30491a8a75731d4360932fa65e04ca9d4d2dd001a1cec06d93a926b31ddc9ac53a9811a17f49d29356a74f023438853a5a22a1acc99053a389fa22fa9d0ce5f05c54e7e3c38431007603aa9cec7cb1c594e6e41b883910561ffc975c2a125d54e6635b93938c121cf29c0d2d926193a2606e8f22801b00349c093930d5a4e4466e8e89272f20e49cac35307093a2604a83650ffe3a229c9d38300194e463ac9142a71f0abc9c6c6ad27170d941705389a5b604c29c3c3750dba0c329c0c00d0d5a0d949c08d31270633740f4809506aa0e1441c87ff0e724e162f08212a7071ab488a538186ca00349bfc6ad13054df60bf82e2a643104c7628572a51f) (q (ReplayFast.packedGroup 6 0x4fc62fd8738a67f0d94006933f27e209161ad809503d2091417082a11056134494b87d110024fdc91e53f1a7ea4fc499f807319b21d7c66e93ad2807051c5dd53f586ca003439a533fa7ea1d7c0a3800d06ca4fdc9fa94030ede0e44000933ea8070d940069219279d4cfe0398c8723d24cfc68e53f9a1c638e29fbc5e10e714fd60398c87012a0d940068fdf0e6634742f08e2d0fa220049918210a7e30d9400687730e694b9e9738212a7df064c1854e0b900a382a9f5c199032e48ba9eccf532076468c11c8f96a7930e447db4f61a1c6206c7b0882aa77b4e948f48cd0a64b1adc39f4ea788221dee205804d234515e628187550c5e18d48fe424586b61ff4992400d8af21dec3f1809506b61acc3568365001a34246dc8da903d2139c71687cb0fa22014400923d0bc21cdc3bb824517fa02d444c8643048d0916006835b012a34243598da91c5a1f44400923d0bc21f2c40284e703d229b453886ad01b6049c9728899086e190c6d08245209647340c98ea68ef70d943bd92eb8eb64d0a87cc00d1a111dee359857900e61dec3f181e9012a0d6c3598365001a36f46d487251c5a1f2c3e8882b10024baa3f1c073001a32da3bdcd09190e4d3468e45778df2005c8d141758e4a07a43e587d10f9a1e44402882b0f6a200441c82470482056c0728213041a185c30a8059037e156401d81750fc643e40d082ab0aee29bc3bd52ff8cf64bfc33a50f38c2643cc90f53bb8c26091a91ac7cb0f9e438c43692350e854ee62d4864ea6b7385c215534f8a0a4a62971ce77253149e6376832a8af3051c2bc935b24f24b8c4b4896d26914b8e3af836f03d20d7405a927b0ffa0d6c04a934ea4f7439c402813d048e13a49dc52798af24d6c0f486b30d5a0d7403992d725c60abc1b49279184e4d8c61187cb0c26438c40282430e7e064c93d5279816a07a41ad809524f237ec6f384e71c5a22643e587d1100a20041238643042549e698687d90f9a4eb493c52e3a5c63094613936318462fbc3e590e322b54b8e0f4835b25c61f2c7169279275a379a971d0e725c64c346cb535b8af21acc35689f513f2347499f93498ebe412c926533f9c5a1f2c8718d2f179e34c471c86b70d8233ec454c2af115115e635886a706ba01cc4e189bf1776321c99f8cd9275a3374281875f0af21cda99fc35d25ad4ce61578e649c6338c403e531783260772981c195063e4bb23b4c36f0ed14b4e044834c9e0715a42b186749dff025466e4ef19dfe3bc40e58f02a3bb02545dd51bb889610b4312854d257215bc20550bd8c461d423b4c76926953cf604a8f3ca08b141c885411f8b164faa039c11f02ee01cc1714fc58d861184707c4f31c1d01ce08f817706c6181c03985d583e609bc116407386c61efc06d807302a63f1408f800d14e24cfc3bb85d5214e141c969860714da05dc16e8347209641140f0504b8c5e4c0a822cfeb0b1a177c95b4fc5823e05dc7dac6ad05c53c861aa93388c0b181480891bb1e1d181630281c7039a3ffa08fd0bd00e6036c0068f21023e0abc0a98127114644049de411f823e01cc98c411f80e6003485e8f2114da29c406d815322ca047c97993c905624bf208fc073001a1acc6d486b10d4e036c85e829d0fd23c845368a7102a645949e48347023e1d6c46b85070eaa164c30e92b6823f04dc6bc8c5f1b760c7c684819514da29c46de86c1277647748268fb5209648ac37a85990b1a042430b8489208a41247e285af023d3c8606d815306e60ddc06d829d0bfa0d8c39c80db053a1fa435386b11b76317c6bc831f1a12065406d829d068629b4538815306f604fc6de86c123ba48ac79080751b42113c36a51dda3aa44748264f219e4249b477f50cf8a0a442a85ec073263242f2861c34705b608b2043c8d71fb2141c2c98086a17b42f4039800d18be34249fc93f71af2065481d831f270636ea85ec07301b6500c9ad8073001a42f48618c5f1af234240ca90a71b762ff418f80b525d9430e1a083630d5a0b8285ecc5f1af234240ca87e90eb636ec6de831f26913aae7c8822c80e73aac0395029a0c641847c4c64120bd3aae1b182831f120e4c0bb8f9102ee0d8c7554f8982ee4c5a71ac7730bfa3e241c9489d9e2e410c0df901a8c0b3bcc0e08efc80e70d8c039836b04e20e4c3af830303e6051c8678605132a264463b8ba527621eb413485970c664adc17082e3069206148ee460580e607cc138836306d60e4c3b9876f0c0a0abc3cf80010bc208b40ae8185113a430c0d68e35159e2b2c2d58e748c0b01cc0f9827106c60dac1c990cf028e1d7c3b9876f06064f6485e816305664fbc2cb81b7004e1814020902904594fbe13881f306d63e0c8e1853d0f59433e1b18183219e4bca85ec1f322424fbc9f890bd276237f490a8dfaa7e30d8c7fb902d030a08b29f7d3df2762309418f8beea7bf37f418f8d96a7b307cc1b1834d000217841168185113a430c706489da2423fdc44e53c986c60d3410b82dca78f165c31e4073828e0d8c03993c38ebe1efa9dbc5030eaa1d4c3178f78a60718d495b52c586c61ac4301873280e701cc1c8935aa18716449ef50778b22172a788c22105c501ce1b1807312d225b45e78c27174a502461186131e222fbc157836907261dbc61285ab27664fd498182e09e232e945e782e9032a3c4481d831f2706) (ReplayFast.packedGroup 6 0x8c40f387faa86f12b460d5435895a304aa18c567045d3e4e0e48f92a847130468e52bf895a356a421d2bf1085507e25a8db0a83b0d64273810f0261506e04692e501cd505e72384b51ac14f7e0e69098a3a3013c8e851d98f9e20541684301823213cc18091d902754e7613f836b072544361bf910d05a54df60b39024a6f702342075379a6f234f41908d78a6f30c5c18d8d48a6eb0c848345371a2560b529b1d3ad1acd4d06118822d009647e2995c04b05b94c6e3ad931aa61f490c9ff8d96a48748ec6fe86c31be548ee36086cd1be1452604a8cb69f5b4fe441b4edd86a6083a447c3772291215e3188fac801b036c006944b02a501ce1b2801f10ad00360068073077f1d7c8a14073801a0efc74b800d06d60d941df8277072601cc06d888f0bc21cac00082e722324df476e923b15ae50d4170523b81b601cc0068365077e0dac0a382770726223c39582e726fa3b742f0800122324c3c1a382b1248648ea987c00d06ca0efc1b5827707264dc4447524392da29249e6944e9dbb09dc2f0800106d6507ca0e91dd234645f40208262911f003403980db111e058c1a38edd073e104c8eec02d003e02a276ec3650e721ac4353942504ca069c9bc488f86ca1ce43588f51001a01cc06d9133111e226e76292210825223ea0e80a902560d323bed4050f950efe039800d06ca0dac1df82af1dba0b8435386b10be21df404a889a8efb00341b5836500e60abc170872b0726223c717877c9ed713d409d4edd80e600341b2836b077e223c1578edd0e6e1ce41c886a70d624ecc70981af23ea02548fe4edd80e600341b2836b077e223c1578e4f28aa514c0a387370e720e4435386b11c263d4c76c91f511363dac63694372739226e8fe81af2765223e15781708efb457c9d943bfa8aa01cca29800d06d6036c1df83910efa37ec63b8dfd1dfe16ac9ef905f1ea61744a11941b088e1cac44d477d877e0e44a2a807328a6051c006836b06ca1df42f0872b00020b8488c83470566223ca0b92430c0202544e18819187616aca12905f20ee0992447c07301b60034a1185e11eb23d4c447835b0c023b7425f82e30ba205947ab821126f61c0c3fe940518493b76039888f1dba3daca2c477d877e0e44a2a807328a6051c1b28f510e721a543be808d23ba505c27a9243261e4c84a18530f99b232a4a2e8c3aa4870254447477d86ca01cc0a3800d06d6036c9958f5328361df402587af21c64c3c1ad9242a6570d9439c86b11ea201cca298147001a0dac447936328b21df476c8f6b8386073c7a790771ead1df606d941b002e01340b88347283202ac3be80e69ea30d949a04edd80e64d8ca2d80eb015610c4071488f995230ec18f8cda877f01cc0a38365001a3f7c76e87370c0217c439a86a7077e309c66e8ad315ae365c63b8de70a9a01d47168dd70f96509422390e726ea02ac36a43bf86ca051ca2a87350d2a1cdc0399457012a051ca2a83651dba1cdc006836b0726223c7b3800d080e0efc849902501c23e94a2493e4911f01cc0a3945506ca3b7439a86950e6e515c006836b07263f7c9959459039e070c7b5888f1ea1516662b8ba518da38ac9ce532ba8aa01cc0a383651dba1cd439b86a70c0200341b5839301b6101c1df817102c60d1ca2c80ab04a64f940e193be9dbb3f7c039800d06d60d9476e8cdd15a62b5c6f38eff1c5a0d6c39b85f10fa21cd42f092b70f6a200431c80eb01ca084c21880ab03ce4caa76ed455028e0d9403987370e6a1a54a2b80951db951762d58f6c9dbb517476e53638f5e1ec43e693631c564d92a2ec073028e3f7ca2d80ab06ca1cdc39a86a70c0200341b580db080e05c40b1834728b35164995801f2849516e07287af0f62439c3e6918d26c551668d180a9265600b4a12545790322eec6548c3b19b613d42d5831f1ed951563b7923786ca48daa29c00d28a30dac3b9836504fe0e4a8f5d0e323d5513e55c84fd22155136136913b085d512e714800c9e0b07147825449837e094c82754479c8e36c2a22d3d52887159c2b182e2a87f035ca1f54418c1202ac133543f8c5a099a2a0c5410a721bdaa1ed2710ea213fc2cd86f6a87743d43a1543982c2057c132543798ee49245d25435868e0ac491d54338f1e1922a18d0612012082c7a9542f839a3c1aa16c2dd2376063291dc7ad04c6022c91d542ba6ee1532a14c1a704cd509e366873ca84b18cc31c854ca83f507ca135405a1c6501439290e721c6463417d80ab284a20aaa13c36b06ba468ca0e8268a84b079c1345423a83e506aa10c34704d14d46157935085f713d471c82fb0275507e02582e2a83b0d1c0fc913301514f969f28c56a8335064134541ba34602a401081f9257650661318597036d505e04a8cdaa7e70d949bf4f55848e039c321928e81c74fcc07180dd01c23d52a0ac6c10e0d021e39b85f1010d504e3e69296a823119420484869c9711b427042f98156090417c82fd1c961feaa07d0df2729503640282412817064c1845409835200ca9fbc447117d3a4e0c98e92a7eb15b416f533f8d6e1c12994c3731311493e225842882e346ec0b882dc8c8b13f4322421f843e37f2924d0e3265148161ba9248a3770b742b882e0a1f3112c216861f23753aee1b992048fc70abc75d4245816a493c986400d86ca003487c8245267e1f8a87cd33f21f1))))) (q (q (q (ReplayFast.packedGroup 6 0x183c34c8e5702de14b416286b91c72218447046998d321a6c29648619cae21840b7852c910713d487390e3027648a471c86c10245067e5e780b113f227d462387370e6a17c47df8575033e3a3c82791e903564f3a10fcbcf1a620d6c1b087cb0f9e439c8718815043e49845e78d2d1a62179c05880ad1105087e5e78d310ede38e410f86b70d7e1b0469293cb06d20c3425682a11a3a390e087869d05a9220e698860f0c161f3c40a87d110021f2c87190e7179e27dc4f9809506b61cdc39a85e10d2a084c108833502de0b5408794671a3a14b4355821f0d7238e22f3c09509ea04f43ec87dd0f9a1ed471680e7290e34720bac04902ea0d843af836f0a061d543a986090c6a18bc2f380b512d225b47ba417583d2025402494230f621f640ba8c271bf602d497485e701ce37cc3048431086e4d646eb417583d20124a1188070fb2237c1ad930d1846184c121819302ea4a5c266921e82eb1c943e5882b05420a8c5f78369264a0c2a024c14702ea012465b800d19320d641c2800d193226fc4e180db10721f34a0e8cc90bf6049c441404982ea321c0a38cb7001a32640938cd91c8633740248cb728f20c8c9d48cda9c87003464c8359070a20dc41c90e30f9a4ef4a0e8cc8912b0e1441b883921c61f3490f84cd02650126282814702ea321c06d829b19b232dc0068c9906b226fc4e18127119e20dc41c90e30f9a507466484e108ce4ef466e8049011a2254654935f0546390a753c69528a5390e735903b25c220ac11c86350c5e3e5c8fe841d1c3522561bd81270a0a1384234814325fa0ecc209840d0be2180420e8f791fd501260ba8127190e051c65b8cd9119e20dc871800d19320d6441c87cd283a33249de8cdd0a0a1384234883d0f6a036c14d89bf138630ec09984d1009232a4151882b26be3d4c9ec882d80960772024c50506e63d4c0a192fd0156012c02680e72012416421b8048855317ec388419b8bf63a9a0bac82d028e05d4684819b101a34c20cdc00d19da066c19183151a5e33ec2608d1d1c5a0dcc98982a88ab30cec18642a9812a1f443da80e701ca1f3c436800d19da130468e810f09ce132425a8d131a4a0f742308478833738cc41b883921c61f347168d1d098212b469792291a4905d64168147001a066c0ba880d1ad505d60068d49144a28840f4809506b6036c3928895210a34f418e8d690ed6390c3e587d102ea201441587b5100202bc05982eb05560aa4106821304864d9c2ac85e10c12185c418939f25fd42162fd946e9c871dac0068e2d1ab617ec703c6ab0e6122560068a23144e025409380db1c66381c41c85e10f9a38b46ad88838a0a112c388840b09c20ecc1d8846723464b8a0cdc82d033620363ad88828fe71f343ff812f059208322f3c1e928461fca0cdc19b03d2508c9cb419b828e07a4416863f024e36f42f3819b1af1179e392942311be0d6c15183370f2238b46d491e9288d066e39281e92846201c3d8809506b60ba41b9902f0156091c12080e50c2e18540c980590342228c3f782a1112a20340cd8801041a05bc2f3482d905a051c06d829b001a390c6278d67001a33b46a48095210a524469e831d1ad21d647ec860925ca07a404a835b001a4c5c1238e2d100e356c3ff86ab0426524e2f08730a9230d6c2c180ab262e4a5c2688385106e20e4402947aa10b07a406d8f531c6620dc40290849c8720b40a380db0536390c684948f012a141c09380db1ea6160c8d1804b20123edc167810f09c241942408d1ca91f0c8c18a8d2f19f64ea63ac93a8a90f10dc25f8d12a84702543e6948709a24a5a721c82d028e036c14d8e42a62f07a404a835b0f961f4440287b51002039c10682130c86059498b82489c8707a404a835b01b6508ca4687d1100208341648e42a91b02541ad9297025e1344160542383d20d6c7358f53290e201c41c838518be42162c180ab234609040259316905b051c006882d1a92359c6b58ced06b60e1486e8837099a438c90f482d828e20b43bb8357210a34241c288390f9a38b4a115085812a0d5c0f48e81252e1334268948711be20e41c28db9243e36f2740c7cb0f9a438c41c83851b7236f43098725274a382c4158db11af20a84994482d86ae036c14d8095105a34248348385064620e469787cd1c5a04bc68e82cd0d564212416c0db053607a474081e9012a0d5c94b812f09a241a4160c2c9058220b41064e81812a3a02721cfb71c8651c2740ce8120d251c61ab9470a917163418754898d7e419aa43c35b0f9a1ffc3fd812f290b0b141065483a1d23a7293ac371034609dca4187df11ca38e493086b70c1249d2a41c277231a02aca40d47d0cbd51fe2568cc8a2c7036c8b1530786ea4c1aa3ec3471c9951ee0f482410ff6064c15088a28ec31d849d4547999520c5465b5477856a3932a3ac385196d096e12d829aa8e711a423382ba9e93184c2788f48a8e31f2c3e8882b100251aaa37c0db08961c443bd8fdaa8db0c2c0c98242a8d70cd415f820ca8d31d948a151978d9a465c7235467820e042c3c45465895a31b2a31c1af0a995186053809f006646f615a91bca89f5074a27544ba83a512aa2fc1671eb646b480d545d99320c9466d545ba1ce438c924834722a551666b583251bf9515e309909ca8a70594169544f8982304aa25c4c11bcd47468e8822ea893) (q (ReplayFast.packedGroup 6 0x20dc41c90e30f9a50749cf93ab846a44529cfcde3274a37729cbc373024e0d9c88c800d1a9229c41ac8607222a3dfc34a86a10d5236a49d5941d021e0a841a382b50f9e205416b816525c208ca9b8c04926cf0d9c3df536582f20792999d41d098236a2992c41d205d4c6641c87cd28954c5e19a82a128d94c4e3b78392a5ff043c9b852f782f2029c11752e3824e1414270910b222a181c234848325c2104a955c5ff08964aaa970c0a725f93d8615a830c8fdf0ad4a0447eb886210dc20583ab1a25068619a82a5048e090c05980df0efe19343f7857d0341067639286c11ec1012606d8049033a0efc3f5419d8092067498c52df86460e0a95fc5fb0e6106760ce8cdd001a32641ac8c3b00920d841b58277257e32a40a380bd17761dbc66d85a58d82169295fccdd24ea500a93dc315063a35a28f0c3231b291fce17f86c323351ec607387f30f61263e87390e3231a4984055898ea29f179c2d8513189a21fea866c39f23ba4aba0cfc095033d421612a842f27ee10b2841cdbd064637f27b6c4f31be53d6635b860911b906760ce80db0fd71fac0a9498f8c1209b23f5ce2900911a3634a94928c1f1b7c10f45a586320a8c27a8e390f42495c47080ab03ce207c8f08262833b06743b7875f0b4a31dc0a38ba50c1e315c97b93cd11be31c43e68e2d28c9183e3f5819d0ebe169463b8147174a1dcc3b78c7518e626544c8800d189e0254024836b01b63d64346945b021e183c16682c90f9631b48d69017131e52348f486af0d4a079c638942504d21afc05587a09eb31694006819d012a1fac7a991ad0ebe31dc0a38ba50e4a1dbc63a8c4f06b601241b5945b1cd240243e593c9058a0b3c716925d18da08148f487fb18e220b646f92288fd70e440ce468d89ea1c941ad812f0f961f443e7947121ce438c3c78815066a46343a08743245202ac37f87010c1231c48e482d708624b7a2d2c049033a051c13b835b0ebe0dac00685a517be35ac93a8d3d280a4f343e58d611c5a4afa2d2c14704ee02543b7875f06d6003406d85a50d1a02541ad885f105a38b409782cd0592217c00680db0c1e263c3f5831926ca47a437a8d8f0d7e4064841857113e7012c0c8498f8256394402580a890bf365c18c8dfc905b1f2c87190e70e4a20b418c8bef22a6079ca38482d984a50146ca468d828e036c13b800d012a16943b7875f2792043c734868d1b2e379c8f486f52486419a346ce690fd620b436090670dea13f48f484e118261a343d086f3223a02aca14482d9cd2362c8f486f52912363a3f5cc251b2a37949e686bda3d237c22d2c2770b4a3d4c79f860f85920b347a08f5918aa1faa2d2c1a328fa197c41691a28aeb1a1c37941eba3d24ac20cec04906c24e740248361028e02f404a8ba5132a26440068c4f06b60d8439b87350bc217c430086bd1c5a4a5c0978c6d099e041c08586ab0d4a3efc63a9425033a0b2418c821118ae27cc3fe419d8aea31d45d28c73228631dc1b087350d2a13d44c7800d189e264c0ce8c5727ca0a8c92b8f6d015a02c442f81eb0b4a48ba0cec575228631dc639898f189e264c11b82e9035e27cc84e904f0ffa20440ce860e8d7b0d8439a86950e6e178404a914318ee13d40068c4f06b60dac3e587d10f9e439c8718801102a463409d8213042202ac05680b103ce0cd40b686bd05aa27cc62b8e9d05ea31c439e84fd0c1251324f9d14318ee439c8c680ab21c60d8439b86010e6a0dac4f98c75249248a41a4868b18e247a435a49f38e6e18042f88735132a2644350821f278a50940d788dc8d7b263c4c9810f020e31b43bf86ab0f86220c63a45798bc2499a0bad371025d02f61b59130809305d40248bbb0d7a337406d80bd0ebe054a05ec175190e01245dd86bd19ba036c0a9836f06c2003464c87370e6a180405e87d90f9a507466486a50af102f605a92e9027a334427480bd0af11af6643800d19320d6498690e7106e4eb466c88190d7a1dcca3a46bda4ce51d20bac04901b605d40a945e78c021aa4398424586ea4cca10fc7370e6a17c4300914e833f51c4a46417586c24b5c04a835b06c20124006817517be359c67680b503d209146b5875f06de49ec99e87fd247905d61b081751a5a067c10f89f713e601245e78c47012a0d6c1b08d310bce02b405890cd1c5a4a5ca46812f1a3a133c19a81eb020e042c16482cd28ce1dfc3e190850ede34bc44187fd119608442f2885f0a5a1af42d1870490bf1ae442f88df1c7142164fc89f5267a1cdc39a82110be21ff48428fbea19b01245e78d310bce02ac27a8725012a0d6c3e587d10f9e51c4871878f102a0cd4866876f0e8638e469786090d7e1c0437f8d25253612b41e08d1d1a26043c21b82d725bf081432750cd812a34c4392804928e21f2c6238d3113f227d45e783610e6e17c430090cd1a5e0c6467d908506d2492415b854ca19b0d8439b86010be21cd45e78d3113ea1a8496f9085a1c638e471586b719f61a6e0d5830e833f05d41b0819f043f1d7c1b789f913ea140c3aa87530c6a18bc7ba419f82ea34b44fb89f300922f3c04a835b06c234c42f380ad0162087c7169297025e347426781070216519c3bf87c30fde067c3b790cd11061ff440888b30c1e498446f94230d3617843248861897e16a4689469b86c21ce434a8e57040a0e4492e460f8c16) (ReplayFast.packedGroup 6 0x4cba3f5c35f04de49d41b581a3224207cc32f896d12d2174c3039115222e17543edc0d5084a5094322c0551fd11906137835f06d64c4a029c3492321002e006800b00a6313c9988c77174a0d648c690e7106e19041c28c5e8c832e94623804906be1efc3b993ad18e5014e00580db02a60124005836700a600346b585210c0e445434a8641283a379c35286450fb6207c363c4ad15a62b5c6138df30d8e365c42f82a324863b3a363c28306d21faa322cd31184e4ba498446419a62309c05a800d1ad61f2c3e790e710da4ba409e8df3099a134c2568de7021e11ea232c35125bd014e363804906ce002c006805319da34bc5e7835909ea119468492df106e439c871918d0e8648a405586091a4a1efc8e4844b0eed11961b39407179e34bc0068ced06ce1efc30391150c8a1f2ca0e8d1d0d4a119447287df0c811fae4538683861e0c340d483470d0519065e7918d015634b469787eb001a1914459828319da384c32088610c99384e67d93cf063239a48f446418c1234b43f5828313f227d432091e9250e518470946419a5a34bc69286bf114e000c18790730c8206ac223866f20f1229e7e086f10fdf06ac0f14683a8c208c2232c9f913ea498471c92290c121adc3608d2519f613f423291e906d243541a4830b03563efa322c2831a5e438c71c92290d82349467d836924920d1c1a482b7045a47a4059c17b0d69014e363800b00920034029930d21ce20dc05981a1114e0d642fe930d0fbe2394873883701b6498430483851b7648a4388844b0c8a36c20d0c36726b902ce049930d0fb21f3400680b3283a4d8a059c0b5275a1e846fc8de30d6e1b0435f93cb1bde47a41b480af86920c32029c00b01b6054c0248053012717f43b9926680a70124005800d17be0d6436383671846024c30387ef0f5e22cc02940939846184c612800d17be1f2c871921f099a3a04609869d021e48d2029c049222a002c0068bdf283a304c352860706ce184c14186c7184a014c5f783190d82418c88e906680a700345ef941d1826184c1ac896d12d6259c4b4872500920ba474088df11c2238c89a880900a602bc0598683011a024c0d094488d070ba40068bdf283a0d644b58967026604bc26684cf0216041c00a91b9023a420c7248682a1071afc24a405386b2091c0f381ed04620234a30812f01ce0394029810b020e10dc7184e81a45250da3f7cc230c263094141896d12d21c94871880522b61cfc9e586b706d24c5c41581e704620c3c18680a7013e1fba363c049001600343638bdf19da4c3487388370a42229e6a486cb86aa0e12363c04900160d6436386cb1a124b6c1b3941d0c0e3dfc68e46cb8a420122363c3590a421b1c9c085210d8e0d641b383851072181c3e68f7f283a304a363cbfd261a1f643e6941d0d0236a2290c3670ede1efa092c4f1284d01e6a258d6a801701240068127028e002c627899118be31dc1aa812500f21482092c04906ce0d54623800d189e049462b831506fe20dc41c87cd283a1efc3b586c6824b0d544c8800d189e012403cc373070a20e43e6941d25c631b2005c1470092003403c800b06ce04946cb8d6b1b7a420c1aa82a306fe20e43e687bf0c0e44543bb8695050e15740b2822f045a02340f3913102650496093800d024a14846768d3d1ad20d5493d86c106fe20dc41c90e30f9a456c3a08d67099a17f4225922d026514861b383510a4233ec69783150d820dfc41b883921c61f343a0941d09d21efc88a8d1d25561dda290c351070a20dc41c87cd21c60d44a0e8121064648a435e85211b151af6151819c8a4347a46c74125801a34246a48d791b760d6415186c10632067446591150d2a1c22090cd951bca391c35e400b86e601e40a39371024e01241b391190eee0034365800b1ad6420c1aa837f10721f34a0e92e31bcd002e024800d06e6049c1b391190bfa002c5138d6906aa0e1441b90e324523a046b0400b86e6049c1b391190bfa0a1c31f8351070a20dc87188390f9a0ba409b8201283a4434191922920c23f2c29088a7010204940058120a21b0dcc9718de48d9736ec6de8a71001a35241b9812700920d9c88c85fd0d9636a4a0e87cb21c648a46d88e818a0a1c44270846d25c11b2e0248373024e0d9c255d11925c501e60a3800d272e01e46768d3119f634241aa8315070620dc41c90e30f9a391ca0e8d2509563472340c6ab222901e69cb8147001a01e46cb8d6b1b7a0d5418a931906fd01e69cb868100f11b1e1aa83670e4a181c88a8f7f0d2a362c6f1855d054622540b2882b011a462a340c00d06aa0e1441b883921c61a04a0b8d3c8d031f34a0e90e30982362c72384b51bb91576151831522190b5e3e6941c80f34e5c0a38049001a35246bc93670ed636e4309836705460d645378a6b0402181c88a8f7f0d2a36a4a0e84e7021e1f2c3e78e8121c6205443681ef243e1cfc16b84d30d961b1c23e855d0d0201e29cbc147009200349cb8d6b1b7a0d541b386071efe379c9dec385273f4444a0e539786e6049c02483672232051c006939719da34241aa838510721f34a0e92e31a394e5e1b98147009200349b8876b272e4e7c4559223015612b40c993bd1ace0d543098e79870a39e412453bd86a20e1441b8839100a1f341248613283a378a9cfc00d273e359c6b0835521c24e929cfc351070a))) (q (ReplayFast.packedGroup 6 0x3582307c3610c1e087c0d7830ea2a70d841b49312a26332a4664911d8546168a886c36104a1410e0dd93709f9b13f48f48fcc9f1308fc8214f7d86a20b527acc83727292a8617e813a94d70d441a98c98919b0d1c4c7488f878e01ba446c59922b109ee0d1827b287d217e46f88070e7a1adc98b47f383d20d5c3fd454f815610aa163c0ab1eb101f63ff87fb058e083a024c7d90fba1fec40482a127de0902005d371221a1fcc62f885f174a0d544ca8991001a313c005807d06f201241c288371072439c3e6941d18da088c31d8607222a153c9bb86af0d4a31c43ed8e9d18ad217e714807c8fe7443406d87f302a5210e151837f257a0bfa3f9c049001601f40f9826f111d05d60bc81748f7f0d9c35087348d0718243f5461186ce0d3203ed10d01b6054c886807d18be003462783591322002c024838510721f34a0e8c6d06f64b8a03ec04906ce01f215cc3151085047e2b786b480fb443406d815300161a0c1aa807d221a0124006811f05724d7c69e87bf222a1d6434a8d691c920e1441d878d03c6168438386b711990ae60068ced144e049c1bd911906aa1efc3038385106e20e440287cd0c220ae46ad913109ce05ec7be8132823f1a0c3f9800b26be0d5403e8049001a0e1441c87cd283a141c093910b222a1a541bd911903c6047c0ee81650aba362c7df885f26211fce093800b06f64464341807d009222343f989f9291e0e1c41c87cd0c22507468e47f3824e0dec88c850706aa0e1441b8839100a1f34a0e8607222a4ea43ad86952216184415c8de31bca1d1489883230ac61fca446c7bf00911a0e88680db02a600348868d4900fa002c02486831af20a8c3df91150eb21a5472485a3111a36a22d1c3590b4522363df8759001a39246bc935f111a233681d93e720cd223688a86a5001a1efc3ac8e490eb636e434a850706f629b453887450a9e1bdc08f87f3a4ba3e24831468386f629b4538800d1a92342488a86950c2236a4a0e810f09ce1f2c3e7880510da0ae488486ed1b61184688a86070f7e1abc898868280fb443406d807d02a518360b2918a8b474bfca0e454fa22a181c3a286e91da23efa255c02b004a0362124c3750a061f6c3178756816718442d1864c80fb002c024910d001a01f41248d3d1a920d54676837b024e44643df8607222a1d6434a83851ad2392441b8839107620143e6878d0fe6356c95884e70266023417c8d61115602ac05981e703ee091c3048feb111a104a059c34d04661a2c05942f98d861c22124c00d1a920d546768a2706f6049c88c8385106e20e440287cd0f7e181c88a84ab0572356c89884e70ade065e099808d082501f6024800b221a0a1c03e819706b200343df91150eb21a541c28e49106e20e441d88050f9a204c3c6941d119a34746f18d8b05460b54083810b0b0602ac306837b15462a846f28695024e1c2435b86bb05f23fac0f381ed0c120d34124868b27d6153c35a48cd80fa01240058197001a1fce0938507222a181c1bd885f043213842418412832f065ca47838710721f34a0e84ab1a3919062f986031ef10ae62c180ab0c81065e2c180ab27520d6488a8695070a12ac41b8839107620143e6878d283a3794191864101cb1adc384407d8092443403e911514e250746d4800b06f6049c88c800d0a0e447442f93111f7e0ae4886800b00920d6403e87bf0eb2447488a941d1b521adc0068dbb1c921a546bc82a301ca05941698813119903961bd935f050e141c0f084bf023e19ba03ec00b25ca443400580491a120a1c6dc911d1af20d6415187bf0eb236ec0068e490f9e1e3440a87d10f6a1f2c40d880514de29ac06d8607222a1a5416a82d3020e042c08781651b521fcc0cb91531fd6182412381e703da08cc3bf808d28361e64072843700f9454e6dd81270d6e1d1438385a9239a368288ed10d00923424005837b024e44642558da9223a5072255c37b024e12aa898c7451da23de288ec5830156445434a837b0f961f3c402886d25c636a408784e7221236c437686419fd61904187510d80160124841c35f278541ce1af82830725217ea3984e08fb7140c2a68f790c6a1d5a320c19326dd0ae631a8fea82eb029c115400b8c82002c02482b918ee051c0ba46c78d2211b415d417584de0dac1af87db1b2e4c4c0068d6b10be0a8c1ac81f30c0e44540ba85d50d2a043c0b282d31bce2044352881b0d8d1f6e1af8ad315ae1fac13781f30cbe181c88a85d30baa1f6c118417586b2181c88a82310d2a02340ba42b98092002c0f9800d05723b3c15c800b20e6317c0248367001a313c1ac8275070a20e43e6941d0f7e445411a8c6ca0e7012400681f304e23b3e1b3860726824452740c5fd26821cca734c6c11f590ae615c86418c824582724ce491a9249ec69e4e499c9249ec8f04e499b760c646bc4e13856e0c2a453c26f03460dc49d847eb84de068c1b891208c8b48ec9ff46419c52002a15cc00b0092051c320835f06d609bc00687eb0572289c5118bdf1ad234f49d886c1279a06943d08d61015613f47c1826f0ba6181c88a9425222e19142ea4861a1ce438c8a942b986b209bc0f985d30c0e445488b85d50d2a0234053809f02ca21849d881a5034e0ae456785a514910ae60ae805500660d3415c9425285521861ac8bef184a0a8c18c86c105a6204440b90e30f22) (q (ReplayFast.packedGroup 6 0x2cda80fc019002e0362807c363201d40164358476a0030dd49d94fa3a1b60e1277cc15f03b92e768ec91fb17520c745ce46e586ea1b947094ef582320856277821502753bc665092a916a10716275850e83833be40e28ef50382073477841c59df2073c0e28ef09deb3bd40e390009df33be47d181bd03923bc277cd01f200a070c77c4217824e0d8c88c821703064f02745c363009a3a2a970d2e1110d4c261aa81329dc34b8c770903aa5c74b8c78781c51e0d4b8e0e381c320bd4b863e68132a5a30f2c29d8470a57b0ac4082527b8ada0b8a919c069276547ce88c91f3069948be27790eca3f70c9c18d8bf2a3b32e7c600831f17cd46b65d8831d177d44464488841070d127609e90e7093943d64378512a18f13ac24847ef8b721fba84fd41d23f63a7283dc42d09c2119ca124fb3a2224e527bbd0f52451021e1bd8086903b140c7bb87310e6e3efc19c86350ea90ea61d48503103a17c47bb482189ea438c402873d2466090a40ec21f229e0ce43a943379d3a3582092c12522860cdc2818f7b0c5e18d40a6800b161e2ce45a4836f0ea61adc7bd86091f662d6418b82a3032a431c40e88210f9a202412181e9164a0d7c4938923283a09445be4fb3a40a4d9c0058b8d161e2e3c2d58b4905322c940b3836123163ecc808485fa866238a092c14d02491ff672f924b0d1b46b420745798af203ca307c167203509467df873483db1fd484f4169889a1032092c33700162d245878147024a0c5c1928b59171e454c19b800b124e248c3079367053104960058b4902d207b45ac82a3024a0dac0b5412580162d645878b8d17222ce483d8613024a4af20f6c169154105ae1b0839282d3002c5878b4902d205ac0f641ef821e4764a0e41ed80162e445c68b3916b21a34587416980162c3c5a4816902d709c4592816706c2462c812416986d2002c57c8b0f171a2e4414c8b3906be184c0b48b8f0b5642743fe909882d32ce427a8359161e248449284b5170a09445be810f283a1f2c3e787cd24f6439c871881510be07b40f7918d02761cf416880b9022a1b24362816b02d248ba83dc00b171a2e4459c8613161e2e3c2d5908120f646767fb858b23390cde0a683370a063dec31a862f00160dbc3a9892712460d847ba52ab8d3a168a19bc14d25560cdc0058b49028e0d8457c8b5925a22e3c18c9068a5a32d641288b7d283a1f2c8738e9d257b12d45c248078c2613d415187250fe607a446f87d9100d4aae19b8aa186c22192419c1a30192098a19bc00b051e2e440a38af909ea0a0c5928277167207a45c6861316920d5c39292ab16b20a8c19b88330ff61f7c4738807900e1cf45508242a5570a3c141827700162d240a38af917222c9459c81e9171a184c392836924c2237c47187f310120a84a058242a4f71c943e587cd10be20aa938c51f20f548ee0d6830ea46b111c2054045895601142a6522d83461fdc32f51e198aa06442b6840a87d700a415a83eaa32f4de462b8c4f062a317a744ce891f4940b681d902d20114656014802301b145668859158a2930c841928dba80174d9c0054fa3a09206fc78f4045808a00b406c4f93868e0c2276fcedf039e3e4a7c7cf8f1f46073476f42218442499a898c2bb0699410e30186a90e653bfe0b3900882431d4c19c87348017002c77f800d02424de406d81bb053e41a2816c1bf1e0d048677f80db02a6048446b86eb1fb20dd400581bb010e0cec96888a304c2160a043c1272232021a801c4ff24e13ece1b7836127aa158c2b087329dff04841b783610726048406d8eff00153d36192901e9dff06ec8a1829882fb05f40ee4e5b8d1e0aea092c6cd024a4654863487f86b221fa72bc16718bd21fe273887e912b065418f9003218d200e87a8e468d1b0654a2b91d5209d0b0608c9196826b51c416081348243410c0908c77100636f49b3800d1ad60c8466e81670d19200e9b383610242410c63b800d1ad633748c58167204a3d34a2c468d9dfe00346b58cdd06ae233c41c87ff102608443468e5682434d9c09047fda05a3fdc2b187328f230d642d2419f8d2a168a090c00d0242067c6b38c9906a60df400680db02a6025444a8e2919d914a61b8945a8427492c8d68c550825067e090904301b60df414f937500150486821800d024235240068c4f04260d8439b800d1ace35a42d5933d01e61cd434a819f1ac21afc91488e10f1a1c12109c00d19320d8499e809506b609446ad8e2d0fa2200491e8ced06d6313c079821303ce0d345118a270c1e14a20cfc5691f9904867d99043001a036c00591312086048466c83610016336c2d5800d28ba3a3c84c87370c02172c2c68735256242848f486bf19a104860058725001a036c0b383612316406c72d8299204a0c9404a8acf028e309439b85f10c02067c2f081e704221ff440190e30f2245247168120a2930da488c834d056e518c4c74fb3a086003406d800b1f6644c614f8cb72292517a7d9d04300163d341b082511f6632a418b9131239b1a5439a4fb3937e270c06d91530c1e0a627a6d043001600340b3836104a2462c7a69025062e362c0878fb29e9b002c0b3800d06c2462c06d9153053202547a6518b8fea492c3994f4d86c20da472d8f4d223247743074529801a34f464c836104a2356c71687cb21ce1cd42948103028e00345ef8e9d2422) (ReplayFast.packedGroup 6 0x6444ca85cf016a3b7aa55c4c1154a52a60a6810f28e1529e0a6892700161dbc0a68927001614d429e83a1073e0e44a38810f154a12fc54a85c91e1152961cf8607014a104aa51c2af276952860a69470a93f0e7c940549d91de498449f512d84e244b207bc0fb01ee0022a4dc971016a27eaa4cc97b016a28228bcc36b22f1525e1b59120a92b28cc0878f8e94974c1c5254eb789fe1382700c4f71c010f3ea4a83a10746521c28d8517079e3adc2705495873e146c28b8ea322153cae1ef8f2aa6ab05dc1b19355221d524e157922586c64892a48c4c11549523e2188512a91b05640ad87faa91309d48f854878a32146c28b8ec1221551e61cf8459081951d60a3896ca2971f348a55473874214140638428a8e3249c0068a26a8df18a4213546d89f2442a835c695090d05561e685610b1a0552030c08301ba0182784d06b1e11519635992189ba7374c63a8df90b5a37526e9cdd318e616a46324dd38b5616bc6e951cf801a2c3a526cff107e529162cd86f0911b0e84446484787be473a2d9ca53148a1afc52644458aae211c222457d8afa16caa31c4e31c4951863098554a8bf13bc7c5523986ca48e2a2ec83f10de22da9dfc31d06fd486e9df81c3037a3bea01dc03b2435516e19c833b117e0c229cfd39f06fd3c060de8f00a8b313bc28888a11c71236627688d8a8af03ec07a840ea8a716ac18f870ca89b1dbc933544b8d5a4f92a24c64b0f1e222aa23c5fb2855453e2838127103a3f6446b86010be218d48ac4e078eb2381c46b85f1229d50fe2fd875b0e610ea63ac83a8a5af0d8496b50f5a1ea20fa886c76f221950ce1bc8750a8571dac70354298c6a509e2818426a82f0d441918f76a70317c42ef53778c021abc39c51998ebe21d2836c72503d2466490f4f8f86b204c2227c44f08553b7e76f8f8ea0d741b41ef83d920d5410e1b390429d8707ec761529f8c664dda8fdc34b0002178419f8230909750e442551db89ea4a7a46dc4f111b5448e1b19122808714ec02151c186aa505a334c4ed2382143a329c59910a910961ad8132825b13b42778baa80a319a430f86250caa194c0288455285204b20c3c339061904b6334865d284e186c32a8ee1084a014406080c5018e187c312862d01da0d94055800909ca47ec09682e327020b8400f818723b5509e334805108aa187c31286550ca6509ca14d32f08160e7c210542780a219a432e845506ca03f430f86250ca6102c9f880a5073e05c40b192b6a70302ac1708341263a4e049618ee112854f2e26484b5079519a602893cb0cd203d438847d382be1f4aa11ccbd256a3282a0bc8590265502e8719228a797014422a94170bf6102c3888679281615949e554178bf63d42a05c67907f6102aa04c8c517d9501e27684ef09d63082a01c89127ff2104365530b87da132a915c0b52585436e27684ef15fd265e27789968fe3436c575466789de4aa2028c0510a12199a010c021002e02a22cfcca1279a32d2227d1c9079507f60fe85de80a34c2c22780510cb61414214865d06c6194c745861f0c4a0e8495b83631d161fc417081850b3d3c6e78c83d11e3541b683683d320dd26662a681f72455262e276898a889f113c4cc930a9e133c3c78483d11e154c2e028934e889f0144227872b26154fee1ad8130889f0144282844f0ce71974339842ca7ef13949ba53e586ca1ce2227c05127ca113a46cc8d90a214fbe1aa901d870a407441c51c1a38222129f3c4ed0e814f9638e930ba61640ba4c5c3551f15167e1598e76889f113c4c5866d03c6196c28280511c5210bc7ed8828889f051c4c5866d0cb6113c21880510eb614241b284cb1fb622ac71484e506820d0c2ef851305ba50b4448815d002e01cc42081b1078a3b842cf86b70d96085c631498b93163be49f386250c3e1414093836527c9262e9f3861f0c4a1954282875b06ca049c88587390d621a9c096918302c23b843f1898aa7cf1414028842ca7cb04b439c53d986b64f162768f8a8337444428940518ee6142402886530c4a187c212819b06c619747458153024e04b49f84e8b82ba4f124ccc6531ea1262e4cc898b130a3a2c4cd419b80a2196c0cd533180d24e02333c77302a519861a382af23850146028866700a24f6433093308ccf199c7a853d98cd23d42330c0510cc23d423f1c1270fc54f3e2fe8f5080a34e5c1b180510bfa112c9f8840b08221ac49e5c04d24414f260469308a78b058411653c3812a4a829e0c5e100014af623692bca72f112c0cd5381a7f649929bcc5630ace0b7a745c4e32569014602885c51cde3a2a9b1c6c10d9a36d2745c44f00a217149b183ff075e3a2a874c13d21d24e529b1d3630cd2113c1f6840aa6eb0d547e74e8ba3463a2a9b8c477106a20fa9b7d29717814d8e22780510b8a4cc62fd867880a31dcc22780510a12148c21350c386c6430a745c5fb1d8910861b292b70e7101469b1866907820f0c035842107421424028421789da265a028c39102a6049c09f80d7019a0d9488c8295042e01448f9931d03ee4adc172405186ca446400d8e8b00a24cc410c4e8b86ca0134745823303ee4ada9b1c3c10842113c1b283f50cf21784395800105c24d76158933185664f42997c15d02be078298cc34105c94c5e1aa8f870a253be60ae8ef8a3f74b0c4a051d9814600ca86dcb2f1d3a)))) (q (q (ReplayFast.packedGroup 6 0xe84214947301561c644b84ed7804e03da54fc07b0837146455284f9074210a40138f2501da51b4078800880f7106c03d8ae10c120e8454f8ed7085213dc71e81349daf106c29e85430c7a03245474a9f8836244e1cf8a9e80f701ec06d841b122538ee2f08a9ba892144a489c39f153e2a3a03dc53d0a8618f420d860907420e7c03d8913019210a420684e909ee023405281350992139433489d515360d6c21992a30265244e30485430a7a18f420d807b1e3624fc47784f5098e04d4a4e88e510de13242608ed71f02246203dcf1b0a7a14d41d0839f1c7624fc477926109ea239443788b7026a13dc26285c9122601ec8854e3b87420e7c0648429081a13f427b808d014a04d471d8e3d89ca19a271dcac313aa38441ad84e525c1294e4508e10887f16cc36086c31585106e28c841b14a6019e1e6853d0a6a0e841cf910b087e019c71d903894a704d420d843114a6144c442910b024e3d12529c5430a7a18f43048a531c792ac61cf83a31e76121a529c431026a139428988870f9a2214873853d0a8e051c25f84c909662a34558897b0de22b0ca4a8e9d23ee294a71ece3d0a7a150c31e815306ee4c927a2c3a11536476c4ae4e3d8c12114c218814d026a139409a85131122210471e86cb151138f62aa813493d32a9420d841d0c76111c226910b13d2244c4ae80b51c792ac62aa8ab09e6313b4277897a9e570d843af83929e370e8428280d708512aee889813c955309c48bc4a9f8c0e102a547c39f23ba1032546c4e50aa9292ea4d892e947f0e841d184a494570c541a892fa93bf13944ef4a1f88623c9250cd2a32839277e1aa945e8a1b13044ef8145099212d4286875927e6287c2198a8f12ba2a3450c9307213e28fa50fc66b15762aa44b88a2b213e292a286c4e513be12d429e83a1004e140c2268427085218ec0558a1f09d6143444290e7027a1d64902914d25e2255250fc9650e3313bc38c49df8992130425a866b1dae2a9427289df12ca2a7c277850d110e1f34a0e93f3143d277e275850d110a221c87387cd1e363a744ef8edb120d3c6e78d88ee9e4b140c1d08027005a45dc2134f1ba55a39944a349df910a439c4ef92e91db625524efcf1b0e2e1b748a189de9e37088c4ef8edb8eb24c1a76bced7125e10d454b4ed7887210cc4894a2787420e7c5138f3107a20f647924e658eb24d9a513c3a1073e428c79590b28cd7289c3ad866b132a1cda6a8cf85070519ae2f0866b15af00046a84acf8eb64daa565c9c326ce433220bc4ff07420e8c20b4ab9863a0e1a552c12720892a561bd826a94e311545134a4989ca143444387cd283a13045304a278742140ca3749f98a0618f421548e989ce1a74884487786ce17f4399439586ce426a09ac877159e27e4a38813514e20d544748395073e4abc046812f0f9a20e496f49f991d2270e22e949e932b0ce49a5496d864e0dfa23dd41d234a11ea493c8391c6523a656583950a8614f429a8547073e04d4538835510ee2b3c4749471124e0c8c1c388390f9a04bc04680950826181c8fe48e9826a29c41aa8385026a29c41aa8395073e20e441e87cd0f1e04bc0468413081a51e42f0843127722a5243bc13514e20d541ca838510721f3409884e7292104d647489f910ee289c2a1853d0a6a151c4b692d7158e29243af876f15ae18f45678613026a0a0c4ca85cb064a16ac84a413591d227e42a385350a7a150c96b8ac714921d7c56b86130e4a18f43b7896d10ee289c1ac801f138606440f48aa5051e249c8ee80951ec63d2c09a82bf099a41b2552cacf0a8e14d429e8543158e26542e5926894934b5c43b812492db23a44fc8877072a150c29e85350a8e4b5c56381250ebe2b5c31e86131f7123a64748ad70ebe23a48a18ad691d30d844748877273a0492424c5fd109123a643b8a270a8614f429a854711d226541c8876f159e0c943b98ac70b964852474c877144e0d643b788e924ea51d2474cacf04ee0dac5138a490b4a51d243bc2bd2941173e3b98fde88b30d7490c43959dae05144b68395096a130455c8aa508c2043c22c8a2688eb0abc9c344598d5a0d9417082af1492046470786cd27e62b5a1cacacf08b22a542e78a711dae0d540a2896d07420e7c1d18877070611d41ca883b09ce1e34552906b0e1921de56783a106460c741938a27149226541b28877055e393426582dd13f239940bb8ad7138607a41c2883721ce20848c68609110702ac94d4395959e116454a85cf14e20d541d0839f07460e0c8e0883b0f1a0e5455284870d2a1c3423acf1b07b20f7c84443959dae05144b685cf14e20d541c1883b0f1a20dc873803f159e116454a88e9072a042423a8ad709ea463409d805d01063bdc4414877873e0e8c359848688eb0e841cf83a308e6132c27f84a50d6e1c2c3848f1b07b211d484444598b9e29c476b84bf154a139c1aa839f070a20e422c840d0f9a21da76bc5cf0746054c093850509c138d63bb800a8b9f14d400f94a729562b3c0a68147295251c44b68aa5057a12fc2568a951572173c76f8a4906d238d40c8818f0ee641ca71ac92728e20e841cf8e351386477476d809505923d1476b83d31e8d38d61af8e349db7249c1d0839f1386477404a8f5d1db60f4c7af4edf85460c6436183008b9f25b4493853d0a6a009c00f802d04fe0a2c14889f901b2) (q (ReplayFast.packedGroup 6 0xdac1af8393003e26744a184e51c11007e29e802725ae14d437d85cb003e16ac73a91d31201011621f813525ae1e9c4b84031828e00c41c88746806300b435b8045087e04d40da803109ca03da0dac53d004e06d496b85350df6172c4fd89810b564b8c81e4045805a1adc0b5843f026a00042a1853d0a6a0e842a38283028e011401884e501ee282435f929b13e103de21f813525ae14f42a185470a6a011407b8a4b293208fe21c946081ef10fc09a92d70a7a03dc21c8f991f2e1bfc3808f9d1f360ff4965403180020dbc904402d8df605ac29e8031004e007c016823f028e10648a687d306d20a0c839875f129610fc09a84e5087e04d4798853d0a86151c29a804525ae00041d0842b085e10c427e85110de222148718f9f1496487ca4c4419847e05ac1af800106d609c40f984190fd641cc54b884d1cfa0d32426c0310a8e213415d4a978df614f42a3875f0de51066000816b1f0602ac0f9827106d6051c37d92d706be0e4c54f875f0a7a009c0db92d70a6a172c0a3816b06be10fc09a80010742151c1cf86f1152e13f421384b3060e10c42898419110a40e47a24a9f8a7a14d437d85cb04462a5c54f89710f422b8254fc5ab20f12a5e4ce87a1128508fe0b5823f143f0e449b34747a6ce05aa11fc147000205ac4e6894b0e8e08fa4f4c36f1e551d1e29e85430a8e14d4000816b139a011437d83a113d21d1c94d86f08e8f00041d08747085d27a67d08f89210127361b582712241252e96b843f026a00044fd894b08721394a2c89e9141108fe37d92d702d614f429a89cd050609c42e5823f130227ec2d58391219108fe29e853502d6273413880010a86151c0a3804507223eac868823f20ad27360b580010a8614f429a8547028e525c0228a1f139a3e7a50fc53d0a86051c2a38535000205aca4b804525ae10fc09a89fb129610e427290871f3e51643af9498939b410411f907e938f05ac1af8865000214f41b581f3017a470a4d4c43f09ca04d22a7c54f258524de1488864920f1d7c7bd41cd9dc606fc0e6905292030e448088f0f0392417a47ac39103c905ae21f813509ca24040a691dd028e05ac50f8431087e04d41cf890711de24dc47a84ef219a24bc2d5851111161e3c4a3c97f0c9d241e48389469343504c4434947828e251c4b887731595241e4a38147143e10c421f813509de144444387cd120e268433589a893434a5c4e34907943e10c421f813509de144444387cd110a439c4a3816b029a1cec9868907134209fc54b49a186d6439c8c680ab000214f4013886104ce0d1c92481b6928f051c21f8135143e10c44a38a8f1351251e0b5843f026a13b450f84310a22221c3e6894711161e3c0a6890123ba0e7c94b89cd22de25fe2f08412928f4a5c4bf4901828e05ac0a68a1f086210fc09a850d0ede443427289a112022a5c4a3897f025a4a9254bc9c715c2275627692a6928f10fc09a8a1f086205340a3876f221a2404272850d128e26a64ea897b09de4a924a3c43f026a287c218814d028e1dbc886890109ca477400f853502d606342768511110e1f344d49297128d26a621f8135221a139421884ed0a22222c3c7888521ce1dbc480839f231a02ac74484130bc2193c48cc1cf03963bea480c4e50a1a436c48c8511110e1f34a0e9237120126863b78aca920f23f494b89a082d705ac148814d120e287c218843f026a2a3c0a389a8951f00044f4466389da13ac561416b804e14f4483816b06d245340a6843f026a0db41b78339143e10c44d487730e6e198c0f149a989ca26a447e893f28c224ba47cc361262505ae013814d23ba0024483814702d600b42a181ff071e0d341508a1f086210fc09a87730ebe13944d488f9125e436c49f88fd06b641b24d4c9a913aa526444c49a989da1444442888721c61f3495689c7243e2682483ca1f120e26a43b7866d0a7a14d489449a986c202f2483c2770a6a007c48380bd06ba2a3a483c277029a287c218843f026a13949608513110a221c87187cd0ebe1dbc4d492ad127e24dc95a8906951f06440f24a4986de1d424d4c9d5139a23144d44a1f829a2a3a4f4c75f249926c605592a08b6713b4954443f800214647004415882a3b220cbc43f0b662b943668abe8003065c00048d181564b0a1e8c35d10c90a265248a12832f527c32d8aca80f73ca41e88f2e80030e7c03d80010862102c552840d0bc2287c07a8ad681ef4b0c4b8406781e203b4004400181ee000403d806728da0cfc39b406791a200040338289026a065c4d889df128d065e28988870f9a0e7c1ad84e5032d2346552807a81ef0004144807b0e92442c013801f073e00b4209840b01ee02a2000c2890bc201ec1cf89e9026a51b428c800111a22a3a4f4c07b154a1784033850902a627a456b43d187a23ce24f4c39f0e9b03ec4684067829a01ec54b836f24b601ec54b828923ba0e7c3a6840d00ce27a254bc75f00f50a26a52948700f618ec1448609153e04d4289889110821b2c09a8513110e1f34442880509ca279454d85e11e360cc454b82469e370e7c0cb4a9fa10601ea54bc0ab26d90a2654f828900f62a5c5528f24952f01ec31d841d0b0604d4272897114964b0a144ca9f026a01ec2818f1b08a205144b88135152e0a244ef8a78952f01ec09a850d0a7a14d42e48a9707420e7c7844f1b89ca) (ReplayFast.packedGroup 6 0x5747a78ed9037e3d02004c34d029a0022789d017207e06fc7894efb8e2a0c2a76bc1c31ffd002600e8025005602a40044e8982c2058c1af8e8b27820d3273fc60706ce3a2a73ec36d06c2446273bc15f02ba40b273ac315070d390600e802b26ce02a251bc317064228da703c10f1e7d212613a88489c031ddc39b4ae58dda088a570c37104d92b7604a897c8bdb02544e545df8bda1cdc19e85de904f24fc41349cd8dd21d3a425c31522391e7e0bc81dc84532e3c5c886c116b1033e06791fb06d60c0c0f9835d06924cac42582e105ba05748dd822884d3137426f84a484531a9c4bd404184d2010413140cf819e0dac1ae83930f3e08a47c8479f86d644048619114819f1e7c1b5910103e60d74887822b030627344d480cf28312b5e0068b72939b0d740f9822b06d647c42b6917d223225ec7c18069139924064808ad7039650ba56bcef31597073c8044ac384d250e4065431189fa0f041884abf82320c6436190fe95634b648bd4aa586aa438254fc1fb27012a5e2268410951f10d428947b78f6e03a2544c7d30ea52a0627589f094f31ba4371854c94e313947124a6989de45ea530c09525ce4ab2016c1f304c6445c016822a94b30d548d488ce8e9f13fc3a74a4b8eba0d9439a4a3f89f21d4c3e9875488f7139c087847a844f18d4317854c843b0874113834c8afb1634347854c8aa70bd4178904085e73f541798fc2865b154c02c81c7108e0cb42be4a3b8d6650447a84a33a3664a5a513c3670f7e410c39b85f30a991f4e2c987370bb21f4a509c6dd1c8128262ec85950a99280e08082ed055a1f0c09149fb881e315400249f189c6143a4f6c4f513cb439c871918d0e8602ac304889e93b3140c317842c8003000470349c78002453a4e1c001201d266600089988843000421049a980024c724cec00123e509460008250875300041d44981800241ea40ec0011039190600086408fb700043ed42498002092210fc001043d25ee000942490af000442b49778002412a4b8c00121f125960008e768f1700043c5495d80024bf24acc0012691255600093b68f5b00043d6494b80024b521e4c0010791032e00080ca9287000481a493f80023de2425c001109516c600085b080ab000402a4041800201022a8c0010aa115fe000857e925f000473f40438002010a489c0012571243e00092b68137000404d48fd800245fa477c001231d220e0009182909b00047df47d380023dd22a6c0010a9900ce00080328cd7202499646638502099a0d8d103061a06c201dc0590075152e7fa83808a8f1fcc41c454386aa13947d1450d88723e2a229c7730af20d3221fc001046208b40429146882f0f1494d4135868e0cf416e409d800202748ec411f8812047c39c402d800215b4020401f800201540044001882e00b400f843f026a00044b2841b89d64fda20bc01f087e114c09a43a1907e21bc7084001887e04d420d8001074213fc4d48417253a4b0a20bc4b30836105c21f81350cd61434016801f12ee25744b8895508660c740cd453d865e0e0a291c327070d114e4ef843f026a00041d0843109ca153a20dc01f06aa10fc09a84e5005a3cc47e743cfa80638921cfd1371c210a264208ab8803f007c1e78a89073e0a2400083a108a2509a1e7c289073e007c0008451079e4d6453484c90d7e2a021e7c289073e00042288e010a4604d21cfc28900020e7c09a84531c010e7e00f83cf15020e7c544841b095a29a429ac6bf0a47139410b441b803e139428483cf051200041d084cb028a256444192c2879f007c14483cf138629e21e7c01f14b212d41cf84c7026a198c2608a6114d22a242198f81110a221c87187cd243e391c4f28a3b06e20a2400f8145283a256450983a3855e49221cfc39f0a1a131c09a439f803e2964144854b0a8614f429a839f096213fc09a8a7114f217242198a3f144e3b5c8ac439f803e2a0453483cf0996007c52c8289079e04d45388a790b522a944ac8001073e0e8c70888851112439c3c68e9d14760dd424386950e0a1adc9044289803e243c1e7813508362a2427684e50fa6144444387cd110a438c0a9853d0a8e148c53482891c8e132425f8a3b0de229841b9832b283a284a291c3cf026a139400f8a8907420e8c28084a50d6e085a144c3cf026a007c20d8a8909da139448787d30a2222148718153024e29a47238a3b0a462ac4265938f0511148e00f8523079f007c26283cf14b11f4e00f84310872527c53c441b803e106c55281528e8f10e40cd4419887243d20dac76b2685065e27291111c4905ae21c851281ef13e43a7403186ea1d5200fc14d003e00b609390ce803f007c47792d7125e05ac21f8135073e1394303840b210610c449f8e0928c223f200fc14702d6007c01682710ede271a016c43f026a007c2868f3125ae00c44fd843909ca14443b7910d110a221c4f690e30f9a48dca0e802c806305ac0188431122500c696b843f026a007c286803112e23cc4525813d21ce22143eb4031887e04d47988439006225ec022c4e528c100c621f8135016a04f4873888508721f5a00fc43f026a007c96b816b15ba25dc21c84e5151e2b947049461140500b64ec8a33004f13b490f401f8df605ac000802d0d6e00c47c180ab028e088c022801f0fd6065c27e8a3e803f10fc09a8439000205ac4e6814704e2))) (q (ReplayFast.packedGroup 6 0x210a56ec379287926664b2899895b30d249ae466186821982419c27910650ae61a882b8956b094c84247db86ea1f6a039c01d00e52ab6197946a879314fc1e4495586ea2552021c54900852a2622691e9206204ac09483c7013a00cc542c3b308191e1627f8785153e29e253ac44d239129b627f8a4f86c20dbc5274a65856e1a4a52ec4350872319a527c75f1512241a450c513114248a251fc529106d28a6111863b153e24fa511c36f0eca09aa50fcd510a1d27d615a91a093a31d7451f49a7934e0e0a4d2c16302ba4942160c2a305812516744800890930c541518f7c8e5f05840ae8a4e8ce70d5427789df070a037c875464b89ca262a2f6c3550907043c80e436d86ce212212dc01d005602a41438e7e84af05840ae83670bfa08ca0a0c25701b6096c1b381412232459450f8e888283036c0a083890716390455a414193a204fc1bb8483028217b412d836704ae036c3038e7f06da4cbc14e45ed84b60d9c06d816102ba17f41198e8b0ce63902255c3510a19120e12d908304b60d9c2a989d084b7036c00e802b0152096a1b6c7370e721c6c3bb425b81b614fc29b815f02ba12ac511864b0552096c20684471c520a6c4a2425b9446141406d825709564594270864b0a6e007412d840322d2120c398425b84ae192c154800b1446036c255916508221cbc39a825b06ca28a44d28439012a3da212dc64b01b6095c255916514461044397873506720aa428284e10a7e14dc0af8025005e15240ae836d0bda27d42388fc9079610a403f825b128b3be42e68605128927d62a2853f0a6e007413591e91c52488431e93588e5f14142708537003a0584017854902c61cbc8b9834d08e2488409f83108bdb095c0058ad9087217b47b4436d84ae192c15489f501b612ac8b28537003a0c8c52e91e924424d641b6831094bb288c28280db04ae12ac8b284e10552192c29f8025005e15242388fc9079610a403f836d84b60db24fac4ab135a095c53689f5086210e420885fb14e927d68a592ac8c97288c06d825709564594154864b14da26b453a843913ea275454249f58a6e00742a985070e5a2972325c4ab01b6095c8b289f522320d3c1c2883f10de1cb4325948f082127d61548a2304ae0ddc0a0813f06f6429c2a2853f0c7a00949e5842e8c970aa451184ab04ae299419c837706f6429c32589f494cb095c25580db1446459429b801d22321cb42828a5d9136104c23f84e0946f139c087832314b1288e4e884ab86c22ad41c48391223215e4255827715ba38ba255cab507120e441b0911901b62ad496b8299144612ac1b087351c0a4cbc223853f2595274612b916092e713949e248d389ca437225bc3890af2446212cca37141e0c6c505425781b6146c72088d302a227447ad851b26ce036c28d8e4111a625cc0a889d10a3229942638a7d14ea0a6c12b83650e5e283c7b48f6f086e1a7452a84b714b9095e717911904b2095c44f4a65898e29f429f85370a921cc439b836706ca1ad42538a651eb60a6c8a18a850de21afc7b849d1812a4d9c4d649738a36036c720897291a7036c28d8e4111a625ce9a1836501df131c29b85490bf6116c20780ef0e610db677c8f6706da2b724a2cadd1eb523561b28f1a91a7234c28d936691a7036c1be851b1c82131c29f853702be057446a88d305363be47ad85cb0c0a2b7246ac0db0a36390429b801d1fbe4554262922091a70524469851b22860e1441c87cd11aa274471684bb155923562638355070a20dc41c90e30f9a251435b88d513da25ca46ad0e315c227b40af816311aa25424a2ce390e821334099929712892b8618e86c11c721d0426691c114662516046894515a7181c3f34ac782be05845704ab582c205741b0822b0011288e0938e7c8c97151429f82370c7a14dc2a4876d14da2b1c569800d0c26288c1a88385106e20f4871878f274a2ad4703864b0bc21c7439c4e07886210dc9ac8a90949f181c1194a2f94d202d4889485f90be4982502c35513ff13bc4f5d45d070927762738a5893af053c47849cb86aa4b624dfc46108f526e641b883910561f341018424934f20dc87390e31299154e0938552933f04647e2494da31a5104930494993da20da469c35106a6269244ec70911a60e1a2a9c37b22310bce7d688ce81b303642a982f31f95154e17e85532075036683385531fa9002606c800906723c6a1b6c15f02ba227206cc00906da03641b58949128a25341b48951133e3be44a040d980120dac1b4836f01b228bc4e88a4f140a267c77c899a933f057c0ae819502ce3ffa06cc00906d60094015836d029a03641b4836f0a7e15244cf89a70de60e2c0a889dd137226fc9868f2b126526fe15187250fb21f7c3f988e5139623144df49b9a67624124d3c14d133e00241b5802500560db406c8369003a02a44ee89b9134e275c48249dd803a00ac05489a511fe275e05a8f3c9373053439282a313721f6498688f7221a3cc448a49b98fe644344dc499f80120dac015801d133e275c47d89dd221a27ac05480951c0d27761b4836b13ba0dbc29f85490de63cac4ff4f3185460d5c39281e910561f2ca0e49b980120dac1b7836d13a226944a2899f137250743e590e7261a053447b4f2b8d823ca618c90669e4b115c7f74f1b82c6057416e400982c2058c1b080089daf3b5c7794ed982be) (q (ReplayFast.packedGroup 6 0x960048032803b00242a691590c7a3fa40904009803a00941b28008804b009473b80588013007419c800906fa00940af805902ba181403b8163064e0c8412c8efb145900760ae816305ba00240128059003a173473b401d80ee1dac03b8009004a057c02c815d0c0a06ec29f853702c6172c73b87150e360c8418d82df061e282a004c009029a0074012815f00b205743028077141e00ac38d8059004a057c0ae8e771e260b2c76b401d9e360d9400e40fb8b82488200ec339004a25140af805902ba181403b8163141e0074015c02500b229f41928e768013009473f8008803b1c5418580fa80130164012801d005600244d680a91216025476c40fb84b239da03bc4b700b3009477c8059028205144784059804a05044788059130e1bcc004405992820164502899080b305044eb403b83d24eea017c34509ba1d52012c07701f603d4206807701ea03ec20883f900ee03ec078814b04f20d3c139828f01ea058422980db02be00bc2a4815d004a41447b48ec1000a3e9c79a803b00b2125c0a780830f2e43143d4841f0176138412d83111f9211c212dca5513be2a42012c077029614dc1fc80fb01e209e41a781610a7e0074012838d2442096c1e58e1f23d10e361f7834f8a8a14fc4fc842884b701dc0a582850a6e15141fc85e104e609e414780f101f6058406d853f003a00944f389b314aa488422781e906a60e147ef86090c7a20dc41c8a150a0620143ff842904863b741e5825b1c0647a2139c077029609e407880f501f605841fc85450a7e14dc00e8025079a09cc910844f152e18f42818429079647a41a28ec11c3e1d4c1f081551d9109ce3a680768297052c1fc807702c24d9c0a682968297114c0b0807704e609f48a1897d130e266c1a98385106e052c1a789908297052c4f68940869f114c03b827d130e09cc4be835302c2450c09f899a82c30e4403b80f502c1096e1c2803b0f36219c21e901d09ca0b144dc416180ee113422983f9152e10340b0898704f2096c0b0807708a6261c54b844d081a03c429f85450e960d1403b844d004a1aaa0b0c077089a103454b85450a7e00940b0834f068a1d2c1c686ab8d56113c1f7c3ef265d0d3e03b816104f22a5c226840d07f2096e078872d223213742a2853f206210b431e875923fe4cba0b0c077152e1cb4379845307f214fc29b815f02c215240b1829712fa032412d835313360e1441b834f1286263c0938940869f114c03b80c904b6266c379897d06a60e1441b90e3089a151429f874b06ee0dc41a78a75130a4f344c646f3814a1cba355c5450a7e10ac3a5872d2231173619083271459154e07f803f0f01114e0af815d03820fe422981bb0a7e14dc39085ca896f057c0ae8257a436413c12b902488a714dc1fc81bb0a7e05740af81cd0b9a13242e543f980ee03d4154438d81e201da0e6c1cd1dc6401c0e39036869f227c56391c912d225444b086cd27cd096e0af816106f2500212bc1bf1e4508ee3098439151904fe1c2883f10de29c2077c629268901de0a080770712242c0778933027e0dcc1bd8149120a24ec49188c521be2ae209fc14100ee0e24485815f11d60d5409f890506ea24ec1c28837040f438c9078e38827f01dc1c480ef02a60504475890b06aa24cc18e837f106e439c74e84b1123903be03b83890282131c491890b02be054c1aa837706e604fc1bd88fb120a24ec4d2872509da23fc1038387054650ec41b882b047a08ec7ca407781de050412d8077071a0d9c1b2890b053623fc1c388390f9a507448a84bb241501de46a814111fe03bc88c8e4502820d6409388eb01de0574729825b12560b3c7468e8f07221cac8c0875d21f6242c03b893b1d0e13d4321943a81df0504077815f02c6095c485839104ee0d8414188fb223223dc0f4835b0e6a235447f834f0d5624cc18c830912090d3e47f815d122a50740878dff0f96497c71f425782820df412b425b81de096c154425791aa081e485815f02c623fc18a8323120a24cc4518f4681df03bc10382570ee24d0a12bc14111e203bc12b890b040e131c499832707f1081e0a088f101de095c103916502a60a741bb911884af0e4425b420781de0504478816102c6081c1c48452840f03bc0a088f11216459488c825702a503be0a088f102be00740b1815d00560d3c1c6836706ca242c14f88f7015223fc19081671caa3d0c2fd9021040e03bc0a988a3120a233c1518ff481df1dc4077425786ee154c1b9829511f6241412b81950de61dac72046f3920a24ec29f815f0a9224cc19386f30d8241321fcc1411266242c478853f0a6e057c0ae829f053a172c1b383f922320e1c1bb837106f220dc475890523d624ea7a5c17b0ba93d1e26381529e8b069406a8266843f1dbc1b0821e9e7f19f42ec867e9e7b170c7d44f3b81fe01743bc478180ba020c3c04f31856a49aa795c6d7056e0c32768c46709c13a2e13a9116860f158c2b08730844b089410d8306910303fc17a8122808f22048f180469d130c8c50f4e7d8c1229d2421c351108515761a8855c9c5f13b48ba48e9821e23a270cc1271c3120ce1b88832934b0d944d2472f86ce1cba2efc75b0bbd15f60b1857c9c170da48b64a1386ca51923b1c763142517d62fa8ed080fb0d5c03e4e0782ae4faa6a8c1bb26052b863928e0a87d704a41f54843862a) (ReplayFast.packedGroup 6 0x2ac281837525d207a4492844d085a276430487450486064c189833b056e4ddc20f445388a6180412c495d8946064c0d189930b56059c0e947d586c21d7c39a464989460c8c18e895d1449039625185030de629bc072943f15921f545128649063a2572324c4a301ca50fc3248ac892bb284c523490786aa4bea3eac4a30a061bcc53783230946192628186f314de0d541c0883b0f1a128c38685a9097e2a4a072c4a30a061bcc53786b3144a0c8c35786a5044e0d541c088371076206c3c6864901ca1d5a324c4a30c3a2adc1bd837512d62afc523461d894613fc30e895d0eb21d7c5668a6f133619243ab824506820ce41a28a47130e0d541c0883910d6128c1cb839d09ce241c51290cb08ed192625186490d2a274435786b10fa9274632482270d2a128c35286a70fab2a8c51284e713a221c43ea941c8c93280430484a312ba1d7c53783550eb22b344cd861d070620e43e686491546507451289a50e72180411349a588d6480a324c83d0f1e128c4ae875b15921d6456687390bc2128c4d286489403128c4ae875f14de0cfc1b28367144a27049ca88390f9a50744c3495d8c3a13fc3a983390e6a128c4ae8aa30c3a13fc3a9836f14de21d4523874f0d2a212c1c68a2492bb187427f875306721d3c1cb83990e6a1cdc35786a50afe257236dc02f09c1187625186ed148e1b6c56684ad154618744838a2506ca1522483c4e706b20a8c34e8319021e484c4e846e985460c64955461d894613fc4838a6f0db62b342568aa30dda291c374861d0a9a128c55c88390f9a507451289f98c02108230ec4a3157220e43e6941d144a0d9430e86950be21ce230ec4e7072e0e749b845df8c3a177a4f3c6030e71278e1d9827293af051c4b549d1872e0e74087847c939b12b455149ad935a28924e5c3c1088e3b92491c39d07361c9449149c7a60e291a4ddc4471fdd0a7e9ca829f106d15263a28548936707a48784479872e0e742718478935f0a4c94549ad801a053449249a58b5212a4549499b89460c741918a47267228924ccc623139926463039116931f0c741918a43142628724c6c37b24f1261e8f48aa2930b0e741cd84ef0f79216e289885b1111260606485c092fb18240648a7492f7127c75c497786f622aa4b8c14712bd0a7e294820703460a7a4b4c6ff155d25964bc92eb12dd1bfe2758397073a138c4f887d312b2221c37f900492c30d4c7e7495d890a42924acc39d0736143c50f8885066620ba4a5c94b09c125561cb839d07363a943de49518d2a44524a5c46902c125169ca89ba921b140c37947d3873a0e6486391391501128e0a887d3121a2a1c4a284e70946131c53f490d8fa6053c486814912ae25142588a670eba450c4f192e90fb21f347169367135d25163e981510976297a4a0c75d228524fe2d48704894712c43e98a670e4a0e741cc839b09e21afc251493b872e0e64497c5a907c524560a3897891e7193432786090bc222c439b47d38fa6131448a87d3098a146c25d9367136a4d34545487b8dd64a0a3e9c4bb098a24bc43d87d30a3612ec5539367269a271243dc14f0fa624b425d84c5125d19664f686588fa71f4c37d863f0b52146428d893b086e21ec25d88f290f70e5c1cc871b217642942c5887a91e7146c28c84c5072e23cc20590af0ac2163c2e448f38a3613148ff85731d92126c45f814f03820784479493b872e0e6485b90ab23fe4302499c6b322291f4e0a787d280cf47a42e080c500cd19ee33d86a1029524be22d85fb0ee20aa42058731009a43f2495c89f11921d32427c76d26cd1f4e0a484c712ea24d442787d315c5213e4e5884f09e612c455e484fa2f604f44278a00924713d4417491d8d2a4dc248ac14f1221244e5608a1d121f4fcc55e490b868a0cfc29f48fb873a0e6c47d490586f214fa47fc69d08f523f62f08fee91f73af426c4879873a0e6408c849310f21f8474e48f78d860464707484f815618ec44f47ad8f5a213c91448f186ea14fa475c35d230923561bc833b067a0c4c3a2826c916b140c97c488d850e05ec2de81e490af0abc8dd81410655050e0658142909b00345b3454b8e4a07a41a9854a8387426479c81c320a5209e41390af07a642ea413c3df07b242923e9c4f50fa520764f288368fb70dc493b47d386aa279432c47ad899e133435f84908f5317c4015479b8c9a22d4930479780d622f23c5c26f0cbd1e1652687968ecb0da413b8e4d24fe068c1a386b7272609923aac4ed09de30623a6c44908511d2e56b8d528e5f1d94524471b89ee1124213421f88724a9a004c009043d1bce0048a4e8d570024536464180121e122e6c009145117060048a888b630024413457f80122822113c009044d15360048a788a9300243e945458012289a29fc00913a110fe004843e813b002404e40018012000229bc009138d12de0048998884300242104251801209421d4c0090751125e004898088a7002440e444f8012223221ec0090c81107e00487da8493002412443f9801225ea1f7c00910ad0e360048976869f00244b842df8012259216ec0090f1509ce004895c84b700244ac4259801225520b1c0090f590586004894a81970024065415f801224fa0aec0090b61052e004857e8283002449741218012244a04dc009121d01de004809a80b3002447e403380122132015c0090a99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c2898887112221ac420847715721a5490c8952894700b44ae897904d61d644ba875b12de0f944ad895f08f2253c1b28001086210e447683c113960c44a1485490c5e0e340768e1b134a00aa135c02d12be11e44a7836512ba000413585130966256c219896484d700b406f895712ba25e443a895308f2253c00084e5072e0e74443889110d6210423b8ab90d2a25d4170834104d5037e06f86ab0946037c01681470ebe0004272839d0736258c27587bd12d6264a251c0df005a051c886897108f24fcc4a743e580020e5c1cc85a90866216c1f140df805a257448a402d805a12b400084e501be0ccc4c240df80021394277850f110e1f3409988911082085496187c5005a037c34f875910f20f9452f93bf25be290499c8a1a87cb1f1400084ef005a139428788870d3e1d6c4358985072e0e7423c84770d2a0f944ac8a111d060b8c259857287cb000427784e50a1e221c435839d072e11dc34a847907ca0c9c18f8a11266a28e21f2c00109de1394287888710d60e741cb84770e0604dc251815301b6222c42e802d07320f9453b84b314ae10cc1f143e5800213bc272850f110e21ac1ce839708ee1c0c34a847911222104445885d005a1224009800f000e0e649df812323721e7496683e5096628f499a8a1690f3000427288788d3f0004272850f11222104443886b12ba0e5c1ce8a87155e11e423b8a310d2a0d9490c8a51157212d457140df800213bc272850f111621744c2802d12ba0e643b7875f029a1dcc1c88ae3127a2b7c06f893b0d3e39c23e2c02d0912000427784e507322614287895512f60ccc75c88871daa4b0c10a83ed0f9a15cc09981311cba003c0038e911c4222040e480dd0f8a4b3234fc3c1153100b634f800109ca261419984ef005a25742608ae312d621e67e78a7e8d3f00042728985066613bc28788870f9a04c4435888510e600b44ae852b073a149c1cc88d510f2431c36788c322ce230434f941d155e2aac76d8a408d3f0004272852b072e004c003839d0a4a044434f847691ab2574560890f11a900b600084ef09ca0e5c1ce802d130a143c1998887112221ac420898712d226b446a8a67153a4efc23b899b148526b600084e5130a0ccc277850f110e2244420886b110a21cc1ce839910f2431c35b89ad14be290496f83750656286a4d6c00109ca0e5c1ce86ff0c9211dc51c8a1113371a5499a49698002257454389691581261e00084ef0df600b427289851326143c442887312ba0e741cc875f158221e486386b7130d264e00084e509460e644aa930b1d71261e4ae8aaf14a219244548a30805b000427784e5005a261c533898f12b1261e016800109de139443c89850666261c7e78a38930f00b400084ef10f213944c28333038a224442087e507320e744428873218e222c42e8a13130e4b7c35b800107320c3c25f8a57117e264c2198eb90eb629da4c9c3970732295c45f83e30e023a124c3c333000213947e78a108fcb25745438a5125be261a016c00109de257427287e510f226144b58a51005a261e5098a308fcb25743f2402d86b200b44c347e5921a2b02016c36906c20004277895d09ca261428792a912d6221444389d325862b043e680ab016a1f940998a07056e0234138802d1f05261e000895d09ca26144b5814d127925ae1cb875f0faa1214752495d800213941ce839b0e4a13b43de4925800213ac2768ac0924700cc39848fb8aa20c3a3d2c2b70f49235654e8a1d08f30004a0e810f0f9e21b423c47ad811a178454b4453889a10b2000c4a308a62b3400084e709822a8a072d40f243d000625180e514de1eb42518453159a000456a84f1096a2ada434c12708960aa42fd934309c2102c19c846d009a09ca229c4a300022b540728a6f0df6114c26684f512d605144928e35001a289419187e1a382136604682a888a7128c0728a6f00022b542298a4709b224943f084e71546284c5128067282e2ada3f0c4a301ca29bc3d6c35500022b5439288fa89b3128c0728a6f00022b541aa8725073a0e6c0068385144a20dca0b882f156e139c4e6445389460394537800115aa0c7436090f70e8103960a684a3124a128c0728aa308a612b455b4453894603945518453221a2b340008ad507321eb2229c4a313ae0e6c1ce84a300022b543928453105e1f2c0068a2506b204cc0469297138213643f0930d13ee1876303912c88a7128c0008ad509ea275a072c4a309ce03943e5941d13590396251800115aa248c4eb40018946000455184e70c3a2adc1cb839d01ca25ac2298acd133e291c1ba8649144a0d9415787e510d211dc34a92188fcb13cc1ce839910e61f942484649873a23fa229c4a30eb2271c251861d156e03944b584f310f1039625180e507522b32072c4a300022a8c1ce8145124a003447f8a248003128c0728acd221a29bc3ac93f3144a187455b800112d628ac4e34001894603940008acc81cb128c07286950faa29bc324835508a625ac0a28583124a02ac71489f7070620dc41e943f222a20143da8ac9138207a404a8f5488a7128c07286950faa29bc324861d156e114c4838a4688a7128c2298a131449114e07286950946114c3ea8a6f0c3a2adc279864906b250fc5648383106e439c09e80ab107a1fe440291151382261c4fb85cd12ba23549bb49878946187455b84f3027a) (q (ReplayFast.packedGroup 6 0x721cac885116d0076591800f06b608f45b2801d099a13542778b850eba450c59b81e9272a20dc41c84c510561f3425d82a1084a04c45bd808d021e45545a385730775007611e8b651646003c48d9395106e20e487387cd027a04ec00e8b37072a2e144828365168e507425d8b7a872b00049ca88390f9a13949f7842501fe025c3c0401d847a2d945918395272a20dc873813d0156003c11b850307ca2e14485875d113e11243a6862f0c6a131400e88c90042386a1f2c35b13fd0e56007875b132a4bac007423d921a003e5c58395166e003c5c3926311ce210411e86cb16c908f65c58395166e003c5c383e50c264d9c3ba8e3d1709003e000842316ca0f940508b85072a2cdc5c584f5123613941aa93ef070a20dc41c90e721c61f347b5918d0e8604cc07f80b9016e08f401f82fb001d108e04983e597160e5459b84f50e4a2c8c0f483e516ca0d4c9ca883721ce438c41582fb1ed646343a18101015602e405b860900024e5441c87cd06a6246c44f8b8527de13948f681330f86025c3bf43e5872a2cdc59181e9171613d496b8b8724c6184c47191b71012090c0c98b87166e2e2c1ad906d05420bdc9da8b56876f20ac150924885f71c9487390e305f620aa1cbc32323810e561ca8b4717160d641cb8b85076e19645b243b7872e05445c24397872a2d1c1ac82371716246c27283b716ca0e1441b883921ce1f347b5918d072e4c221dbcb8b072a2d1c2848359026e0dac1ce8b87076e2c8c1f28b89084611e45ab91810b4911e627a83b716460f945c484e506c20dac93a8b0d064a450410392490a52095412581af05420adc9c092ab00564ddc5bd442396460d845a38737017a492c5868419864a4df21f2c36106b21dbc886944d017a1cd45bd85e1161a1a54087941d02ce1f443e78801102a4a2410743b789ca0dac0f982711c12218421884330f962dc4a0e86071fde2dea1cec36107310b9617281651db90e663b9939c872b2e2c27a839516460e645c2815116ca20749ca439997160e54591835b0a1213941cc839d076e2e243bb92b5042e004c5ab43b796460d6c272839d0a1204dc3b78152873b13d491b8b89256a085c7e78b570d6e22a45b2439989ca14245c5839516460d6c09b83990ee646ac5b2439b96ca2c8ca2e93948733054c1ae939c872b08dc48d826b16ca0d541c288371072439c3e68f6b231a0e541cb89ed17090e5e000855321ad0e5698484e712662dea135c271019d037e1a19248805b237c71c80138d6e22a2007cef723d9001e3ad83948003001c23c800f15b6037c53f835504d600040a28385083224d2007c26b101a14aa003c00f000e14ac135800109ca20340099115138a43742514013801e004c0038001222a149c275802c866702348e040138666003c000801306461d1c1358145095a245a009c48907ca003c003801286670f9400780070002192437f801384d614ac0939115005a004c08ec0710103108c7f54013a22a09ac00084e50026272c03f89b5089a4374488402d84d6000427289bd028a437448f40138a5609ac283812709c211ac113860127ca12cc50b400f800e09ac2958507024e037c000800f09d6299c4068a7707ca295c25483c114be19245088365088e272c39c84e1285218bc300846b0055003e295826b01be0004272839d07361ef4009800f101a29da007c00109ca0e741cd87bd0666143c44387cd0266221443980df07320f9452b800f12aa0fb475c400f81be0f9452b852b072e003c2928399005a3a541fd83f71d5a385475486fd0b560edc75a87451d6100b606f83e514ae037c0008397073a0e641f683f51d361bf48638ea1093e299a009c0070a56037c1cb83991da63acc74f875b07da29dc1f28a56800f1a5400084e5073a0e5c34f850f110e21ac23b839b0f7a0ccc3e68131112221044428873005a004c007800707321f1455c92df02221ee4040811d09261b3a3e2c52b04d6203434a800109ca0e741cb869f0a1e221c4358477110a21cc06f839914be29dc35786a507ca089c52b8feb09521adc8638a668d3f14ac13580df000213ac34f8a67101a29dc1f28a570952297c3248a11071a272a34fc00109d61a7c367c3550a5609ac000880d028a1b3c55389170f3b3e1c0b546cf8d2a09ac29586af0d4a089c7f586b7095a263c44e469f80021a542728397073a11dc9ff88708a5709ac06f895d000213941cb839d150e0d542958aaf028a24f486e89d3070a247488a452b92ba14ac06f8a8706aa11e4571800109ca143c4ac8891063a21043f2452b84d6049c8f4892488f312d44ae847901be2a1c492852786aa27ac0004479896a130406f80010a4e14ac35b869f08f2297c3e98a668d3f000452087d3148511e626080010a561adc1aa847906fe0c5434f87d31cca251234fc6fb12ba244a295c26b0eb2235a293d3a904d5128e0a2892c88f320e43e6883704d60004272839d07320e6c26087591fb211e4275882f1d72108e211858288f309ac3ac8a950df6257454e941d122509ae016847904d6258a23cc02d01be255c1aa895d12f20004272852b001e0e74293839909d638444ac8885110e224443987cd1082124c86390d70d6e0bd44a9918906ea0cac3e3894f118e4b7c367426b895a00b406f895712ba25e400084e5072e0e744af8479129e0d94135875912ea) (ReplayFast.packedGroup 6 0x20f43e6878f07864a7c1e4802a87871f1c4f686cf099a4c22054c355070a20dc41c88790f9a3c82014c4f712161d748a184e126ce131425d85f90f8a02a48d1802100524b443a64087808a36cc0438db70292003c0228bfb275a341c27a89e50f960f0c65a8e2d0976369a1e1c44909ee445430387e708164a7c053809f078645cc019812907910f0e30387e7014e4a7c224840b222a369c87e941d1a8e10841e186390e35021e6d983a91b6a01143ae9367196a13e4485800f22861384683845f010e2fec05a84bb098a369c6cf84e7086e2262043c0870a6e0d946d388ff1a8d15c60d789428a87008c1e54275829201160a9804504ea003c6d8880d094637cc66890dd099a150a1a7cfe9069d150e2fd844b0e221414205804d23464a643048aa50e8512361a088cc84eb011413a848c86db076c0a942758bf61c44046854283b744541b6857106ce17ec745804b03e6049c13a837723f218440ed868b029617d401543cf89ca0f3a246c045001e1bfc95988d50dfe36dc27293670ed636d42fd844b0946102c5fd92b5258619a46bb80ab016a1824216842b1a0e13741b681f3114e0dc4246826c8dff1d6c4ca92ea86670abc70c8fdb06e64cc44514045801e01146d8833319a21bfc71a90dd09ce245237fc0451b62003c0068d610666334404a800b0eb237c41918387107228cc26883510f9a04bc37e920b1a491bf63ff835103d252143f943339b6200346b08351001637bc1b383331c6a0e1441c87cd0c0e50747bf8ddc866700346b087591be20c8c1c3883910761f343c6941d1bba181c88a86950666349476180331cb231c42d59144866700346b08323070e20e43e6941d1bba4454352869506ce4ddc3038813106e0d4411385f5083e363c151868918362ac4266833305a51a26281837b024e14ac27080a708d209ca022c00f0d1201146d989590dfa10c421a8dcf26ce181c7f787772896377c2f68d628dfb13941aa86fe808b1a2400784390dfa01144698956808b10e4022864b0ce638a4610404586ce10e49b38607222a1ddc7bf86ad008a0d441c288390f9a25cca0e8de08dfb1a24272800f24161bf240ec16d02de207234fc69f184124f695689358f9a221c0b54689a416003c49a84391b66140c1aa84e50ce6437460e83850d12334a49ac00f126a24f41aa84e513be437460e838519a6140c344c1270d1124f649a8917001d24d6007893d196a02549e192e5126924f6007893d001e1efe28381270a5602344d885828db3257c21645458eb2410c2a287bf07de1b64a19495f885e111c713495d8246256e8dc801492b3234c66949578c96335a4aac89112a721049ca404599d601146b2494f8c0617cc01549458d2a0e3499b8708927b36cc6838bfb127710e42728794926b341c5178bfa925b3eb455c492b8a521f2a492cdb726c635da48fcdf71f76364248ec90f19ad1e6e2d4879a92370d64099439594d2439c1ca491788724c5a48ac4c11bb9244e28384e108d20dec4f1481d8f0e2072488c4bf180d243e66a86c1194d241653490e7110a13bc45b48ed886a4a9a46ad2a91969215e1b18127055e0dcc9888856918f16ac192870c918748ac69348c1839e3c1216ec2dd18411e56277879514d121e66f089ed18211f4e3e98836875b0eb4205400180023cea3c0c0010f0121c60008e308d33000434c485b8002519a418c0011c0d005600080148f1300043c4477980021de240ec001106114b6000852c8f0f00043c3477f80021dfa40ac08d0fcd1f962d4870a8fa72ee44f68cd68f8f2f3460f8c1d1842301c30993d28f8b1f9c2b591548bf313dc00b901f125509d61bb81270bfe0d8c0f982750bf252248be80a702960c0c56146ffa78a37da37ecdb71a0e08fc6d946d38da610e466946d399ae3214a308cd28ce719cc2a146cf9a562ac46db421d856e087234fcbcd047e3072024c725261a02d40f487a10d6e0122292c52911090b7660f86c117d908f61b3853e803b140c16e400f801e2bdc0a4800f15ee00745b2823d099a13a409383550a4a2c8c1c28689907219263e693090c1b023429542d389aa20ac30682d28a57445430384e10d12104c20891730ade45a400d84708a4b003c57b801d16ca149411e8b8506aa0dec26a84d3099a13a40938e2909c22cdc9ca81e9106e20e49f7882b0f9a1ffc43582a1261202342958649168e50741628b7b041e11a42f089e3082519261b282e50e723d44209869516f6154e1d2847685cb0d942f0872b05c914ae043853706ca2dec0878b4685bb1d4c36982dc8a4b08f40078af7171613b42924527a1c2487a292c149170908f611e8b85001e052457b4483a7564d9a11ec23d09061d7c9fb8b6489072e2c292823d0a12149c5918607222a00745b28777046a0d54a258b7b09062d1a293c00f15ee14145c58525170e13941ad801d16ca4e549e288370862438c90f8743166e182406b842c872f02341cb4525847a1dac5c4877316ca22dc0078af7110a22448718841118a1d042328b570d6e39cc5a344a38bfa141409391150552112c2058fe90ade45cc05382df096e48841e1807e847b4d9c11e4493a83a1f3444389f088f313947c54423804e0e6e8718394847b0e6c00ec00f028e2bda007c01d001e08f42778b8507771d749b3423d801e08f45b283bb0eba4fdc5c243bba6ce))) (q (ReplayFast.packedGroup 6 0x3747ab46cf816202b43c34085834212d404285ff04d609c40f9835f1d9e05d432ac4fd0d9d17fe1388aa904d607cc27e84ad10f23b3c3e381a50d25038e27f80e289bf06bc26f434b8ac250c2122c4ff0489038e3a284a4810b12cc0d080e3069602ac4d684b509fa17fc21887730ebe17445848085014e1f1c0b0802500d23b844e045ff81c626b43038b09222a102c05384ad21f90d2e0d0877303420e2c27e89ad01c612d42e8888f0bfe10c45849115138a029c25687c7111a1a4c4de92870c12477c8cf86b5069623ac1958e0d0d6e144c44290e309ca26c22ffc0e3096a174427e89ad0fa612d444780e30ba226b4838905d138a195427289b50bfe1e543809459189527366348c6b118a314a447c75f03412236053888f0d251f4e52e89cd085119560e78f0c8bff31243ca8ba889bf1bbc18740e3895a038a07cc94f09bd038e07181a107160a0c25a835f028e13f407c85ff27d201ac4e3865511a903e625980f913ca1b1e30393e881f3274c36387d304d203e40dc888d138d1f4e4f380690da648743e949e7a32a274437c8fe50a76443c89849e580d2271ca4586d28d8f13f44e989e500d21b1c21349e593a6274421385970d8d22362c686d281c712b4071465b8506005c0bc89d111ea16440ee40e38622279c07181a107160a0c25a835f13d617fc336865b111a4bdc0f185f513c606ac4f249eb89fa445430389d70f8e4bdc958869303521b4a4f3c31101c6112c0d08283096a0d7c4e984fd085e464c252846b0ebe44544eb919f0d692796373802a91f311ac47c40e383420a0c25980e3014e27924f1c30f13c60c324f2d1150c0e43f420549e3856a06a434949d782ee04d24e9c829132927468a686d2932b1b4c2c781e291f31b9c53246d383c623e40ee46c783c607742b38fc689bf23bc21f446d88da23bc36341bf800a137c78e81bf208d137e0e48f00838f137c4ca41c383861b4c79181c7209d273670b8ee0938f01a40f149c5828e06824e0c4e50e3226d2345c22f0456253c1a3868a937b20a493291d5253526d65d58b9b28c22e9a4d8c12d0e7a2eac3ca8c4a935b0e440d046c78d8e0d324cdc7170949265623586c7262200aa4c9c5df0a9a00ac311874e931f073c074498789ca28624c2c4ed0845050e280814292f7142490549798e0a0bd4386497589fe49f2441c36322091b3e3e3816286970d0c1a581f70d9e220c3fb496f89fa46d4314849f11a9209e27e84b705be0f1446a45758b1a15d20d0d367104e01444b78509096a06824b7c50912de054a4b9c3631d5d25c626989f0881f0e94207496f904e25dc06680d3257a00940c180a70c0e4d5a4b5c3ef0c8125a627f875924092596242841292c72fe4a0e8bd892bf0ecc053840e92b336bca0e8d4e92af35c4a0e8dec923b1dac9b349159b3a50746a148f98ace172246ac44b084d209e8b884a3104d2336a0e8b80918717f4a1548c1a1ce438c8c6931524c1209e25693670a12054c28484b509fa21e44134893a83a2d0a43cc0a706ce181c88a841326420ed411986b506963fa2413c4fd214e1f1c13947d3a56244523e3c1291c951ede2138e1b044d1aa61b386a913cd1a4e349809f00491df630d916c8ee30d448d5474d910a224c4484711a31a2db2349c69300491b4e46081c28d9f0abc37789c28d3f1edc289414386ee050a03dc82700f51a4e477808a8d1711ac34945f9863a1d1a292c5fd1d15128615a861087931b0444a43ab819e4d9a16ec1470051033e014800f0eea1d7c3b9876f019e0b7466880951bde33440068d61075637c46f98391028e17e460d927518e216ac0b3832520be40248e58f52875737c46c783190dea363c921839120cd0b760678029001e1dbc3b9875f05ba0da42728391028e0eac21c8cd31bee30741ad92970f9614a40248d268757501c27292a70a22335c369852517710b7616e836b09ca0e440a383ab19a637dc6c88c1d06b61df494b43aba80e139421c92a7123a335ca2c8bb885bb139436992970f961d340a3869e819f00a43b7875f0eea003c1c5839105ba07cc06781470756358460d8df31be20d642d28d8f114e3b3a1d5c0cf03e61dbc3b9875f06c20eac30391151d9e1fac32f94770b0e48ec21f43aba80e07cc2728607222e02341d58511087230746fb8d631bea1e446c843ab89ca221444390e30f9a1b3c099886106b2359216ec02907220e2c3b787730ebe1dd400781470bf2501c30383c909ca0b7434f82e90942144421884390d16102c1d589f11bbd12862728885110e439c3e684a114d202c405689ef1a5633ac7b58f8f01fe048c085895a85bb17e4a03877105b90f2688a86070bf2501c7a890c30e2213943b883c90872230a3b8d1410e9b439c8718a691a5234ac4628cf8826b04d475547118d3e138c60842dd8dea307c5f682dd1e522f722f7c15f0bdd1bfe2c582668d9f3084a048c1e8d1710e421a8dce8bf337cc6f78d25275a306a250ca69231a34aa1e4c513110a439c9248a691a55011614188f880530114014827581421dc42fd82750e610f0e0d18e1284eb116c8df84f70e221dec1a740a98be20502043c323094100a60078045010e09d4263802907860f2425d80a887930d5404a87d307090f0e22484f7222a181c3f3840b011a029c04f856f01521a948b98fef02520d541c288371072) (q (ReplayFast.packedGroup 6 0x244031895c94af295c1d6c503089a10a44ec8503067e0cec1ba8309061a22fc53c83ad089d295e1aa837f10721f34a0e8837100a140c226842d13b2295c68e81e907d7140c1ba83eb0a92295c1898349056e4f4252bc549083d0cde19b8d3c920f37946c589071bb928661be83a91c91260e52b8a191ad123ee1ba87590dba260c79591af11f61cda53cc5f10c02057a53bc09d0821271639a87370ad2096220fd377083e2712036c44d0a060dd421684290a920fac187830d00da0adc04e844d1c360922229c63b08a529be5378d2494e333b464c8d6b06a627aa537cdf313d637ba4f2c8130ff6079c4f2426786a630947bb8c1a84bf0d443c8826704be269a536cd850232373251fca3f0705280e0b38c568db71c94871882b1c721ae450145f78eb6115428190330db506863ad84550c52068478185f70e65287664c8cdb19a2286c66449998bbe1d6c49180330bee2874090443f8eb6266421f4a6784f252021e4c6130792456a52ecd2d19b2359c2a38d92937b1e3438548599af220ce9e6941e847308e417f47d386aa21623e0d47d1065037e1a380de836736ec6bc8c5f063e36e42d58d09032a1f0429781b314ba41243e990b08f8336ec6bc8c5f063e36e42d58d09032a1f0452e89bd20ee36c4361909694bb36ec62f831f1b7216ac82690490d8629742e847c1a4da1f048244a6586b2390a530c35910fe1a7497f4a5f8e72107c0fb935294bb12cc6d84a57a2920c8c63a4a55a48a3092301c603225621fa4f2c36713c9180e087860294a30dd41954a4f87c6016c104c77f0411212687391ee8c071a744244285850a180a526c4ad2672332451b8c98949312b46d44a47895a378a521c62f071a089c2a689a494830d549cf8d8a947b50749fe4a399a5e347451b8cec946746cca0e4a3186464e7a517c35514560c549cf8c128f331dfc3cc92cc945b0a149aa4a299bfa309c4838d96944f336c5dd8ca9120f0c744834a25a9064e5250fc41f0e71180e30182af03ee448a50ec15f21b1286e23088fe94330c9c6274a179ad2043c6f2415b82b2056c4154a159bba50746b0496d92da31ca508c4f321d1060e0c180248f071e0c00a4a0fa4521afc470878d127d191e2d48646941702ac8d3453f86ca14fa1e4c8e31012238440f83c88a7b0dc40d181411c25099e27a86c1063a1e843a080ab11c2239c133881f1082064c29e82fe93ff48a44ff46bd8d7a20da42cd41d064221621ccc35f0731151e18a82a30a8e38ca504ce1701564f5a2a5c3150546152a503ce6908c90c1e3ad830694030d6492b49ff9ed6463471c80ff01721b044ae492d8d8224b24fbd0c3268127ae27a85268e470d9c2e944a183e60dc4250467f85f620da33bcf6b045708ac8c6462b8eb6177c13485b18a5e16c2189c3750eae3a4c189441f8d4a1abc20f45b18c4616c22f7d14319dd0c1e2ef862b050217bc2fb83070ced19f62e182930cfa19fc79f85f702821c8c350855103c5279e1ba89e386ce278a4f2c22d1d4e1ce24f1c2af2622180a4e9ce9d194127461b1937e8efb1a5473d4603855e0dd4301418582ee0d8c1ba82af024e4c440c2815f1fd61df42c146039cc6026c37581ab22d910f6301872b0be610f44e2d0d9083d07e60fc890093834e5465749b9a72a2f02172c1e905c926d60d18f3c93632ab43f947ab8efe1eaa4d6c6cd042d26869b186bf1af9266e723922917e5265635f8216932710cc289494f89c6287a489c9a10a2524061b8918491eb030c01248eb8eb625d2447d2870f8e0092368c6d1252d0f061e0878a8f4b3cc4139478b89fa476a36cc4db0db106863ad81a081f3477c07c46f9824e244a1e1c37107851b8e1b191c48a4b0d9c29243ab80d20eaa36bc6d70f491b860f9878a8d8f0d4ca3d468b86b626e2337c2371aa1196e1c889008bff0d6c53044a586aa149a236c3670bfa1ce221fc75b0bbe09a2196c4e506aa287a134c36501361cd2115c0ff0f01087689f801483d70d943588732834346d4371899281f3467c2bf40d587be0cb2034c1a100d209ac13881f306be13f425a86070bfe3b3c06a87c7087d01a60349366810b2bf495a8aee80d306843b984ad26ce12cc04280690342051c272821d096a223c0f590db0a12385c27e91810ba2143c44289010ae606e430391db081610c407c421d8966021403481a1028e139425a888f03d614248c085d11dc107ae5888b01162a071e309866883733c245bc417388665182034c06926cd03e657d8aeb28c22bfa034c4b3038e06840b9814701f20a0c1af81b900d21b1a0dcc283132a07aa07cc28306be0da407c922300d206ac9f486f90456253c8fd821c81f31b84994830f1e560d1c15a8069035605d407c4173838e0684141835f071612d44e9865b03d601a40dc89d102e616444f38e6d0a0211b425241eb850607740f186d302ee163488a826903d5071e18881a111d6071c141835f06d206ac33786e1095a27aa337c9e3014e05e40f2866f0d15071e47581c70b2219bc88a41c7911e23ac41481a1050623d4736817b038e4a6c88a93c7095a1eea0e3c1a107160d7c41484fd085e165c0e3899a91d7068414184fd03c623ac1e2858b085d23ae0f187210da522363738e1290f306cc8ea85910ced021604293668fa712cc2e8478792323ce2115cfe50df208aa06ecf9b1e1e) (ReplayFast.packedGroup 6 0x113415c8c1b130247246098609283a1cfc5ef86b723ed0ae69148c25271e513c5ef41d382de013c1aa8145184e2f3c293939509d213c441b8c1b100a1f1c01d80ab0c6d05be09c816f05a205bc0a281d3009e0d545ef8bef062a0dfc41c87cd283a50d20b7c04f06aa05bc9f982b9028a2f3c60d8c2517de29540f493bf107220ec3ff878d05f21a549f285e126463b7215cc36506aa284c0a28bcf1836304c0f484e708c24e5441c87cd0ffe21ac099808d2432446c34a816508ee3b740ccc3a512fd05be027835503a605bc260814518362f7c5178bee82df05141be8e4906fe20e44b38bcf18362f7c6128bef0c621b0c1518a2f0a8e11340468091012e0ae4421807d0e4e1ca420684111d96046c08b81991062216c1d285e118121a640b785a70abd074e0278355272a20e43e68145089a2f3c5ef8631283a023460984111c3601e62f8806394f20964396841e809f013c031837d06aa01e40e9939510721f3437e84e9099a11340648a75026610a43198639011a09a42108e1b0eee1a8c2bf46fda72a20dc87190e700f204f405586fd1cfa1d0a37ec063272a20dc873813d027620e43e68079009e08dc1aa80db15a212b46f384e7026204cc07f86dd821a1e020e9c079009e018c0e984e909ea35ac22680c913021f1c2148de7078e1f4c04e8c77091b09e407e41d380f2074c9ca883721ce438c09e8743066f02ac73e41d380f2013c03183551ad60cdc6cb81d3015643a219bc31506fe20e43e68a3c83a735ac19b93fc80f3013c03181370bd201e41b29395106e439c871813d01561b743a187410c121adc54f91f703a6512c3568601091a167622690330856480c2ce802a891b123417046dd9be63a746cb8371055e47dc9d9938b035e1ab442a45e989ea3db219bc7d314ce31da03cd0e90156013c031813700f2074c9ca88371072439c3e6833709820faea0e8a151456362a0e9d395106e438c0e986450e81074e5148df280f3074c1b89395106e20e43e68f2b00f20b2e8718371089a1d0c92482070c120ad40d681af153e0b2a0e9c37d0eee4e5441b8839107a20ec87187cd0ff21e34533855903a635846b592291ad1074e5338371089a50742f483eb03a61d0c3a086090d6e1906216842b11ba12fc9d141d39bfa31dc38681670d2a074c39a81931fcd17a650a8de52452379a165c09d1c3600aa14bc7c70c6d013e14b806306aa113427e87c70c6e02ac06080c5004a0274208840d0bc20e941d982cb009e29c41b29395106e439c8c6813d1a6213540f491d72236365a165c5e9099a134c27a8d311bce07a4a0e810f0fa21f3c3e6880110da20e476e847d05960dfa2f4c13d0fb21f34a0e85e91a3918de27e844d14ea10a407c83c714ed17a629393fc852f018c1aa8a6f09e628942f48297142117a66cb852719f50a5e1aa806314de0a5c1b28a13271e0df43bb87350e6e4e5434a85e1106e438c2f48d31245234ba2f4d395107221ac2798527251e379c226808d09ce118490b429786aa018c5378a71052e13042f446318f9a109409784d10df917a62f4854d1a3917a627985271bce15367d9941c852f018c1aa8a6f09e60a5c6fe85271a5d0a5e031835514de13cc9ca883721ce04ec08a805d14e220e43e6941d21c60df43bb80ab24520c8c6988de7016e11342a685e9037616ac14b92710c1d17a656880db18ee0c3c791906903aa08240b690248a9b34c41be8777077a10ac2cc88550e6a1cc42f0928f011a3b2ca2d40638272018a23ac4750be218044b5854d0d4e269223ad3e51d86108435886370c81080e084895c80c7018c1aa84750752080c168c36509fe11340ec87c70182031404e80250822103470d85f1009e290c2a6874f0eae1cac98c42039432080c256837f106e439c09e84d5147207a48eb8a411a79080e05581d880fb204c3e68131025e0b4416a84d10416080c03e41d989fe113421684290f8e27641e3809d0822386c113854d08d6076475b447580c625a412284750c5e18d44fc8a4288eb4e5441b8805048a182437684ad147207a41218193061d119e40591a688a71a9c22983ef22da2a7c0d7809a83af1134214406386aa018c233813903ad09461bc83651c9e0944a1041d786aa4e541b2883703ae11d405584730a93140c226842d15b20e34170446794320dfc41b883921ce1f3419b941d027211d2128d3770c6218dc2a483ef04a200cc23391910e920d2427044758a0611341d4890703ae02ac2168053067e3b4411386010762102a0ebd0e71d9a34946c781e91091014e9bb8503085a276431a8549044e00cc0298ed080c70d5403193350d660d9488d8165055e46ec23a83750656152453c815f2702079c9ca88390ffe132c106808d1d8906c6157836506ea075ca1693b3002e06c20ebc36506ea4ecc88d832b03ae07542a48a79205115661be898280c704e403144538a922a7c0af43eb897e374a09cc5030192114a031c06306ea0fac36e813887d70dd42ac8d6119da0fac0f4833b075a4e54055940d106d15661ba83231be211341f5833b075a0c340768a7908210fae03680ab142104e62ac88fa80c70d541bf8837100a439c0318d6119da3b34281844d03d202ac4ec842d075a0faa031c35506fe20e43e68837100a439c1748a5701563b3409e81391566349426a85e903d21bf4120810b020e)))) (q (q (ReplayFast.packedGroup 6 0xef4027841f054e36ec6d48bfd0d3a139c08788db1b6250743e5847f89fa2302153c2a7182628dc61242a78e4a07a41ab8385106e20e487390e310561ffca46918d24c20a9c15280b9016e185c30a881d0419107e1ab8dbd1bfa28c46f343bd959e013a1d6c3570d7a38ca165c4d90c610b0669786e91a3909463ad85df11ae3f642c9892284131dac14085fb08ba179c33d873083671d6c2ef85b11331062e5d28eff17bd05b687390e3231a02ac94993992459014e64c8cdb282e3342027c04f00a605346dc40f1889a102a076c5ab064a13a203cc2af26f2172c83b858d1c1501b627a925680a705140278053029a32da029c053009e0822029c16d009e014c0a68079029a013c0368c5f1b7616ac0768dbb06ca36f43bb82b90e6a17842f8869510be09a430480c9089a472436a8db1141e3682076c1d308ea35e46d8831f0d86267c18093611b5101b60a6804f00da01e69c88dbd271e2162036c279029a013c6dd806d1b7a1ddc15c8e970be235e413486c1034e1e840f180ab0dfd01b613c814d06ca074c1bc84751af236c44cf8da90d660b9c7278251068e0d2405f80c31339014e0b6804f00a60534684835b27e636f427a906d05424e32029c16d029a013c02981b3089a0d94157938b0d62446c0c68e5f0315014e0278d09089a0d6c6dd836500da35e403c8dbd05a236c44cf8da90d660b9c0298e4f018203144d4406d809e34241ad8dbb06ca01b46d8911b01e203b46de87770c261afc84083bd210d03b62268365138a140c90c838d0e5610b40768a9681e305fc0b2804f1a1207a40ea80f11b7a0ae410385e124a503c6226850301e21b94113842c80db4ce4036416d809e08240b6841f029a013c6a4939106ae36f423f8c5f02ce0b2c6bc919705460b046d881ef14910b2e02793911b7a35241d6837109ea492415b82ca88ff013c23f8d79272220cc6de447f84f2068c96087ef03ba16fc62a8191014611fc54f85d9082511fe29e802a883f05b4027814d1a9234240f483a91b7a201c3098d7910420eb63e5933282db013c0b68209829a2ff20b6c16d029a013c6a48dbb075a08246bc43ad809e36ec6a487c118be059c16c8da9075a013c62f8d49229236ec2d5816709d10eb602781390eee36ec62f85ab01ea0eb481b8ecb0ba10b6634e810f283a44ac16c43ad98aa492ca2b416d829a013c6a48dbb1a120d5c0f4844d041235e40b68dbd0eee01b427a861324c643c483688e301560a84404824303260c241878339077a1cd4329842a84131ba476f91b082db013c6848503089a36ec6a4837502da36a42568db104120eb462f851f067e138420f847f0815147e9bb923f27da449a274d05f0a3e40221d6c3750a0611341d6833f09c211a41e3841f94f21cb43a943c7889a102c54b8c55251602721d6c3750a0607a402980ab1d9a1f7440491a7048218240c9875703ba29e462a840a841312b422680f1075a014a0b6d41d14361f2c6d88805048a07643048a0a818f0c7c8f240798c2607a427a915b236e41b447182f720a901b66de8d0909fa1f1c31b80ab231a202c01d404f809e01e4027806d1b26031c6fd93cd1bde082418e816c8413013c66c80c700da364c6fd93cd1bde0d4c1bf883721c638e4360816d896a37e2036c06d1c5201b41b8804f018e37ec66c8353184605b4157938f24923a5c6fc883712d905b60278c2300da031c6fd8cd91ace05b419087c118e505b61a9816d1bf213d41b888cf287620dc41c86092492081c3e68a9f1e560cec0d7941d00564ddc6f1416da82e11946f788390f9a507452340c7827201b6027837d00da05b46fd87250412308c0638a5c858b41544714209809e05b46fd806d1b26336469681e906a619fc9ca416d809e3364696806d1b2601e40f48353075237e418e8e33106e439c4248e9d015607646f7406d809e01b403cc145184501b60278cd91a5a01b46fd9395009e336439281e906a620dc41c90e710561ffc8c68f6b0202083405b80b902ca489c66c835303d21ffc1068ac501b6359c162816702da0afc1048ee680db013c66c8f59009e01e4157836506ea336469681e900da503203cc04f19b234b46b38353272a20e43e68631089a50740468e1b082201e46f1404f828a013c20f8ca9078e0d545dd813919ba13d49e68cd112fa50ec18e84b519b5107e1e38e29078e013c1aa837d1776107c66e84e919320d9415c8e970bc230ec07983851202037c41b44e989ea0e1441b883921c61f34064844d1c721d0ca0e86b70c121904664441f82720f1e0278c87078e33740a284e8878f051402783c719520d545dd8547083e32622a3d3f3144e0b44668441f862a28ac1bf8cd110721f34a0e947e878f013c643841f19ba0f1c274c35513d62eea20fc355028a2eec2748cd1083e0d941c2883721ce3b34036c0ab00d913a64b48a4d19b5107e64c814517763344279841f1992130466d8323093a02ac1d68453889a014a20fc47307522872063c2b9018e141422680f9885a03e421443c786e6031c81742b986ca512c700420d9dba1eb410641d3855e4e2c1b283790d62114a0b7c8e90f262992027c04f02de074c0a28c27089a03249ca88371072438c3e682b917de391c60d898109fa1f1c8e48c13085218243198639283a0f1c39f8bdf013a1adc04d84211c3626942bf42b98192) (q (ReplayFast.packedGroup 6 0x20fc01487cd10de4af4984851304e602342188435081a0ebc661440f8a0a049c270837d0a121ddc2078439047e41d4223816b0e8e132c448831d0932210473989c0881f43749fb84ed19c10fae1aa8385107e21bc27283c702d6437466f43c786ca01449a143bd86fa12b41d6c41b00510e8618d880287370e7c956430789ca0d5486e8385193620e43e684d926110b660f485fe85ab0df41aa8385107e21bc25a82cb9c2200a2160c4b500510ab621c835508f10a961cd8e4684cf1adc7398b2e84c74aa4646425f88360eaa106c3a1070906b6055934e83171dac91b416f88ba1ff205dc005249627ea023d06520b23f2c7db905b008e419a02fc05f0f5602ea0aec3431f2501de22a85fd257a01dc948861f0c4a1082080c6a508d9013e029804e81f706ac3fb40a580024832029c0a50c0e2a5a027c0fb009e014c1b293f10d621a9c2fd845d0d2a4bac66e8f511992512c66d84e702de057466840fb828a03ec029804f06ca4fc435386b10d2a17eca258f5108ba4b5c0808dbb1b52139c0b78db102bb4af422e82a905be4a4404e410181f6013c02985fb28963d440ae81011826139c0c58a550fc1062e1ad872506ca06b40c58bce820303ec080804e835b0d949f886a70d6217ec0a584df153e10820d0c4e706b620dc41c90e70f9a46347b593090262017404b80910405057607d804f00a60d949f886950bf6512c7a8845d03420574322940f1c7106866128c131836139c0b7415d81f6013c02985fb28963d440ae8de51bba503c914415d81f6013c02985fb289605740d08d2f050214a47ac41a186b61c941b2818b83d24e5426c939a82bb139c07d835b009e014c1b293f10d2a11742fd815d02de34941408e97147e0c9c638416f88c248a446f886b0aa6102a0aec35b0e4a07a49ca92db106e20e49cd813121ce438ca468097012227fa080d39508fe20da07dc05306ca013c97585fb1ea2379c27392d7054e36f207ac6290bed030e08084f524521d0409186b9055a1f0a01ac3650069014e0278053014717ec3b587310d42511c2f3845d0552102c16f80a301f619d203ec76b0bf61cc435093430672179c2ef815d217a00aa029c14d028a01f4027845d19b6326465b8bbb018633742328053106e20e487387cd231a507405585c11991030e3ad943f02da1a54664884b143632a443a8cd080fb053402780c300fa352422e816d1ad235ac9ca84ad106e502c6b040c3829a051403e80f501862ff46bc8dbb1dbe466a07ac0c31c9201f4027845d02da03d4612816f1bf903d603e80c3009e11740b680f5050217ec72481a1041a3bfc0c58c5704be31da0d0c5fb0502117431680c9095a3d1421587c91e4a22f20b7c2f3095a191207ac04f00fa030c22e816d01ea3654697854b1bf905b62fd875b0bbe4bac49183390c461d442c6867481eb030c72480f502da03d40618cfb140e2f3a0b6c72506ae0e0441c948d106e439c7bb83ad0fe62fbc152816e81eb05b469840c3828a013c03e81b306ae03d40618dbb184a34bc6fe82810bf611741608559134e06b48de8a76818703d403e804f0342342414083710bf611748de8a77018606b433182630c42189c19e803327e1083662a868c817f02fc95d41a1841a03d4027807d064617ec0d082cb095a099a165c32306ae13d44679417287620dc30490e7231a02ac22e840b095a10ac9008d25050219e20d0c1a1009d083607a804f00fa06cc1ab8dbd1a620c8c1b885fb058231dc0b3837f10721ffc94281e704190b0622e8281034651dc96081dd14ee16f400b819081eb013c03e835701ea36ec22e82a9011a028c8f08631237a20e404e8e33135e156207ac04f00fa03d48a4832318be068614982c081eb01f40d080f4858317ec8de83c681eb013c22e85fb0552102c07a8c55237a0f1c77f8c5e8343013c0d9816d0e4a07a417483571eee38cc41b883921ce20aca4682a5286e05be1ab918d0c623dac05c80b7012e25720b6c357009e36f41918e33059620e203ec14d00fa356c2738d49054e013a03ec14506ae05b4724807d02de36ec6d48dbd17fa35e434e810f05461b0416a93f9102105be03e816d1c9205bc6f28a1713b905be16c816f08ca281c41c82d71b1505be6cb86e91bcd01f60b68e49009e1d6c03e81a11b7636a46848d7912ea0a8c0b78db0834301f4027875b02da06846ca8c251bca34bc4ba909f1be10686027875b1c9206845f78bcf18260a8c4ba816f1835068602781a111d60b0467d41a1809e17ec22e8411011a06846c58edf1bb906863018a1b1b1d01f61ab816d1c92013c0f4807d1b7636a46bc869d09ce043c15182d514c2204440b808d105620d426b847d0bf61174207407d86ae39240d08d95142e0a8c03e8926834339240d082d997de1ba460941a18eb60e1c41c934b0f9a0ce40d083ea82db013c0b68d491ab6139c153c35325b6097626c842482db0514153804f060e09746dd8da91a1236f45fe828109ea0b64a0e8c5f02da1f2a12ec357077a09746128de51a5e285c27a84e705023e3c3e587cd02da20e42ac837e84bb0ef4191841f04ba28cc609425d86ae13d44678a39287620dc14083710c1221844d3825d14e9107e19188cf282e20e43e68a14877b37f46f38d3106461a7416c85a318ee0a8472643078eb60c1c43a8d2f1a3a286c69242a7828a) (ReplayFast.packedGroup 6 0x4aa45d64157806e055c152425fa7ee342a0abc50904be00dc0a984ef27ee13940ab8d0e84bf4ce4277825f1a1634cc67e831d0659097e1689339095a13bc034825f16622cf45978b17166a0c741a9894e84bf01a421c85131122210412f8d0d272a322a12fc4390a26224442084ef05964e5412f42cba55231fa152cbd3095a2f2c2718bd1178e14241528bd5026a13b44b08bac854b4ce45e2831d0e8e0b44575426386d20e8a0bec03f0f01015e02b8cf482af19a419b92c2822f098c59f4057a72a31f201bc145006e015c08b814719c9045e0a38b31022e055c68784ed255231fc42b83ab054a33d20abd3f3022f343459884e5024e045c68784ed25524ad463f8cf5222a0dcc1578e7311461ac4353859b1385045e1b28d0d09ca4bac685811718fe0eac88a81c50d2a22243c6808926be33d436194530e0a310c2d092ee822f2cc421c84e5254e226427580ab12ee341a01bc145006e015c0ab811700d200dc02b817d07560b2c0a384eb1a9610e4272851111161ed416ac507024e506c29542cb901a05f608b8069006e015c0be81471a96353c9598439004e239443787d682fb045c034803700ae051c6a78d47123a03e208bc03700ae045c0abc1471685045e01b8057022e055c0a3817c843313ac9548c9a82fb32446a584e50872226495380ab09d625dc6a34157901a045a0aac6910575045e0a3803700ae045c6a7411b89da087a08bc4ed020b4aa464840f98a6a3532032c1c7169500de0a28147006e015c07c846d00c903667ef836305aa275a044c36302ad01960be837b024e0b2c08b80d902fa00a40328b510d864d7c1bd88890f1a1bec082829d077901961bd8127022e05f406c80290a0e0dec9af8583015613940e288890f1a221403284390156049c04440659af61b0c032810518c1045e4f18332820b05dc37182e304e61a5493990ee81b305f44e88b6b1b7e10e43df40898c1a4a82032c6c3081d00de0a380f900ae11b401b8a1302fa11e414d935f005213ac3598f510bc201940448b1d06b607a470888870ffe4c8c10740899ea2178401484eb2552384465c888b08721e3c8b7864f260a30d2032c47d16d500de28480f900ae05f42368479005213ac1bd84e5006e0ba41578fdb1ce602ac91988a30d6e115488181bb06ca4cd4899869502c20414265850f08be0f34442888910e61e3424a8491128a1c1403283290fda3fc4411403782fa11e4272829b00524d7c01b8b6306ca139401484eb0a0e0dec093850f110e21ac10c8ad90be20d340448582806f13ac23e84eb2552143c4d58ca1197232cc44286c3087221cc883811b022e160c055869f081e4a8401b8c35011a023c0f181dd10e203640aa932088fb4aa465d447986f60d943568759003a49ec399446d901a03e2211c75b1fbd05f60348147101a0a6c25a898d26be25dc05592bd09ca05840be845508da11e423e8423257a051c4bb816102fa26341de447d8cde328223ccb07083e30d2236cd7b0cde318222acb6b1976107c6df44238872226220fc43927850ef65a88b0727c22daa07cc14501f10eb64d089248437009c7238d7a81f3015c1de814709ca0f1c10d8b6d16d6107c5b6850901f20ae210dc509078e1ddc1d6821b197a0b642f0913c875b139411f8dbf132a0eac1d6441f80d22654014440f9036201418f889525ea491a1f5c435096636921dec14700ae0f1c1de8b6d07d64e0c65e43eb85b21784a2543bd877a01a4014885709da0fac2118b6887d7139411f89ad1af50ef61d680f928950eb627684e5047e0c1e9548cb885ab1acc7888f508433049c28284e108be0d9439c86950d4e11dc238902f074a006c8d1841281f317842768b69163a184c0f4907d21e210c4055850501f106b630481ac80af051402b418586ca0c1a0abc185223504d630382b8811707d4045405f8486091c0ab805e80af015c09a83ad18f60eac03482d519e6141c0938218875b015c09a88d316590b5602b82d5026a33c41d6939518f614d41d543ad80ae0b5409a8cf1165a0df441b883f21c621bc7179463005233a42548a8f19cd099e37c8412826b015c16a813504ce0df41d68507024e047627084e5023a11ac1de4267967a139459f8217256a099a183c6b31fbe4fc43bb413580ae0b5409a421989ca38443248886826b08640348509060e203409a430786fa142410dc60709460ae210cc21906ca086c40688d3191210e40cd8327063a30bc63e82af0fc6284c7ed91330112468c29885db1135097e99c85f918f9086e4698c8d09da0ab41e38c888433234c64540578432015c1be84e506aa0f3c5a7880d16960e1441b883f100a21bc0e28029075625dc58c80ab234e18244e5851308662d1210cc05704be0d543ce830680af086416a825f06fa0f1c14d93f709da13ac014821b09ca141409384e108d6015c08e83bd86aa0e1441c883f0f9a21bc9848513011a10c43db411d824e047202bc37d27ee13ac01484ad09da14243bb82b917062cac49c8fd70bc24fbc07f928f021a41a478b8091064e015c3cc421ba57a2ca45cb81e9272a0dec99c8977106e09cc9af8b5d015620140be8241032a2c4a10cc25f077904d62828365024e181c9b3852b1ea2429c56c834d0432086c09a43bd89ca0b541f583c706fa0a6c1de840f122e0dec1be90dd06aa4fdc1c284eb1072))) (q (ReplayFast.packedGroup 6 0x3d9a17bd0c92176123c7fd406180c24272172c35b09ca04c216ccff9091e42da168c1af10a90b2e770865b2276397c1ff42538726094c0e140c586ba02f2060c45d05020d942fd93f10d621a9c0a58a9f0cc619e42c8809a813b0314060809d150a009215cc50309c10aae7e583911fb90a963af8fde851b2fe46018c0109c626520d0c5ab267d030e6d593a51b5d00d601b8057006a02cc061814d09ca48ac00740c386ba053400780cf07562ee499e82d8816702cc96b8034816700d40a68035051a015c3559455095a1394152806909de02cc9158b93164e2e544f881e906b61c9495a92c3042a221441580b921c6030a059c1cd00d213bc961850f042a071c05580b70172221c445886f172e24e459583110f9a1e3c1ad8b79084a04c40fe84330b52025c08481a10166193c3c485e30bca14b2152c2a505562dfc5c18b8116de184c219879a855713bc8bd90e7110a144c21a84391b8d0a962778311139602ac304813d21ce1f7c44288e50a2649845c184391bd50a3601a8057006e053496b828d00d20a5e2728284851b01a43558c2b15fe24f45e0428589da071c57d92a91779098e82e83912125097e0468eca806b0f1c01a4243a80e4fda110c36525d50396225840a806b00dc11080351b66281460e4035844200d402b803701ca281453184ef06ca1ab49c193f30e7232d46db85e103d2498c309907d11be238c87884330f9a202405c8d9f048612f46d384e306b646dc0fe82f720d903965fd938327e62ee4a0380e51841088625a8034839b10e43ca41a18d2e118c35d82ab0d09045e30989b2806b015c1998117034228141b28db309ca13bc96181c7015636dc22984e50a1e221c3ff8db3038e36dc281844d085210b44ec8ad90b2a0e342108269222a32d40f4835b006906c627e81d9052d068608b833309ca4b0c05584fd05a20a5a090c5a90866193a08bc03700ae0ccc08b8c1d17f613941aa838510721f34984808d06ca0e1441b90e3004e3084281883f10de20e443587ff1f9e144c26984310866301c7658a97081a2b646088607074a2ee423b82e52399045e01b83330242045a0becc190eaa1292090c12127ee13b41688c2a82434af428482d1089a1ddc15c86370bc217c406280c104d2027401283c5081a3b941d78609153610cc1e78c0e822f00dc02b833317fe13940e382d11805015e009812119ca045c2908056822f004c0be8ce518f6045c0a68b2c82fb004c63d8013006e0f945e1405780ae004c090814d19c9055e95a8f6b231a01740fe4121802600dc5028bc280af004c6788b2d022e31ec1d5805719ca13940e2888521c648a48418cf280af004c596803700ad045e0098037178613bc27292ad0f9a221c0e28ceb13e212b467440578ce62f0a009c01328aa004c9c18013098200dc00981170666036c0ab93f300ae12d4090405789ca4e3c02b412189ca34ac68d8c8513de4e5441b81210341015e70882151122046402b41578d5a0d9427293f30e72343c30085f1096a341c70893cd2586085c334888519ea02ac35b86090b3a081a08bcbc727e60f3c5ea4077a81e391a009c03700ee055c96b817d039a053408b8d291a6e4f342728217002633fa08bc1cd02fa13bc272850f110a222c87390e30f1e045c1d58e9d245234d46808b3f08720abc9128c4b22de17841ae88a92946166c42a8738822f13bc272850f110a439c08b8263036107360be84ef029a1394287888521ce097c3af836f13d20a0c1d58221258a4f5474e8259275e0734620425f89de1394287888521ce05344f482990362080e1ae89e92002075488d41b189de1fc49548c851d3a31f20bec4e509de143c44290e70d5605f469b82171ed61adc3c588a9105233fc71582fd1cc2126a0bec4ad029a1394277850f110e1f3444290e7091201a408b92b5042e46347b586b700ba22a467b89db03fa31f20abc157179a13945e9817d132a2f520bec157179a13ac0a68aeb2552420c5d64157895a2f2c2718bd30d562f5427692b513e22f1444290e311521adc3a0412189de439c7158515027a470452c811302f901de0ab803700ee04845028d0d1a0e06c44428e10830b108c0c241b1a1ce438c74e922919ea18ac6874121978e2f4c5e684eb0242143c4ca889117aa21043158ab9178904861b2850909c62f2c975818480ef055c01b812109de1224256843f00ee27f46868d211a6e138c10b850f25860854443805d0f9a0cb486b930901fe2204086808312b501de502843f095a0d94277848913c2341468784e313e24ad49618215110a221c67a805d0f9a037c0d881fd18fe17f41468077046107f61ad8425012204c401f8202836301a41658b3082434af45e38bd306ca12b421f8bcb17aa138c27692b5042e19a45e286b70c120abc187832d064e2e6c90c91bb226606a40d586a7004a04840fe802a82af00dc0ab82a509de097c50283331a1a341c7088885110e222487390e30f9a1e3474e922919ea343c0d89367222a0a1434a8c430b561c1435b8a50836333d42728d0d13c20d9463f835b084a04c401f809124321a541ba81b10b564cfc19541b1a586085400081b110460ca2199c03722e1015e4208056854b2f1c5e98bcd054a1394708888711221f3442093090a4602345cd8a2d272a2eb2152c4eb17a22bac3a3831d064e2f145cd82af244a) (q (ReplayFast.packedGroup 6 0xb461e78bf48597139417483c5272a437441f83cf27ee21bc57f940713260ef460742ab810a38a406084e504aa074c1be847508c64aa409c8aee84ab38a486e81b902722bf20dcc37d063a0cb423a8462810b03040dc808506e20abc1b2850903f605343bb87370be209a40d7830883f70dc40fc802e810b030471484e503720f140fd84ed2552094c04292b5029a2f9a129cc01029a2bf20fdce2909ca300c0a6846d126a2bfa0dcce29049611d423192a902722bc2060c3e50181055e1578371243247dc16883088183055ca288221018236bc0dc84b5271e369c9e68d7483730884a288daf09ca36b410b92b50d6e47dc6ba40c182ae062c0dc815704421394a2884ef2552143c10b92c3110a1adc05590e323ee0eb42448253118a03045b541b982ae0884272945109de4aa446880c116d9055e1f28156834f438c8738861129a07ec0d3809b240d055e155815703720954a2a8daa84ab13bc10f8255029a36bc1d1938f019235d49e68da70d460fe453a4255a8aa2d8a0dcc4e509de08dc954850f110a221c87387cd084a4fec04b81b9029a36bc52d867683732e0c0178b81256a3a5c5aa41578556055c1ad84e509de4aa428788870f9a10949fd809702124e3c277850f110a439c44382370372053412a8725291a06da12ac4ef0a1e221487382551afd06e6a2a8b6d121206da0abc2ab09de4aa40dc8157172605346df415789ca055c0a68dc1256a2654129415789de139428788870f9a221487190e725522e54494847702ad06e627284ef0a1e221c3e693fb0212109404b888521ce4aa4155823703720b2c0a68dc314f606da165cb97126206da0dcc4e509de143c44387cd084a0234445878f110a0aac1b28509037205343bb82cb066601cc15783712432492434a8db708f21cdc74b83a50bc2318c964916e866713bc272850f110a439c9548e9d06650b2e0a6823709120b2c129c4ef09ca143c44387cd06b64b0c10a805d03fa094c54142cb89ca13bc28788870f9a4fec0848425012e221487192a9118a4b0c10a8a830f0106e627784e50a1e221487192a9005e06e4007899f24523a5c5af41b989ca13bc28788870f9a109404b93fb110a439c954823705963a5c0dc42cb89ca13bc28788870f9a4fec0848425012e221487192a9118a4b0c10a89390f01092e3af824a85570f949f984ef05964aa4155814d1b5a11d40e98da700c235d2155cb63055600ba165c4ef255204e41654333910a439c277813b027a139444387cd27f604242128097046e298c3c042cba7e600bc1558b6b08ea074c007899f16a10aae3af80c484cb274c65a425789de143c4438885042a4b0ca46882b00ba1e0a12ace9d096a36da129c7252919092e0a680c5005d07e60d193b2837308dc5aa8903021211d45af81b79ed61e048c6418d89de4ab495387cb0872439c6fa8e9d1b3105c636781f080e735d46bf84e3075a265a030c11911ee133c10a405186d60abc9189219223601e48dd86a700a20e442bc847c80a33b8400f8570808f011c3c38f22808f011c9ef9024808f072448c9036805f07e40288e290a12054c1b5802f095a3f7c1528f510d6612fc72784a90dea501c8c080cf0bc20b8c90384870ba20d24159856d09b6010405583f900e6455c21384310a26221487390e300c23c24272804716a63a7457940478a26222c3c787b5066e193c07481cf008d01862e88f09139900be2848e2902a60144125802f0ba2510c1fe83fb20ee3fdc030839104ae472c206406186d60d94132834702e21032017c1f90a1238a40a9824b06d60d9403084cb005e0e440e182532276095494d402f8a120184265805103f238a40a9824b005e0dac1b283931dc2196c89d8e5f031a436c272850f110a06e43c58084831b01442848e2902a6092c03081f9005e063427282ab09de0f120c6c36b06ca0e4c32d8e5f03f23b8489d8e0d0a12132c21c8f090a26222c3da878f09fa397c89d83a3031a138400b804b093211ac20981b707f2178439584170c9e011c055898e8557139419b406180a207e42848e2902a6092c017836b06ca08dc1e684b30dea0aac1c885790386094c8af913b04aa10ac39a926708620b6c2f084070a26018444589190f1e432417b864f123d0aae37a850902a60e4c16580cf08620fc41558333091e3c5223bd22917290cde95483fe805f0dac1b289e90ebe00bca2281c2849707e4714824b025a12f44f88885110e438c3e6833708ee4aa461f88c518650cde23f8c3c80e70d94330942d23ea01ca125c5091c520efc0a9402f84aa092c19b802f22f907e60288e290a120abc1b2911b02e2397c0fc44bd96164aa461c41f9855e48c41b293350d4e46ec88d837102a647dc8d080790b36250c26e801f0cca1bcc1c8885527ba387c7518ec90af212cc7f6412b825607e2028ce290a1245744bd8051273912a624293a0892b035c2c1447fa55a2c4a23ed15f038511e62718e1108c2229223bcb15118a2c12163c669042e0b1c961446da6de2bfa231c4eb280e04e401444538866144221fc2e5194110861ad92e70849103e1bc83ef049e45f21ffcce119564ad466f43c598562fc495a8c28877b032418843a38a5e14c44fc433784aa2b72199d05b1e16073c83742ab9fa20aac77483fd039e3f4a195c6bf18b50ca62f5888680c33c8c7d2908f00c2) (ReplayFast.packedGroup 6 0xbc0098473006a13ac24492c30a1e085405b8885110e224408c90e70f9a21040309395087e109404b813a80c301440608a1300c1017e0a682bd00a20a942e78a13005e004c01a84e509d6122491582151f6204640e381570555014615e802f006a00dc0398e111122210444387ff0f9a221402884e500260d940b481e906b610949fd9395011a025c04880bf051a30045fc810900be2f9c99a911b0d2a059423c8199041d017e2308873100a13ac36184910772036c02f8503089a20920b4c2bd005e00d42758037029a4fdc5d940bf829a0142039c0bf057a00bc27280351c22221c3e68425011a0aa403940c38e4a085c362825680e70d9415e8073017e139401780351c22221c3e693350d4e1a5415791bb09120144009814d084a02344488841272a221487192c30156030c1ba9001061a057c281822713b2114445f842e8187030c0b483a508f105fe0e392291b7d01ce05f8365057a00bc02884e5006a12249618e11042a02ac448811910824e540a6854900e502fe15e8051005e00d42448061055e139496184eb029a02fc1ba830d0d6e13ac9fb8e11110a21cc05584eb1966118428184910772075a05fc4e527ee07ea030c2bd005e00d42758489029a4fdc030405189ca0af4017803509d600dc05f80510c56030470888870f9a11b44ca8bbf25522bf2060c0bf00a218ac27282bd005e00d400980c1120a28145b5899516d9014605f836509ca0af40178035006e01447088885110e438c3e6899b25d611b2028c4e5057a00bc01a84eb002601440608e11042a224408c8841272a3bc2060d2d7017f0af401780370a12054c05f82bd005e00d424494a3115203042cd8855266903064f48203053102fe27282bd005e00d42758037002602fc14b8e11110e1f3423680c1034e4aa44868af081830d9415e802f006a122401b8ae903a62ef45d9843906de1d7c980825b0c1238ec39940bf89ca13ac2448051017e03040e289951122055c4209395121a3bc2060c18d16b902fe2728ef480a348ac10a8119163500be02884c101820df40288509030a38a40288a1302fe00bc5f980c1095a074c7ef84e506fa142412a8776805f0f1c714817f018201445098fdf005e0df428480bf0eee2e7425f81b917d22fc4219819a83a72ee48d684eb0659069e27281a721ba2bf20d3c4eb09ca0714954889105122bba060c17f00a238a4017814d1766053427280db04a6142450984ad17ce2fec36181c50182222405f8bff097e1e345ce87e517ed06865098bbf17662ec415292b5178105fe02884c1140a014450984e50342053402881a700c213bc28788870f9a221487384ef08e60af41ad81330262025c048813b827a04ec02e80ff02221ee43bc8a350232298a030ccbb1942018465a40bf84f205343598fdf1ea2393c17382e3240e1ddc1a082b3056205fc1f78041017e23d20d3c4ad00a106860288e290a1200bc8868152805f0144359802f05ce393c171920706820acc158817f0109055e6cd821f16bd02161fc8163259d01460288e29010a055c5e084e527e62efc1258bb308ea2ee40e2889110822ae42918bb11d2e2e620abc157031602140288e2902ae13945df92b5132a2ec41048bb882af38a4042805109ca2ef40ab8e29271e2ec410b86cd02b312d45dc415789da38a40428051176e13941b28bbf13e24ad44448bb10f1a486434a837103f247dc0d08b9880a301440c58051010a514427784e50a1e2214873815711d618ac9fb826482af13bc272850f1122210444387cd110a439c15e945106ca074c0fd83552586145486b9309119e069c02e80ff007e020c0ac8157055732bc4ca8cac83f732ec65e89951969074e27784e50a1e224442088870f9a221487382bd28a2122410481d306aa4b0c28a90d72612233c0d3805d01fe00fc041815883a7508c65d405189de1394287889110821b2c028938f09de13942878885010a074c0fd9455194107ee8738e9d28aa32d20e9c4b500a313bc272937500a1056609187c30efe05644e786db1391069e1aa889110822ae43a68ce280a313bc272850f110a02140e98051034e0abc1b89249197a05340fd41a78596069c2cf8cbc834f05341b5802f018a09dc06781a700c232ba028c08503a613bc272850f110a0aac1b282af06e207e49248c3f00a232f2155c4ef09ca143c44282cb05560ffa165ccbb0596338a155c4ef09ca143c44282ab195e3284165c14d06d600bc13b81a6855713bc272850f11121e34445878f110a439c1b292b5027a085465e80ab029a2cac21c8311198e16a44bc8695274e1ce20e9c085049632cc65d8475196a267c0e98ca0810b0f1c042420986ca486435382af2376446c918837103f200bc26f8281003e250a060d451268e300c94a92a915e20a042fd845d018208245f392b5180103061b282af06e248c490c911b23761a9c00f8943029606bc185858d0cf1021604280c11c524fcc25a82428183021406084e5271e38a4155945517cd0aae9f98e29096a501c287888528aa438c6018e4717f50216042837d1c52030427283650a120aac3bb82cb05a248640958333066e06bc42a91f6866f0abc9188371061627d435b8fc1004a085c87781c317550cce1b292190d4e0abc8dd911b025648c41b88e29257a07e48fb916b204e137c35b84b31286127c10b8415181d))))) (q (q (q (ReplayFast.packedGroup 6 0x1f346008887096a38445fd407380e603bc05d84e500e601fc017850901f213bc28788870f9a04fc48d808d01fa045209fc4ef0a1e221c3e6802f0a123244212808d02720456281844d08520ea40d8930b081903f609c807281f32f645fc81850752300205dca0500e602ec077807f01f2384428980fd030a15340ac8bbe81fb305460884330966301207cc88711221f34420941d272a2eda05dca0500fe00bc5d780bb01de2f8205dc9551c22264c5ee84b317b501ce03f802f01f202ec27292950a1e221444387cd12b2069c87190e709ca036c0178bd91a8a32445069261231a3dac172842506b6182407f810d0f0229d40f48d4705f601ca05dc0f9017610c407e8a0500fe139408a8e25032e221c191831506421f34a0e8beb182e2e8c3b5867c822b3064a0e87cd107226e207cc0bb01b601fc01780f9022a139494a850f110a221c87387cd12b2066c3928359283a3e3c48d815b1b5600fc08381c7036d0456502807f079e30646158185086630b42648c0e81f300bc05d80fd09ca353c6a58669086618246a18a75099203e46a340fd80fe13941aa91ab033102ee017818d08ba144c44387cd022a04fc272941d1236023405d829301f902ee6598c5d02ce02ea08ac02f00fe063428988870f9a2214871845d022a2f642728d4f192249842128609011a03f4140829302de31349ad81be833300bc1e78be4831b036c03f802f0a26221444390e721c61f340c6819909ca2564392819b06b2507448d8f8f291a36ac6598097020e498c0db419ba83a2fe20ccc18d027f04fc289418d8a26221c3e6888521c6439c06d807f005e04545ec84e51a9e352c6488a0d1ed6498c9fd8425012e08aa08ac07f005e277c272898b17c902a638b87130bce02a439840c3968a4ab4649407f828e030c09391e9024e045428380c31da20ae437c8583097e0634069819b08623fac713807e831b04547148145018605a429b83a9024e0ae423485071da21be416e837b005e160c25f80ab03363fac35b818d254202341338a790e5a06620c6c03709d613942858887111222443e6878d1082063458e8b6916d62d8417281a18b521f941668704833710741138601081506662a08e5b25a505a62fd8250822b051c0618115028a04762568028822b05a406181150332047421a81a1028e511c25f8cb1198e505c662411d89ca13ac28888870f9a2214871819902d200bc08e819b034f136448d419b993e38bc64e41998736045608a8147028a2cac0178b1901862c74a0b84c1165104560b481450186051c0cc819b034204541b991bd0862030c13983b325010456260811516ba505c5a841a1a63e00da0cdc199028e0514272816901864f64a2381a68333051c0cd416989d600bc0a3811d034206e40b4821903320c1a0b4ce2902d106e62728e29006e06e46e090dd19c106e62728439043e144409f8cbc834313940a2819b034e06844ca8b92834f26545b541a189ca13ac1aa8527132a38a459e419b89d605149fb8b6c8333234ca0b8cde82d3139410f823f18fe055e21c864a822b139408a81c4823b13040614115910a224487188411c8e39d45b6410586321b0c3f240c3828a030c082811d02d204540a38977196602ac20f880d1b5504560a28105023a05a416e839b022904760618507024e0474714814505ba13ac01b813f116d04560a38cb2820b030c0a28105028e25dc055811502ae061425a880d08a90616a0e87cd110e06120c6d39508ca2ca20c2c97111fd04fe1a88f8682770c8c8884105828a04ec16e84eb1c22221c3e6941d020902fe34e80be827704ec27180c3028a00bc1be802909d6384444387cd283a0d5401b931b0a1a086209dc145005e003c70888870f9a04ec0a38892827705140078e111122210444387cd005e50749ca8b188187030c27281471c5200dc1ac8185027613b409f92a9196504ee09d8dae830b051c061814517060f3c5b14169828e2d8a09dd0dd199d030e0a28115018613b4249813b0185055e7148036827713b4082c147005e04145a140c3805e04243e887cd0f6a221c7088e2901860b740a38fdb16da32f4055809507d6039a061c02f02121f344438e1102760d643e582dd0a02051c6878b6d197a35fc0f486e90546370c41584d5043e030c6e0413b828e353a08ace290bda00da084d41d169e38b464f40c38ed621a2060ce4721be39d205fc31905f1018610f8afe80bf0274028c12908d20ae2017c4e5005e4fcc028402f857a02fc02f806100a200bc01a84eb006e004c287889110824e5460181c703162ffa05fc14d00a24fcc03082bd00a200bc01a84eb006e004c28788870f9a11b40c5828480bf0af40178061006e017c0a68bb3083600d202fc2bd005e00dc284805f02a501ce10a8115258602dc061406189ca01440c582bd005e00d4009805100be018427582150a1e0464442889121c621049ca938f04360ea46bf406180a2062c15e802f006a004c10a811900a24fcc9c78cab038e32ba02fd45500a3139403980511ea2178415e8a1300be00bc01a84eb006e143c442888b1122438c3c78841133601849ca8c011806108c25f8bff02422fda039c2bd00a2284c02f802f006a122401b81d30341018615e802f006e017c0288a13006a13ac287888521c6266c44387cd054a0534236405f89ca0af4028805f1426) (q (ReplayFast.packedGroup 6 0x178432785ad0992324a052c06500fe00245de807f001200bc5d784e3004e02745748439283a06143e68bbf110e38442888bb909da288c5e0400980fe009c04e800901de199c03f8027013a002407780a525ae2dfa077caf5255a1f34443816b25ae3052052c13f121a2e0a004c06501de002403f802f01fa03d40528185185103d607a80ee81fb03d43338be081eb10e4271891281df027407780a5004e00bc078c90d01e103be004809d00fe00bc07740d5877e009a004c4c9001102961ab80f88013002404e802701aa4b5c017807f01ea138c05283571226061407c8439185103d62718af3168a0d6c07a40d580ca035207cc4e301eb043c03940d589c6035421a891281ab009c004809d00fe00bc06a86ab09c6436c077850f110e1f34a0e80f1969e04fc5a540ef95da061457e40d58a12132a064cc0f0236302a05dcbc9181e08fc60540a59aaa2d145ed84ef043d0026032800881472bb42d98be480cb4b5c013401d80ca384200cc0750b5a0f9a004c0270032138c03f84b5001227a40514009896a009c3b78361003201fc05d801d0012078439a86a10e261cdc27185510e5e028a004c5b900110076013876f06c201fc1c487370ada007405240bb813a0a6425a8027003201fca3480a589c6028ea03807b8a1e019616b88868033009c3b7836109c6027403f802f096a00644f48393280e0dac2878057110e02943e6922b00ca042200cc09d0146009c3b7836100121cd4389869b004e1dbc1b087350e26027405180090b7214e429d8737071202f425a86fb00fe00bc00c81e11052165c3979407014a01ec2a7401998aa07549468019003607fc15d834d1d92387c75180d51ccd0296a0392a915d901ee01784310806142c03d88870f9a030a051c4b5004e1dbc1b0807f005e462c14c93910e6a501c38f80471606087c628409d829a009a039c4ef0652143a033c8612281018e2758e8880bb06bc16340518bae186440788ae808700bc4f88c94804f01fc8b8804300e6010c02e802700fe02ec033805100c501ce05587a680bb1394013804300fe01744688bfe80bb1394013804300fe01744688bb280bb139402180ab25860172033c44d0139017603983a90a06010c055841f00ce12b4013807f15e22fec60084bf1c222fdc445843300b901ce02180ab083e1394013807f252a23440558af1019201ca033c027008602ac03f802f00ce2ecc6488cb3283a06143e58cbb21ce0ea48c68cbc80cf13940138043015601fc017841f00ce028c5788b63112606143e58b6b21ce0ea438840a3805e01fc02180270156032405187a701f1028e017929500e604f43ec87dd0f9a20244ac803b00bd01ce5e381171805019e05592c317b1017e02b941d1a0901762d4844d10ba1e3c326864f0c12178421380f107720e941f1402780fe14240a98355008602ac917802709ca01fc017805d175e028c1548397177d017601384e5054d009e1aa804300fe00bc064805d177a2ebc5d6838527de20dc087844d21c62edc013809d00a22f0202ec0c906aa1394055807f00ba01cc1d48385106e20e441e883f100a1f3442e886f26125074046805f182a07140338c1c80bf113427280ab081a0e9402f8c17179607140f48247182218244e58ee5180a0ee4219892e80e7139403f802f17c2015c0f49395106e20fc402886f038a091c5ee86091396264c5ed405d89ca01fc0179395106e20fc871886f00ba03bc25694070a1d01765f08be5004e015a021c07f0a12054c02e80f50085017603f805d252a010c03984e5014a12b40fd84e50a1e221c3e6825c814b1304039406398061394a238c01132a12b45fd405d808603d403f8073095a090a021c073022a03f4277805d01b613942878885110e439c3e680a5084a010c04684ad089a2a5c70d8db31d3a35ec2f8806309de143c4428d0b21c63704260817e814b13bc272850f110e1f3401789ab192231fc48d8f8f007e4b0c10a80b70149010e07e84ef09ca143c44387cd00e610940468121089a2a5c70d8503008610b2090c0db01fa04fc03984ef09ca143c44387cd084a023425f888b0f1e017454b85e10982048209fc4ef09ca143c0e380968273025c2294115827204fa04bc88521ce3dac44387cd09ca0d6c1728425012e045209fc0db00e6017407e8237027e1394277850f110e1f3444290e7005e352c5398dc112363e3c0858107036d04fe27284ef0a1e221c3e68885046e036c0178159027e32420acc88b0f1e221c3e6888521ce139411b80db06b60b94212803f011a3b2c54b85e1098204847b5811581fe0452090cdc30242369209fc35912363e3c0858107197a0456873872502b606da07ec07f00ba13945ff8bb300e603f45e381c71806140c2268067085a2fec3048e11110e222c3e6878f084a02347658a9709822fdc2f08c010866191a07ec13900fe2ecc0178bd917fe139494a850f110e1f34212808d089a3b2c2068bf718aa10cc0028167091a2e7a021c22700863b4202ec07300ba01cc03f80fd27ee13ac2568c1c81fb01cc03f80fd06a23e1c03f8e110a2610cc2e0891081fb00bc0cc93f709d607645ee405d89ca11cc277850f1122210444387cd042a4b0c9ca877100ba00bc4d190d7261200fc07f81110106087205dc07f005e02ea077d3ef021e30540be8bca81772f645fc819b030a) (ReplayFast.packedGroup 6 0x144047c933005d014601a801309de0144039ca53243d014615e808f006a046c5c184e3042a04645af802f023614249c19115026a1a9ca518a451151006600c807301f602c409080511a3e13944ca8d330d020022028c72509de138c2308217258619a43de86c9015a0142058c121003203ec03984e508721c9402b84ef0a22236438c8555110a221c05880ad0c16439c7b5848b105e10043e683591f1e523442d40fb80e60064277811b1a6a03ec1d5821f191903ee27280730236006469a810b1a46046c21c84ef0a2222148738e9d1a0204b4444878d110e1f3408d910d1a6e0d8402b80090c0e44544dd869512363464463808d0b52312c38282830d6e08c40fb80fb0065042e02b843909de261a039c9050033006409084e502362cfc4ca8b3d0012015c34080f516690066277801900e62d2c90f8a53024101ce0908019130a13944ca8b93001214843408b690bda2dfa00cc11b169e04842728019023624e41ac81c5258608540398887016e042c00087cd0f460264099412d80ae13bc08d84ab1a1d046e08d8e29027104ae1b1812b055e446c9188182825302344b2411b80a6046c01b812c823700247328053001204b409d8129023604f4004812907564454003869502aa26fc6f4415582520eac09f84eb06a21394286413f873e233209ecdad001250741cf83aa8253014c0948139001204ee03486888253014c0908e11027604e409e81210236139415e81c5110e1f340948439101a06146d5413d8242046c15e8513110e1f34094800911161ed409c848905a904e6029812d823645c2094c89316c5048e1a8820c82430eac004411b8ebe4d9c004411789d60e5208ac591061d041e4df8dae820714149cb834e808721dc35090430bfa0a2c081834300860b7c148932682070d7c145839281fb30544df8be081f30cec0c340f1855e0d940f586b127e9014e029800881df439c8718207231a282493040d59ade03266a5892d1a7d018e1ac84e500c5030e244812280cf13b42728066817b4fdc60040b386ce271421e836714bd02961ac81ee80f30d7403c409d868e27da013c505004d025e1b987a4811f1224059408b89de17a2043c129094101ee02b8cec8033080400c4035857a00d2032c10302a9017604f808a80270af4009404786aa021a021c3671d01009e093894a8013010c0048019095a009c25f8cbe804f009c004890d0086139400c802f038a221444390e30f9a011c9148c9f00ba331a023c0190012009c486910d09ca01fc0e2888521c6221c01780430f9a019403d804680cb2ebc5da805d84be246a021c06500860274272800900fe009c00c92d706c24ddc256890d019e2ee40078cd319ae1cd439b8435039a516435285f1190a243c02e802a80cb384444290e30086009c00c890d008e00240138361121a3844444878d11161e3c44387cd110a438c02184e500fe0064017843300ca01ec91485a9193e246c046864f0bc2104c242873880f7439c74e809d09ca009c00c802f165232744e48ce3195a4ba41ac8f8f1236041c3928669231a0da4085808f076e182c0b84065975e2f045df8f8f00c31afc0d04047a5ae337c9148ce08033002425f801909de0024013809d008e010c9548b7709ca01844868b7880c3265404b404780ca010c013890d005e009c00c809d008e018427788ed06b6139403d80730a1e042c442888721ce438c3e68425012202944948b95118a27fc5ad92751675029600c84e509de027403d850f110e1f342128091011a222c3c7885d005e009c023806106b601cc083810b037623b421985a9027e24e405283a5128d029652783e8812f12b4007407b89de23b42728b93172e05cc03d406189de23b40784047804e0d8400c84ef11da027401785d1247e03c4023890d0ba2006427788ed013a009c0308237053221943078b051622201c58a406189de23b4272807b00c2143c04b8b1480f713bc47684e5172604e45cb404789de23b43af8391008e0184588813f1629011e5c98047162501860b385af1e99011e2d691248033019400c40438982002200cc009097e00644868026803301fc0138009013a01ec0518433221a010c28988870f9a02f444290e300c2231400c80470eca029205ec4cd09da11b2052c07f013a01ec051806109ca0a1410f8aea81472bec615843513a901ee0648af2808f0274013800900fe00bc88683610ba248fc051804324d22b9c09692a8808730b4276821f15f9006610f8aee8013019400480191996009c1b0801900120274590843900fe2edc277802f192a13941ac81cd0a22320c4428887111622243e6878f0f1a04c409981070216023c0218ccd008e333c3af87d5017a1a544638c38808f438c873802700320024641836b00fe2edc04e8b21136e1c948c69261118a1b3c3058ca503e20eda021c3610ede513405e85e1249630e432785a1008d006600c809d014a138c00480f5004e00bc58c839d2456015a00cc0a509de138c03d8009014a027407784ef09c6009c0178c9d19362c640218439039a2214443888b00ae1f3442e80d5193e4ad4a2c88a1191e03e464b9275078230c400c80c281f3439c7b583b9091e1e2c64b40ef8012138c05280f501dd006621c801881eb0d6407c40ef804e1dbc1b084ef005e326c0a68b19087207342888057111602f43c78c310e6e))) (q (ReplayFast.packedGroup 6 0x3260048d6701921d746b740c99a962d2c27a80c901fa0c9c6288355156233bc453829f193503f600486fb0e76352c6b38387106e438c9148d63094e00246ae8d67029e03560048d4b1ade13d46b68d6716960d5406a84e7156243746778c9b114e314407dc9490a4503d636985d0819b3f6c06680d306e6049c9b28025056a3d8445180f5044a079207acfdb01a603349b28025056a0dcc0a281270c2205740d583471d760dcc18681f701ea17f4117817902f623bc237802a81eb0d1c1b9830d03ee524c0a380f502f60d2c0f240f58012057c0a08e3500d102fe0048b6716b20c545a440bd8012306c61393a5179d02ee0048d6117be4f3469e404f8012013a058ca1b180902b6004814f009d028e3c687e4812700246dd8d490d3a36a2047c009196e395c6a4407f801229aa039c0090ab236ec6a4832518bd01a60048b4916ce0c8c5c74067801236846a983231ba9018e27b84e0801b0024006405f80122132029c009001a2be45c7899f16b100de004803680a3002498740439c464ba201bca03195100be3ff89b0803b00243b592291b75004e004800b16cd00260098e290012014c017801304d645c200cc087025500260298019002600241cc801900260024284836c803300dc021801d0026002413881f301260dac886814709ca00640098067132a2f8a00ec09309d6010c009800904e207cc03484e5006e006408d8b4f1ade10e48868511110a439c0a38be51d3a350488a8ecf0d4a0072021c00900e600de272803709da143c009800903e6010c1b5827100ce00240098271012600640a3888521c6391c5eb915324522f8a021c019006e1394276850f110a438c0498e470086002403488870f9a004c714805115da2f840ab896280a3004c1b881f309ca13b4287888521c600649309229058e218430481af156a17d49fb84db1a9a1b5c354802a808734e45a081571a7d00de00c811b1ade357c5a780130012024c03484eb08c20ab46a7852100c635c46a088f7028e2f9200cc0530032139400980090126384444387cd1236023430e801309ca246c046852500e5007693f8ffd0fd5006600c8037012613b49fb801309ca00747088885110e438c3e68e47123635d4046861d001100de04980130912018c02f401982421394275850f110e1f3402180510026046c004836703e6181c339801d1236306404681db046200641378321006d014603f809309ca046c27580510a1e2214443888921ce1f343c68e9d12b2046c004852112ae02fc0a38c1880ff024c272801302361224275850f110e1f344ac806386c2046c00481f30a424454303827125624d047a5885507861ad202fc97b0025014608d801d1b1900de08d801d18dd006608d8deb0e8e2e0a009c0090032128c00940198032018c0478037002601cc03f403781b600dc0518120806f014427284ed002600dc21c8511110e1f3402f84ed0955028e0288013006e007468f408f8126023c03980088127014c090408f80a2004c01b8053003a2cd2031c051023634d408d8051002613942828037024e002402983ab00d22cfc27584390a22221c3e6860d1235015e20583b3004d014600c805701b600241d58013006e048c004801300a200dc25180db00120eac031807382361424241406389ca08fc00e8daa80af01440298009075613944ca801309da00dc02b83510a4e128c1d58b93003a1a045bf405780a600245b5868100a600241d5801d16c5014600980370012014c0288351041a0eaa028c01300a2051c0048013023614249b39115094608d2028c013006e006402980090756046c4a881068087046c00e8b828033051c009c05300120eac0098019008613944ca891d09d64b5c05e4043875613ac00980190236139496b93751805004e009801900a2048402b80430126002202bc8c30011010e08d80570086018c2728673132a3432031c11b0ce6343a028c009002600641d585fd0126230c9e7805100c629a405a90e70f42221435f8a8f0ce626ec6d140638756024c46193cf00a213944ca8b4d0ee22daa028c11702362db45a78063172d010e59f8b3d282e2cc201ad2d702a5004e27280190a1200241d58035120a004c02889950086015c07a8d2080a3015c08d80f51a4500d600c800907561394284803500a21fa4021c76b0086054a028c995279a13bc5ae813f042e2d3435b88a927ee2daa01ac0090bfa0d9c1d5811b1706384407a8891042a2d3c42081190fd22d7c5cb8973162a148c5b6828b0ee6219200cc07300a2006408d8c2b006a2f4427684e5011e2ef40f492a701460254210843111fa302a047c11b18560eac3408995185101ce00c805100123054271811b18560eac88a89950d2a30a49c180fc80a304840398051006a0064004811b0c0e4454340869504762f4c27281c50d7e22243c689bb127e02ea039c0510032046c039808f17c901ce02884e5006a10e42758511110e1f3448d808d0012181c4b2911480a3048401a801900a200bc039811b183200bc24485092706181c88a869508f20e9420584470995014600c803500a20024039d1150d2a08ec02b89bf179501462758439023630644c38be4806b048400c811b21b62bec575807315fd006600c8013006a045c0288019006a00bc056893316fd02b608d8b95005e138c4ca93831725014600c80131276) (q (ReplayFast.packedGroup 6 0xd7488d82e30d5a1ac4359824307220d7413e827f04e6051c085813b00a6103c801800e82171cec0b882290b5642842ba909881c717841b080e2819b09c406687f5249604061b08738819b0d7406680e387221cda066c27d0bc20ac4079827f07220d741b594550be21cd413482db22be0d340e1824d049e174422386d4817b13040ae409f813e4b5c0b7409f872218fc005814d0509027613b8291051e054402f8284812738b4688408788921dec3f34069816a119c974405f8722002a02ec13d02ae4ec49d6815c809713c4879402f829a09c40ff800d00bd0096290828306be083410392d7222a420c303820325ee012c8ef919f0d6a12b405e802503ea00ba025c28325ae420c101860725ee17d400e805d004a13f444740258506087405e8a1b004a08fa00ec60706d20a0c1af93e903524a2c4e3801d061205ec2be402f845a08c4025808d11ce210446f87cd013e0d6443f823f004a0e14104402591c21e348de8025005e06a4982405f841a0d642908207222a1a54303835f03e64d04116816500be237c47088130f1a4904017820f0b424b0202fc35f0ba6181c89680a721060504290820726ce017c0678069041e021637484ad047d01a60f9836b0346021c446808480bf391c43e8683041d00be8418141222a1a542908207005e083c18c9414805f420c0a091150d2a1484103802f043a1afc382402fa6ce0e2c8c09083222a1a5496b82030a42081c303835f003a1adc383832503364bdc01782790caa1b82017c1410c261cfc46f84ad0f9a507411f401d8c0e44547b0830d061e0d1c04e81a3035205d49f486928013002400e875b003a00bc9b5800982a6017c1aa802f003a160c05580091ce63fac18786090326098473c80cc8013017c1aa801d0b0602ac004808106460c9c03482b1036102061aa8171045600349de81d480d30074017805f0b0602ac1aa800914f21bb428381270646020403481db09ce0e1486e88390c9207ba040c2af13ce0d9489991a32642446a004c02f003a1bac02f8375142601a4004800b0e8a04040af803326ee445419d8e4d061203340c98385106e201412081e9036e0c8c0f7405f82a638a404980e3005e007404986eb02d607dc02f81d902a6160c040821b143608dc055835904ce29e40808033222a071404a81e90f62041e21880568203141c53c938121aa0cf4240873881c700743a286290025024e017801d00be054c0398375061a0adc19d8feb03ee017c0ec85830102086c50d8237237a0584314862f044e02cc50f8181053615840f2408190ea0914376809308be0204071409383b212b4049847b046d00be14c805f053204040838298803b00bc14c801d020f00340b8401d803a00bc14c8101863a0034144402f803a04040838069055a00240a9827b019a00bc03484a30559041e09e832303a503360ae832300f500be00e810100d2054c392807f070a20dc41c8805019a0c8c0db8095005d033606681ee8203003400e8171064e060c09d815326a20a1407e9493039903f63929395106e20e440280cda7b61b1a00ec267003a0034039401d84ce00740068298803b099c156801d04f6054a00ec26702aa00340ec82ad01fa00741b981d9055a040414380cd0b6e16f425b410183ee0adc18686e70436286c0808236803b05ac0aa826704124c343ec87df0f9a2394a0e823726ce4454080801d0d5e209c01440fd82d61c9413381c5012a00bc3ec93971fb64c3410440d587ba0a9a064c0c9020e2f82064c10b0192075c06a84b11ac5035608582bb01fa075c25d84c701aa357215dc4f301fa2d2c0eb82bb0fb21f3425d8d5d1c5a4d9c64d42bb81fa2d2c8bd85ee801300242ac42b5801229b2159c0090e950ac600491ce8453002411442ad801238d2155c0091ba50a9e0048444824b0024092400b8012002a14fc009232d0a660048e48852f002440c42938012363a146c00912410a260048b58850b002459c42818012321a13cc009179d09ce0048b8c84cf00245b342658012110a12fc00919f509760048d3c84b700246c24257801235e212ac0091b29094e0048d96849700246e2424380122df211fc009182508ee0048d8a846f00246d4423580123472115c0091bc908960048de6843f00246e6421d8012306a10dc0091b6108660048dee842f00246f9421580123022107c00917dd08360048bde841300245fe420780123092101c009184507fe0048af883f700246d041f9801236e20fbc0091b7507c60048a2083df002464c41eb80122d220edc0091ab507660048d4883af00246b341d5801235a20e9c0091ad507360048b24838f002465441c5801232da0dfc00919b106e60048cc8836f002466d41b18012313a0d3c009188d06860048c3a833700245d241998012315a0cbc00918bd06360048c76830f00246364185801231ca0c1c009161d05fe0048c6482fb002463a4179801211020b9c009087505c60048b8e82df0024696416b801234220aec0091a5d056e0048de282b300246c94157801237e20aac0091b7905060048c26827f00246fd413d801237f209dc009172104e60048d30826b002466e412d8012375a091c0091ba904860048b72823700246a941198012344a08bc0091981042e00481511acd03260048d6701921db46b64107801205246b340c9819203f6004814f1acd) (ReplayFast.packedGroup 6 0x55436080970dea128c072408fa5ae076412b82a3053e08dc12380a5123a023a072c08f0426408a01ac15f004e00d498f80e480ff01fc1ac81d881cb049c2fd80db0946141404b844b055203940819397249e4a64010804d257e4f9446488290cba4784963416984be01ec14081c3046900d60af80db006a009a0afc02725ae013c144802704ce057c004817102d21d6c09d8355030905a6027826706aa05c40048289004e067c1218fdf03d60a8c0c5804f095a00a4361830102d207fa0cfc027257e1a54027828904ce067c425822103d5067e133835502e20024144818b82760616496815903fd057e02782890ed6057c91b80be82bf013c0c581eb05461dac0279447257e067c121415b8982090a0acc267027608a4937815789e204fe04b800e821304241124139827602d409c409181221de2013c273001604fc0c281590eb200340ab80c90dd2056c101815f037e4454094800b027e1d7c0fc818502b2003406480db0eb2057c0df91150d2a15740b2835106ce080c0ab86e902b606740f38233014e054c013858282bf002c09f80db0ebe057c100920b0535080e0c28159001604fc3ac815701b61d7c00680c90dd2056c0fc800902be0e1c41c87ff0f9a0d442f0872b0e5a181c14b829b012a0de40ce812f0422079c1678f651d1a10241a68065090d057e09f818502b2057c0fc827301b6002c0b78009001a03241a88e7510721f343ff82030bc20a5c04a925d025e0b3c108420382be09cc06d813f02de00340fc8009019206140ac81531cea20e441b8351054639ac830882b13ca06fc04a82051ea640248e3858282df1d64005415f93d204fe0c28159027e057c10c80ad02ea391c473884102de06140ac81f9001a39d4064416f827e057c10c8147030a05649e6820282bf013c10e813f012e080c0ba818502b209ec198815f03f20e140068837019212b47158a3302b5057e1988097040605d4005816f030a05641be809d06d6003406485a502bd09ee10184f502ea002c0c2815904f600340648a0102bd09ee0c281590e4a003406482a306a23fd473a421d843a013c0ba80b5012e080a10ec13f012e080c27a827b03f2013c0ba8ab1001a087213dc13f012e0df4101818502b2013c0ba800b27c6057a0c2c18504f609de0278152830b05340ba800b04f6080c13b80c904fe055c0c280b5050e04fc98687a10fb21afc3e680cf283a12b40ad428782ea1d7c0054185801606143af813e830b02740b7827f02ae09ec1018277019249d40c28361064a0a1c0df828f83e63b3a143c20102ce48fc804427f80160df437d815e84f709dc0648e2902de09ec0a28175028e07e41a88385107209c40df87cd283a056c13ec4ad0d1109c61a8827084f709dc0648359028a05d40a381f9055a0e1441c87cd283a13040ad4277801a09ce027817484e30254318424fa3a2104a113c19b064a081a076c16701d9067673a83150546470441b84d11055058604b802881a70a0c0c1828b079205d204bc1471c52051425a84b10012089c0068267050a05c41aa8365049e20dc41d878d02c204ec04b8289033a1df496e4097844e38a41b283731fb639cc15793b3012e034c8999102849f099c0048382844f093c0b0c5830a02049c3e3921102c211ac24c8feb0c6a10741138231076a102a134c07b283a08d2127c147096a051425884ad049a093c156424d84ce090c126810f03d5093e0a28501024e112c251849b272e10a2126c00913ba090a124c07b046a1ba40ae424783b2091612b82370dd207da081c4a3020508c630087a8845b1f34a0e824a832f0d549c44107832e06c4519818681470acc3e9824a809709743e9823a80270514714816b0096004c12b858304ce00340ec82a303d202541ab80ab045a134445d92590e1e1ebc9b940138096049c0a28e2902d614140f48583045a139c11b8ed1002629e430082488027051431f801304ce012c2c18e2902d607a411684e7046e02ac3ac800903ee02544dd8057020e07ec20e80e71fd61ecc35b80a2845b02ac13380950402108444c85e1086210dc205841103f60ebc8d1404b9c5205ac0f4814504ce00340ec83570c7e0ab40aa822d05420a8c12b83731fb62624055804b005108b639281e920da1334368421d86a20322104c49f07da38da0fac6c30655060624d92d082f715ac87e873882eb05d457d814904e505d6139815102ea09cc5b4817b172a06045c98323282e28cc00784a716fd070e18a82a3014a139c3458e748303131c139417b84e6070c1398b6902ea05ec5c98a1b09762dfa0bdc27302ea1d8c5158b5a82eb05d40c08b9502f62e4c0648273125224b45ad81f516220c9c46782f3106e1adc35f90e721c6003c8c684a716fe139c8e08a5923ee00fc04189ff167507d60fa8b27019206045ca817b172624b4a498b5a83eb06045ca827303af25249ca418184e603240c0817b17260d9435988f116fe2d6c4cf81c38962003a0c0c273149603220bdc0c9247209ca0bacb6902a209ca0afc15f03f21dbc0ab415f8eea1db46df410b866a0cbc335824681c7019427040cd836e059c0ea409f84aa0c5c0ea409d813e09fc02f809d013e038c13e827f019a060c0858289062e0c7c0f58fb502e1042e1b0911b03d60c940b880f38ede0492071c39101c609fc09240e384fa060c07180f3019a)))) (q (q (ReplayFast.packedGroup 6 0x122403084bf0569003e007800127c600340e993e30dd2089476f84ad042d003e37d8001001a02d4001863f0016003c03d804b1dbe12b4067400f800202d437d80030c7e0ab404e800d001e074c27a86c101761d0446f88e30f9a1e3c00a81ef1c5a12b40ed401581563e0c30484b327a60aca007c0010df618fc156836b1dbe1ba43c88217095a0892000c02b002a003c036801f00ee01043558fdf0486000c0ff828902e204ec11484f50e821e8446f88e111ca1f343c687df1ed600041ad936703990006273828d026604c401f8083018e00040c187a3018a12cc14281210b521c2c04c82ed20d900ae020800f002a05c414481eb0dd2030200ac06d003e005496b8124802b007c0078875027601b4174848900ee07fc14683d1005a02743e684ad01e222a412186b70dce1bbc2738e390f4200ac47280b90fbe3dac0fe81cd0be6499a007c06d003e01dc0ff804102e2003c029801506c21cd434a81ff027601e44328125126e0a2c03e81cc802b05c409d807905d21afc279828d07a2027491487a1005a238405c80b70f9a3f7c89a8243220e0054198835b294607340c9828b00a201fa03cd3cd0511014e007807903d601b400f80770082014a03cc06d003e0af43b4812480a70a94121805301e2096200fc01f00db01dc0a9401f80ee0104036828901120a1400f81eb0146003c572804100ee01b41448089050a027400f81eb0146003c0ff81eb027614a43e5941d0181007e044809d050a01b41448041011e0abc918835d24320da431f911b003e47d474b809b030601e40d78ee0814707fc0b88773004e1d7c09d927524521afc0c188e1064a16ac4de40898ebe01040b8807703fe02240f58773004e04ec27a921f11be23843e6878d283a090c05180c300c20292061c6bf09ea487c46f87cd283a090c470878d06b204bc0468ecb0242283c3f286950586445483681cc8147507406540898112023e3b9817481131d7c03b81ff00da0a240448041051a04ec309802d21ca46dc3e680b9016e00545098242802b0da41578309061a166c2738131021a03fc22c801510aa46e40614089855e0da4198875f027613d43098309061a064c35b807e80db01dc0ff804102e20ba4044808f06c21d7c09d822909ea4f341e4921f0c261e84007818311c246dc40f806d03d612b412180a306b6073406989d68147139c90f88e10f1a237c3e683c9030604cc04684b3014604840e685a920da0bb4385406d86b20a8c18c823900d9032e00780c1895a090a051c28326a9023e1748002811301dc0ff8041050a0dac04e82e902e20a343af813b04524f343c88e390f42003c0f588df11ca12b413587cd0fbe090c0e68f6b09ce0d6c08981310dba04ca03bc14704ce023c0e680a306aa0104004837f106e20e487187cd00ee022405982428113507404481ea80ef05c403b813a811f023c051814704ce0d540208009018204ec12681571ce61adc93740c1811e090c0518041028e002413385830156125414281e91c6620dc41c88050f9a0904a0e8193200207aa047c2010146051c13380410012032c0608387011e20dc41c8583100a02ac06b8285053639ac36340cb814603040d9808e8183284c051c0a3017f18fc00140a3828e099c020817105122ae441d878d004e028c0f586e9048612fc090810502c1028e0208171004e051c1338289157220ec3c680a30a0e00241b28097001e1b0c3f28121097e0be434a8ad905c1029625f81208147051c1338355008200240ac408f827607ac0a38267008205c41269417023901f610081eb03060c940f6841880ef48a409f404180fa051c047828900ee01f41338e650276028c02081eb012e0304007404184ce0d5409d80a5050a049c1bb836303e645f4356830325e6050c065800f00820e840c1404183e60d8c0bb826f0e4601042ea40a584ce009c09d81570949028e03b808f04ce0a2405180bf0636060c2e18e6e814701dc0478e6502760a241338355070620dc87180a2811f023c133807d06aa03447148027275204ec0ab80a481a3247403b40a58a4e0a12047c14700f901de03b80a5050901de03e808f275204ec0ab8077004e07341ad81470a4e099a052ce2900f9023e03e81470512073403e83a90276099c9ca8837012e438c723800e80ef18fc03e80770ec2057a03bc07d011e051c1338077136a4e3c0c181eb0fa6056a03bc13b00fa051c1338289039a12d403b800e811f07341ad807d028e04ec14281cd03d2055c3928267011e0a2405188df11c2238c47387fb103e2024420838105de0bb4175807f035a0342051ce470581023e07e813a80ff0b1439e407d82a651540a992d701e5014630980268097092412f403786b20d540ec4035806e0972001c02702be00d400192d722c1000e2fd92d701b6003414f808f014a01443b5891d036a179c03e92bf00fe0ce419e86950d420dfc41c87cd02121c94072814b153e00ac2da86750862115c00181b1030e212c0cc400381b601fc1bf883d0ff21ed441b881b0096028c03a80e901d602ac455826d0052064c2cd86cd03a2000c17f820b054607ba072c29f020e05a414a804b032a21e481d4051901a003404b92d7053e036c02840a5a5ae003414f80db0bf6511c128809700a3014437a84a320ce4c7c14a408fa5ae003414f85fb04ae023ca23825103ee) (q (ReplayFast.packedGroup 6 0x1c1be863f007606ec01f812709f60d541c288371072438c3e684491c52019c14e91150c0e0d9c584840b014e45cc0bd403f80760074003804715e600fc58f884f01f60142023c00706aa0e1441b89ed06aa0e1441c87cd000e011c98484e709763012023c08d012a1f9c3038bb4807701840238ba11c523114309806d186e0d4c9ca81e9106e2b84402802527b600ea036c061008e2e847148c4506fa007431f829d06aa0e142938839099a1f34984808d1611018600e8007008e1b2c41b883921c61f343ff806109ee11240338af3176a38b494b8095180a13343a18609085a1c6c04385e10422059425388bf0f2e0782033c01d06fa38a40b0801d000e4e949148b331902014471684b91a210186365883721c60074003837d109e181c02892290052018405387e680c3001c9b3851d0c0e0d9c02ec40b095a05ea023c3550cb2001a01fc1d7000d00ce0a48006803b053c003c04f056604840038033003a18fc017800300a206cc023824a803b013c090800705660d441be8385106e20e486e90e704e2139c08c824b007e009471484ad003a00a201fc04f0242001c159835104020e1441c800b21ba139c125827102321334006837d00661d6403382230b9a18ec7148a790d5e0ec410a8413090e127401080ab0db100ce0278121000e0df401982ad21ba139c02e4033809e048400382b3025a00bc0289417008e087c256824a800f013c159811706ce001c0968033005e0144a0b8465043e20e43e693f1283a092c9bb86a5104d00ce02782b306a204841be82ad070a20e4340822c800f045c02782b306a2001c10a838510721f34a0e827d0495001e08b80070232013c09082b306a2003455884cd09e6065c10f84ad007d001e02782b306a20484006837d0a8a0144033800706fe20e441d87cd0f1a181c88a941d1d861a5412580331cb20aac386405d8982092a028c05d00a22dda02ec0611bb601b46d1812306aa01746ec8385106e20e44f687cd181a38a468b8527099a4a5c9848cc5011a2b4a02ec12300ba303403780a1198901be0368da300c2376c0eb812280db0544091406182460544091814f16ee368c09186cb10721f343ae9367097633147168dc880bb052409140538ece25ba028c14f0245012e2588028808b04b40a4804b1b4a37440968c0f09e6053c1aa8b79156243b43658d19015620e43e684f7089210a444f86330c72232400b80511b9601143e24051806644540108e1b1c0a125a025c1510259011627393c8807f046c087824a805f18fc26380030ed64d0c05480f8804b00940178d7302a2096a017c25b005e131c6c3402f84b61bec0178ca3007e1d746c48045070e20dc87192291b06096c3ae8d8906ce1474303911513da1f9c2058be9014e15bc093817b14763f32022c25b005e328c37d8d57064e314c06c83551b020e1427388390c0e1f349e487e6807f00bc9b38ca2805f2d4c12d802f007e34ec02384bb1b0100fe7ef934d1b0100be28d825a804b053c12d401f8cf2009a00ece9d0429003e00f814d028e460400781bb007e0a3c007814d0002007c01f8147003a012c00a876f0376027c103825502ba02d40ca92ec803b007c3af801f007e00740a6800f028e46040f981bb1d9d007600f8147029a4604007803f003a08343b9876f04f2050401386130376089c10390630b56467482f401d803e1dcc00f8147029a460400781bb007e0004013801d275a009408c80750b5a10dc0178269095a033c02287af116603ac327808d0bc2093a022d0e3245202f2017c1bb0f96037c7674025829a00049d6803f001e06ec22380ef0f9612fc134401d801e0534000801f028e46040dd803f027200747cb901f004a418c30d919f031e40b2012c025004d007601f801d03a500967838075025a111c13186430c0e418200ec00f003e0c94029400f828e012c007818d007e0534000801f0336017404e828f034d003e00f876f004a00bc00f8147029a011401f807b0ee6009c1c582830c0e057497b800f222a1a5400e80cf1436283c11a89bb0231007688a814709fa12b43e387bb003a0142012c01f0ede01140178147007e0534000801f004a01769d68054804b0094007820680ab1dcc0134045828e053400f8045001e014e3b7813c80a301443494045808a007c0a38141005e053409c80010ee6445430384ad004e26ec045812d086e04a455d4045803e00fc141802f028e05040a6813903a60e2c1128045222a043c3dd801d1ee5014614181a9061e0c240f1806f0d1e0d2438a858d00e21bc2017c28303e600bc32f947703461e7c0b1402f803e0534000838b0506051c01f835f001e00bc2e980030c7e148488a8607027a095402e85d5225a4f340d280cf00aa3f32025c75f003d010608f840a807f0534015c00d0001007e00f802b001500b62608224805718fc1af828b10ca000a00fc14d0001005637d8001002a02fc1564015828e003e37d8001001a003c1068141041e0c6436080030c7e005400586f52302419a00ac001001e083c00680850419003e37d8001001e094c001863f275a0ab412f809d06c20dac00a829309fa0004006825d00064eb412f84ad0476507434e87cb08f6218422f90d2802b003412e8003275a097c1ac92291436237c472823b0f9a1f7c74c8015025e023404a8991038d005691488e10f1a) (ReplayFast.packedGroup 6 0x76400481f700d6086c37684ff095a08dca0e92ab0f960cd41508805062601b6905816a80d700fc0278acf004e00ac0ec803501660714009815280d312540a94067808a1c2a01fc04f007e000202fc1450001016e96b805e809701143264043893242c201ec167000900e6a028254806b07dc50d8236804b1dcc550401f830e01dc93a8224803b068c96080f50b1a162c3ed401183ea31643668c78800b00748088011000a0fc41fb8ef3201a402c02d801f108e15ec3c2400580d6001200fcef3003a2b2c80840058022007425984c91de60014808900903ca073c0be87010e06406c80c90170b0e1cac897801e802300748088011000a011c77940118a3200748088011201a015477940119ca20094805849b117e00740ef86051ffe40447d78fbd2012004417890170332479c104830e804b007480880071de50076779801d000a009480683fd0096402c2028403045e3ebc7de80ff201200d401c8f4100b600f402180330e3e4ac4965804f25ae0022021d0091f5e405c17182cd03de0254018403da01211cc242901705c60b340f8811103de02443dc4035806a007680d851b004a403402980670b8e16ec02183fb201600f402d901b006203847c6801d00d22144422806d0aae156c809872b202d007680d8e510b0a16042c49019202a3ffc3a28261115a1ddc31e83050bba0072033c06700d7146c80d406780860094806805320361c84012900d09663ef4804803300e605341c780cf091e40642c6902720561ce2021c025201a014c1fd900b0c7e17140218f8d00d60fcc429886700cd01ae2c08589202a186c7ff40438c7e014c02d80e1008601bc80988630ca23fc480a858100d100d628c8004804b00d47c6807d000a01e47de83f51de60174070900b23fe48047d7863f0376009201ac3f51ca201ac01a407d80f201f4336901a80fb0fd42e88e51093622fc0ee40798e42406a03bc07500f22fe203ac07d00ea2bd411f8077183230541dd84c5176e01841d48c1700fe254c45c407f8eba0114479407d847e01d413a407982a208fa03bc23f00ee053c57a4077982a01dc5db9395107a1ed441b90e3047e437404a84cd0e86182444f80ab01ce018426184af182e48a4608407786aa08fc1b383850c0e213c41b84490fce102c60b90e3014e05ec91484af182101d60a7823e80e307640ea8f7703a501be1e6826480db0f341d34069879a461a033c3cd02e5001e1ef800680c310dc003405d87ba001a02cc3db000d01561ec800680a70f5c003405187aa001a025c3d3000d011e1f08006808b16a40034043807a035201fc02f02dd00ee0058000806b163c24d83ca8067013c0154031809e0002012c1790ce2195a00ec38b071e0d3200cc00d004a003c0f7801d0ede0062012c01d057a0c94007876f019900760a3800d003a003c0d0401d8362080400e803506321dbc0be401d83620afc1648055003a1d7c0c6401d833606c41ab84f520da02740d38095033624ac09740198ee61d7c1ad82010392072c0de8167019a074c18f803506d2051c1068049013a3c3c77e90770ba218042b29234800f001c00e81fb00323694485875d09f20ae41d4845f00a212ec6ce88ff1a86292c29f83a3071a0d0c07b871b2702113a00cc019003a001c25d81fa8033007400381fb003205245fb4019800e007400c8d9f096207ea00cc01d000e07ec00c882d0075006600e80071b3a00cc012803116c2139c3e69297122a32c401f80510d7e1e8405a80191a0500fe003801d0f9a245491c81fa8067007400381fb213e267c6a1923900a100c6003801d029e07ea00ec151029a051c015800f003a0484159821525ae002c01383910ede1d7c028812d002a4eb408c927501da05fa00ec00f022d001e003814f006600745bc80471a3201140038097181e0d543658ab1107213343e687ff261220542f08033003a2de40238d190c0e331c1a9809524790076003803b000e1d7400e83670e6a1a5402c802506fa0c7444e86c300950076003875d007e13e400e80470c7e0df414d84c700a20524258906900520c74191802506ea00c429f860900d100fe0238b33000e1b2c41c87cd0eba4d9c25d80931901007602e803f00a20074003837d0eba4d9c029802900ce010c5ba8cc300c21f6441c92e91c66302c191837b0a7e0322021c01d06fa00a4033800700ba1d749b3845b25d608840b688b10c1205240218069968a324c0348bda80870d5401f8051003a0c8c50d80b100862dba033c05d007e014402380071a2a116c110816d19ce286c6884053800e01743ae9367007e014400e804710ea00940298b331a2a320422d822102da025467386031a21014e01f8051000e01743ae8875004a0c741aa801d06fe20e40298b7500c3001c02e875d26ce330c3e682711c5a03247ef8dc680a7001c029805d8066001c2588044808f001c4a08033008a12b40198dcb003a2de49a68033000e011c4a08cc6808f001c02383790479011e0198007008a011c6ac83670d964d9c30388390a3a1f34a0e8dcb12be0172023c033000e01140f992bd0256009491c84ad00a2372c18e84e726ce181c1d191c10a3a220c910937a8077131c028403386aa00cc003801d007e014413a803b003a001c5ba8c0b09ea24b455880251a2a27b441b852308ca319c74b80c8807f131c003403b803a))) (q (ReplayFast.packedGroup 6 0x42ba008c8bf002615cc00b802f002100b645f82f505fa01a47308016804b2d740308d988047008400a801d015a00a40048005003200ca010c0190002004c001c02d0006009200dce2700464952001c58f000500460f081c1061e0042000c0ad0001005e01084e10ad6006c00b81808063017402c8f388017002c85f8f3700a642e2017c34524b500ae002802e800f00ac0258007008e3f82017c037005e00c40298f38806f430485b80551e6900ce17b800b05b200c6028802e80430084013804d244214cc297854308e1002e0058f2d008e42d2017d0bb008e3cba016c58b000500ae7768eeb00b23bba000c2750001009e0318000804b1c6c00040218fce000200fc4bb00010076258800080331314000401582a20002009c4c70001003e28b8000801b00340078f3300b23cda007c00700ba42fa006d0ad1e4e011c854400b80a2015479940098a320002002c51b0001000e2e880210b910006018800125ae000431f91610056000a000c00900161d7c004800b07220e2c0a3800d06b2004c01380db000204f410393ad02ba0014115941d0f9614a401c4005801e06dc15e84ad019e4f3412a927502fa084c01e40018026002c0048391071e051c007800d057a009c06d801500024ddc00284bf008a010400c808d03ca4b0406e901f032100660228f5713e60792002c00b01b612b40678009001e003415e802704260014021801924521afc470878d003900060058009001e003415e802701b600040678a1b00ee08940dc93ad046a007c93a80ec800312cc000401380121dbc00540098012036c03680db02a6004c1bd802d004e004c00590a709920182009c0090056095c0138013024e003415e80370016036c0128155012e14140678f4903ce038c308402d804e0024009836700161ddc0aa802b04ae049c00680db012e14140678e4709e2237c83e87cd0bc23dfc11b860d10fd0096004802b004e004c0b7827d00120914006c0090016009c06d800d03b2003c0f7876f0ebe07540e9835b002a00ac1b4820d009201ec04e92750a521f2c4658073095a084c06780050d7e006400ec4bf00cd00268b1802b0066009c1be800b01b600dc00e875900120e1c41c883b0f9a1ffc3c68097019e38a4012825d03aa01ec01686c30d121be403381ef246a02540f49384804b00748b180db00161d641be8009070e20e43e680971c525074017802502ba08ac1388689036d00be3e6941d1c52025c0158137005e08ec1388689038d0096019916300560074093802701b6002c3ac837d006e00241c38097019e0ae40328e2910761e341bd85070d86019c817803b03ce0674046852b004900ee2238611069a1cb43bd8ec4805b00cc039895105f100960058027011a025402d8280803b002c06d9163012e033c019837d006e0e1441c87cd0eee00740e9941d005900761c2883721c6391c0158137004e094c9d28e29005d000602b805f007e009400e88f9096a01041b088650066000400783690e7201c4118806f0dde013c18781ab031200ea038c01d11f2137c118401d80ae0da41b0803f096a00940208865233200cc02f8001001e12b404b92b10e561eec038801d0fea0aac002801920bd01c627e863d00de10bc2bb901f02f6104a037c49f015e126a01fc057007e017e0a68057812e09da020c5d1004200d408a85c88077006400240358ba2008488f402f84f2097c015c02b028e0102015c147005e051400082ad005617ec7ed844b00ad00be260802a8027004c0e2402b828e00ac0a2803b00020104156802f0e2e03e2017c02b028e0514000804100760ab41b98f2b005e1c741188738805f00ac0a280970a0a051c0008041055a0dcc79581270dbe3d849e8402b80be036c0a3802b006e054c037802f00e201d401a816080eb01bc0a9802b000200dc905802f00e200241bf88390f9a09a4a0e8271094606e2038c00900e20582039c1db1c5a07ba037c7690c7e0104001405b81b600ac0f78037038a0e1441c87cd283a06e441d878d106e438c04b80cf274a04d43ac8041001206dc0e386c31d96019a027d05b1e0e015482f4043826a06340b381d2804316f40378021015a146401d40218a3601cc3af8020807f016c00040218b7a01cc28185670aca15842b185bf009e1ce401f8339067e0d9c20982b90042010c111829b112e0772039c5bd0b7e146c2b1856102021dda037c5650ac2102a035d0ab1e6a001c860406980d601a402e80591e3d01ae8458f1d000e4242034cf19008e4232025cff300ba3f8a020c04f007f00fc03580010056002402084ad00d2012c25f850306ea01bc0138061008a0e1c41e883b0f1e1e34326936900cd01be2818375116a18a446a887b2531012e1aa81d502ba0dfc41c8271016606da020d20b000200fc004802b00d60d5402086b7009628cc11a822b06fe20e413881b9222a1a5444e404b86aa07540ed837f107220ec3e6878d1c5a1c244a881ee8083000401f80090056140c035835506ea22d43ab8027010218241c38839107a1f343c782690082076c2738e2d026607bc046860708223b14218804a808300ac000806b007e00241c388390f9a1824281941d04e206e41b38607222a1a540378075024e160c04b8fe90a561074020406f870e20e440987cd106e0d5455880b5099a042c099808d05a501ae01f804f0056) (q (ReplayFast.packedGroup 2 0x1cdc398945b22a1000600c80090002004c00180350055000e00c80010026007c00e800700060024007800d0016005c7638ebf008e3872003c015003a02b4014800f000a006400f802100460044000801d003e006400a8005001e02b400480290042008c03588bf061e004c008800700d200b401287010062) (ReplayFast.packedGroup 1 0x13003a006400280030002007c00d8599000e002439a833f004d00262b4868710aa096437b40078b32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42693 : (runProg 6 (evenMask 217) (s42693,get4 s42693 0) p42693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h64 h76 h80 h102 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s42693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z7490 u92 92),(R u1 Z3 1)⟩,⟨Z1095,Z4411,Z1095,Z1095⟩,⟨(R (R Z1894 u38 38) u39 39),Z5265,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R Z5907 u24 24),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R Z167 u12 12),Z3741,(R (R Z7684 u24 24) u64 64),(R Z167 u12 12)⟩,⟨Z1237,Z4544,Z1237,Z1237⟩,⟨(R u108 Z2165 108),Z5421,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2893,(R (R Z6491 u24 24) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z420 1),Z4000,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1383 u31 31),Z4785,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2421 109),Z5531,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3061,(R Z6810 u68 68),Z3061,Z3061⟩⟩,⟨⟨Z925,Z4260,Z925,Z925⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z4886,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2587 49),Z5665,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3321,(R Z7060 u75 75),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3577,(R Z7517 u92 92),(R u65 Z24 65)⟩,⟨Z1134,Z4449,Z1134,Z1134⟩,⟨(R u103 Z2021 103),Z5302,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,(R (R Z6027 u64 64) u68 68),Z2817,Z2817⟩⟩,⟨⟨Z285,Z3797,(R (R Z7732 u64 64) u92 92),Z285⟩,⟨Z1254,Z4653,Z1254,Z1254⟩,⟨Z2229,Z5443,Z2229,Z2229⟩,⟨(R u126 Z2973 126),Z6563,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z535 u12 12),Z4029,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1424,Z4806,Z1424,Z1424⟩,⟨(R u49 Z2491 49),Z5569,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u108 Z3095 108),(R (R Z6837 u68 68) u92 92),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z960,Z4316,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5198,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,Z5712,Z2628,Z2628⟩,⟨Z3359,(R (R Z7117 u24 24) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R Z7576 u24 24),(R u1 Z41 1)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4487,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R (R Z2054 u38 38) u39 39),Z5328,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z2841,(R (R Z6186 u24 24) u74 74),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z330 103),Z3843,(R Z7807 u64 64),(R u103 Z330 103)⟩,⟨Z1310,Z4691,Z1310,Z1310⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5468,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3006,(R Z6626 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R u80 Z760 80),Z4190,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1489 93),Z4826,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z5597,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6947 u24 24),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z993,Z4351,Z993,Z993⟩,⟨(R u103 Z1796 103),Z5221,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2671,Z5749,Z2671,Z2671⟩,⟨Z3422,(R Z7312 u75 75),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R (R Z7638 u24 24) u92 92),(R u1 Z101 1)⟩,⟨Z1193,Z4528,Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z5369,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,(R Z6406 u92 92),Z2877,Z2877⟩⟩,⟨⟨Z360,Z3883,Z360,Z360⟩,⟨(R (R Z1356 u74 74) u92 92),Z4720,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z5505,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,⟨Z3035,(R (R Z6736 u24 24) u68 68),Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4230,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4849,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2549 113),Z5638,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3295,(R Z6984 u92 92),Z3295,Z3295⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4377,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1837,Z5243,Z1837,Z1837⟩,⟨Z2734,Z5842,Z2734,Z2734⟩,⟨Z3467,(R Z7354 u75 75),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R (R Z7501 u24 24) u92 92),(R u1 Z8 1)⟩,⟨Z1112,Z4420,Z1112,Z1112⟩,⟨(R u102 Z1969 102),Z5272,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2787,(R Z5974 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R Z7688 u92 92),(R u65 Z232 65)⟩,⟨Z1241,Z4552,Z1241,Z1241⟩,⟨Z2189,Z5427,Z2189,Z2189⟩,⟨(R u113 Z2927 113),(R Z6510 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z466 14),Z4005,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4789,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨Z2435,Z5537,Z2435,Z2435⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z6819 u24 24) u68 68),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z930,Z4274,Z930,Z930⟩,⟨(R u80 Z1640 80),Z4891,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2591 49),Z5671,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3327,(R Z7065 u75 75),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3586,Z7531,(R u65 Z28 65)⟩,⟨Z1140,Z4454,Z1140,Z1140⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5307,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u103 Z2821 103),Z6070,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z294 u78 78),Z3811,Z7746,(R Z294 u78 78)⟩,⟨(R u29 Z1266 29),Z4660,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u108 Z2270 108),Z5449,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u126 Z2983 126),Z6571,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4033,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1434 u12 12),Z4810,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u49 Z2498 49),Z5574,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6847 u64 64) u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z970,Z4324,Z970,Z970⟩,⟨Z1736,Z5205,Z1736,Z1736⟩,⟨Z2645,Z5733,Z2645,Z2645⟩,⟨Z3382,Z7165,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R Z7582 u92 92),(R u1 Z45 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4496,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5337,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6246 u24 24) u75 75),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z336 103),Z3857,(R Z7842 u64 64),(R u103 Z336 103)⟩,⟨Z1321,Z4695,Z1321,Z1321⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5489,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3016,(R Z6670 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4198,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1494 93),Z4833,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2519 113),Z5603,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3245,Z6951,Z3245,Z3245⟩⟩,⟨⟨Z1003,Z4357,Z1003,Z1003⟩,⟨(R u103 Z1810 103),Z5225,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2675,Z5771,Z2675,Z2675⟩,⟨Z3430,(R Z7324 u75 75),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R (R (R Z7642 u24 24) u64 64) u92 92),(R u65 Z126 65)⟩,⟨Z1198,Z4532,Z1198,Z1198⟩,⟨(R u109 Z2116 109),Z5379,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2881,(R (R Z6450 u24 24) u92 92),Z2881,Z2881⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3954,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1360,Z4769,Z1360,Z1360⟩,⟨Z2382,Z5514,Z2382,Z2382⟩,⟨Z3042,(R (R (R Z6767 u24 24) u68 68) u75 75),Z3042,Z3042⟩⟩,⟨⟨Z897,Z4234,Z897,Z897⟩,⟨(R u93 Z1580 93),Z4855,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z5644,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3299,(R Z7015 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R u29 Z1044 29),Z4384,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1844 u44 44),Z5248,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2758 u38 38) u62 62),Z5847,(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩,⟨Z3495,(R Z7365 u75 75),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R Z7506 u24 24),(R u1 Z15 1)⟩,⟨(R Z1118 u24 24),Z4427,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5292,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨Z2794,(R Z5990 u68 68),Z2794,Z2794⟩⟩,⟨⟨(R u14 Z255 14),Z3764,(R Z7706 u92 92),(R u14 Z255 14)⟩,⟨Z1245,Z4570,Z1245,Z1245⟩,⟨(R Z2210 u44 44),Z5432,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2939 113),(R (R Z6531 u64 64) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4011,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4795,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5544,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3080,(R (R Z6825 u24 24) u68 68),Z3080,Z3080⟩⟩,⟨⟨Z934,Z4294,Z934,Z934⟩,⟨(R u80 Z1652 80),Z4897,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2605 113),Z5694,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3337,Z7087,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,Z7543,(R u65 Z32 65)⟩,⟨Z1145,Z4467,Z1145,Z1145⟩,⟨Z2030,Z5314,Z2030,Z2030⟩,⟨Z2828,(R Z6106 u75 75),Z2828,Z2828⟩⟩,⟨⟨Z305,Z3825,Z7761,Z305⟩,⟨(R u93 Z1286 93),Z4672,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5454,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u126 Z2990 126),Z6587,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4037,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1470 29),Z4815,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2507 113),Z5580,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z6857 u68 68),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨Z983,Z4328,Z983,Z983⟩,⟨(R u102 Z1755 102),Z5210,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2651,Z5738,Z2651,Z2651⟩,⟨Z3393,(R Z7207 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3644,(R Z7611 u64 64),(R (R Z87 u68 68) u74 74)⟩,⟨Z1179,Z4511,Z1179,Z1179⟩,⟨(R u103 Z2063 103),Z5348,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2867,(R Z6354 u24 24),Z2867,Z2867⟩⟩,⟨⟨Z343,Z3861,(R Z7851 u64 64),Z343⟩,⟨Z1328,Z4705,Z1328,Z1328⟩,⟨(R u45 Z2300 45),Z5494,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3023,(R Z6686 u64 64),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4206,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1501 29),Z4838,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),Z5611,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3259 u125 125),(R Z6970 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z1010 u24 24),Z4366,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1821,Z5231,Z1821,Z1821⟩,⟨Z2679,Z5778,Z2679,Z2679⟩,⟨Z3455,(R (R Z7335 u24 24) u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z147,Z3715,(R Z7661 u24 24),Z147⟩,⟨Z1229,Z4536,Z1229,Z1229⟩,⟨Z2133,Z5403,Z2133,Z2133⟩,⟨Z2885,(R Z6459 u24 24),Z2885,Z2885⟩⟩,⟨⟨(R u80 Z387 80),Z3986,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1368,Z4773,Z1368,Z1368⟩,⟨(R u45 Z2394 45),Z5518,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3046,(R Z6793 u68 68),Z3046,Z3046⟩⟩,⟨⟨Z904,Z4240,Z904,Z904⟩,⟨(R u93 Z1590 93),Z4862,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),Z5651,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u126 Z3304 126),(R Z7036 u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z1065,Z4400,Z1065,Z1065⟩,⟨(R u108 Z1849 108),Z5254,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u126 (R u102 Z2768 102) 126),Z5854,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩,⟨Z3501,(R (R Z7369 u64 64) u75 75),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R Z7510 u24 24),(R u65 Z20 65)⟩,⟨Z1124,Z4432,Z1124,Z1124⟩,⟨(R u103 Z2010 103),Z5297,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2810 u39 39),(R Z6006 u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z270 u38 38),Z3774,(R (R Z7722 u64 64) u92 92),(R Z270 u38 38)⟩,⟨Z1250,Z4587,Z1250,Z1250⟩,⟨(R u108 Z2218 108),Z5438,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2950,Z6546,Z2950,Z2950⟩⟩,⟨⟨Z531,Z4024,Z531,Z531⟩,⟨Z1417,Z4800,Z1417,Z1417⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5550,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u108 Z3086 108),(R (R Z6829 u68 68) u92 92),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z954,Z4302,Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5193,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),Z5702,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3352,(R Z7110 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7559,(R u1 Z37 1)⟩,⟨Z1160,Z4471,Z1160,Z1160⟩,⟨Z2050,Z5320,Z2050,Z2050⟩,⟨(R u103 Z2832 103),Z6146,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z317,Z3832,Z7785,Z317⟩,⟨(R u93 Z1299 93),Z4676,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2280 108),Z5460,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3000,(R Z6599 u64 64),Z3000,Z3000⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4045,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1484 93),Z4821,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),Z5587,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R Z6873 u64 64) u68 68),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨Z988,Z4342,Z988,Z988⟩,⟨Z1765,Z5216,Z1765,Z1765⟩,⟨Z2663,Z5743,Z2663,Z2663⟩,⟨Z3412,(R (R Z7234 u24 24) u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R (R Z7633 u24 24) u92 92),(R u1 Z91 1)⟩,⟨Z1183,Z4516,Z1183,Z1183⟩,⟨(R u102 Z2069 102),Z5360,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2873,Z6382,Z2873,Z2873⟩⟩,⟨⟨Z347,Z3875,Z347,Z347⟩,⟨Z1333,Z4710,Z1333,Z1333⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5499,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3030,(R (R Z6719 u24 24) u68 68),Z3030,Z3030⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4212,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4844,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2529 49),Z5616,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u126 Z3291 126),(R Z6979 u24 24),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z1022,Z4372,Z1022,Z1022⟩,⟨Z1828,Z5236,Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z5783,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3462,(R (R Z7344 u75 75) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3724,(R Z7676 u24 24),(R Z163 u12 12)⟩,⟨Z1233,Z4540,Z1233,Z1233⟩,⟨(R Z2158 u44 44),Z5416,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2889,(R Z6478 u24 24),Z2889,Z2889⟩⟩,⟨⟨Z395,Z3992,Z395,Z395⟩,⟨Z1375,Z4779,Z1375,Z1375⟩,⟨(R u109 Z2411 109),Z5526,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3050,(R Z6800 u68 68),Z3050,Z3050⟩⟩,⟨⟨Z921,Z4251,Z921,Z921⟩,⟨(R u93 Z1594 93),Z4867,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),Z5658,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3317,(R (R Z7056 u24 24) u75 75),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1082 93),Z4404,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,Z5261,Z1856,Z1856⟩,⟨Z2773,Z5863,Z2773,Z2773⟩,⟨Z3512,(R (R Z7376 u64 64) u75 75),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,Z7493,(R u1 Z4 1)⟩,⟨Z1101,Z4412,Z1101,Z1101⟩,⟨(R u102 Z1962 102),Z5267,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 Z2778 126),(R Z5951 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R Z7685 u24 24),(R u1 Z195 1)⟩,⟨Z1238,Z4549,Z1238,Z1238⟩,⟨Z2170,Z5424,Z2170,Z2170⟩,⟨(R u49 Z2895 49),(R Z6495 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4001,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1386 u31 31),Z4786,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5532,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3067,(R Z6812 u68 68),Z3067,Z3067⟩⟩,⟨⟨Z926,Z4262,Z926,Z926⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z4888,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u49 Z2588 49),Z5666,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3323,(R Z7062 u75 75),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3581,(R Z7520 u92 92),(R u65 Z25 65)⟩,⟨Z1135,Z4450,Z1135,Z1135⟩,⟨(R u103 Z2022 103),Z5303,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,Z6030,Z2818,Z2818⟩⟩,⟨⟨(R u102 Z286 102),Z3799,Z7733,(R u102 Z286 102)⟩,⟨(R u29 Z1255 29),Z4655,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2232,Z5444,Z2232,Z2232⟩,⟨Z2976,(R Z6566 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R Z536 u12 12),Z4030,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1426,Z4807,Z1426,Z1426⟩,⟨(R u49 Z2492 49),Z5571,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3100 u92 92),(R (R (R Z6838 u64 64) u68 68) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z967,Z4317,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5201,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2633,Z5714,Z2633,Z2633⟩,⟨Z3372,(R Z7122 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R (R Z7577 u24 24) u64 64),(R u1 Z42 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4491,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R Z2055 u39 39),Z5329,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2843,(R (R Z6187 u24 24) u74 74),Z2843,Z2843⟩⟩,⟨⟨Z332,Z3852,Z7810,Z332⟩,⟨Z1311,Z4692,Z1311,Z1311⟩,⟨(R u108 Z2285 108),Z5469,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3009,Z6654,Z3009,Z3009⟩⟩,⟨⟨(R Z776 u75 75),Z4192,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1490 93),Z4827,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),Z5598,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z6948 u92 92),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z997,Z4352,Z997,Z997⟩,⟨(R u103 Z1797 103),Z5222,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2672,Z5751,Z2672,Z2672⟩,⟨Z3424,(R (R Z7320 u24 24) u75 75),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,(R (R Z7639 u24 24) u92 92),(R u1 Z102 1)⟩,⟨Z1195,Z4529,Z1195,Z1195⟩,⟨(R u45 Z2089 45),Z5372,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2878,Z6426,Z2878,Z2878⟩⟩,⟨⟨Z366,Z3884,Z366,Z366⟩,⟨(R (R Z1357 u74 74) u92 92),Z4727,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2330 45),Z5507,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3037,(R (R Z6737 u68 68) u92 92),Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4231,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),Z4852,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z5639,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3296,(R Z6988 u92 92),Z3296,Z3296⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4379,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R Z1839 u44 44),Z5244,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2738,Z5843,Z2738,Z2738⟩,⟨Z3488,(R Z7356 u75 75),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R Z7502 u24 24),(R u1 Z9 1)⟩,⟨Z1114,Z4422,Z1114,Z1114⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z5273,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨Z2789,(R Z5978 u68 68),Z2789,Z2789⟩⟩,⟨⟨(R Z244 u101 101),Z3761,(R Z7689 u92 92),(R Z244 u101 101)⟩,⟨Z1242,Z4563,Z1242,Z1242⟩,⟨Z2205,Z5428,Z2205,Z2205⟩,⟨(R u113 Z2928 113),(R Z6514 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z476 14),Z4006,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1408 u92 92),Z4792,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5538,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z6820 u24 24) u68 68),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z931,Z4286,Z931,Z931⟩,⟨(R u80 Z1642 80),Z4893,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2602 113),Z5688,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3328,(R Z7066 u75 75),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z7540,(R u65 Z29 65)⟩,⟨Z1142,Z4456,Z1142,Z1142⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5309,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2822,Z6078,Z2822,Z2822⟩⟩,⟨⟨Z300,Z3813,(R Z7747 u64 64),Z300⟩,⟨(R u29 Z1267 29),Z4663,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2271 108),Z5450,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z2984 126),Z6578,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4034,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1437 u12 12),Z4812,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2502 49),Z5576,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u126 Z3195 126),(R Z6848 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z971,Z4325,Z971,Z971⟩,⟨(R u102 Z1749 102),Z5207,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2646,Z5734,Z2646,Z2646⟩,⟨Z3384,(R Z7172 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7584 u92 92),(R u65 Z67 65)⟩,⟨Z1175,Z4500,Z1175,Z1175⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5339,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6251 u75 75) u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z340,Z3858,Z7844,Z340⟩,⟨Z1322,Z4696,Z1322,Z1322⟩,⟨(R u108 Z2289 108),Z5490,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3017,Z6674,Z3017,Z3017⟩⟩,⟨⟨(R u80 Z812 80),Z4200,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1496 93),Z4834,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2520 113),Z5604,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3246,Z6955,Z3246,Z3246⟩⟩,⟨⟨Z1004,Z4358,Z1004,Z1004⟩,⟨Z1815,Z5228,Z1815,Z1815⟩,⟨Z2676,Z5773,Z2676,Z2676⟩,⟨Z3451,(R (R (R Z7332 u24 24) u75 75) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R Z7643 u24 24),(R u65 Z127 65)⟩,⟨Z1199,Z4533,Z1199,Z1199⟩,⟨(R u109 Z2121 109),Z5381,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2882,(R (R Z6451 u24 24) u92 92),Z2882,Z2882⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3982,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1362,Z4770,Z1362,Z1362⟩,⟨(R u45 Z2383 45),Z5515,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3043,(R (R Z6769 u68 68) u75 75),Z3043,Z3043⟩⟩,⟨⟨Z898,Z4235,Z898,Z898⟩,⟨(R u93 Z1581 93),Z4856,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),Z5646,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u126 Z3301 126),(R Z7026 u64 64),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u29 Z1051 29),Z4394,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1845,Z5251,Z1845,Z1845⟩,⟨(R (R Z2760 u38 38) u62 62),Z5849,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩,⟨Z3496,(R Z7366 u75 75),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R Z7507 u24 24),(R u1 Z16 1)⟩,⟨(R Z1119 u24 24),Z4428,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5293,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2796,(R Z5994 u68 68),Z2796,Z2796⟩⟩,⟨⟨(R u14 Z258 14),Z3765,(R (R Z7711 u64 64) u92 92),(R u14 Z258 14)⟩,⟨Z1246,Z4571,Z1246,Z1246⟩,⟨(R Z2211 u44 44),Z5433,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2942 u125 125),Z6534,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z524,Z4012,Z524,Z524⟩,⟨(R Z1412 u75 75),Z4796,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5546,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3081 108),(R (R Z6826 u24 24) u68 68),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z936,Z4295,Z936,Z936⟩,⟨(R Z1654 u92 92),Z4898,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2612 113),Z5698,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3339,Z7089,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7544,(R u65 Z34 65)⟩,⟨Z1146,Z4468,Z1146,Z1146⟩,⟨Z2047,Z5315,Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z6118,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z306,Z3826,Z7770,Z306⟩,⟨(R u93 Z1287 93),Z4673,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5457,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 Z2991 126),Z6591,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4038,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1472 29),Z4816,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2508 113),Z5581,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z6861 u68 68),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z984,Z4330,Z984,Z984⟩,⟨(R u102 Z1756 102),Z5211,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2652,Z5739,Z2652,Z2652⟩,⟨Z3394,(R (R Z7214 u64 64) u74 74),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R Z7622 u64 64),Z88⟩,⟨Z1180,Z4512,Z1180,Z1180⟩,⟨(R u103 Z2065 103),Z5353,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2868,(R Z6358 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u103 Z344 103),Z3864,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1329,Z4706,Z1329,Z1329⟩,⟨(R u45 Z2302 45),Z5495,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3026,(R Z6707 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4207,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u29 Z1502 29),Z4839,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),Z5612,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3260 u125 125),(R (R Z6971 u24 24) u92 92),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z1011 u24 24),Z4367,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1822,Z5232,Z1822,Z1822⟩,⟨Z2680,Z5779,Z2680,Z2680⟩,⟨Z3456,(R (R Z7337 u24 24) u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z148,Z3716,(R Z7665 u24 24),Z148⟩,⟨Z1230,Z4537,Z1230,Z1230⟩,⟨Z2136,Z5408,Z2136,Z2136⟩,⟨Z2886,(R Z6462 u24 24),Z2886,Z2886⟩⟩,⟨⟨Z389,Z3987,Z389,Z389⟩,⟨Z1369,Z4774,Z1369,Z1369⟩,⟨(R u45 Z2395 45),Z5520,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3047,(R (R Z6794 u24 24) u68 68),Z3047,Z3047⟩⟩,⟨⟨Z906,Z4242,Z906,Z906⟩,⟨(R u93 Z1591 93),Z4863,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2558 113),Z5653,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u126 Z3305 126),(R (R Z7041 u24 24) u74 74),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u93 Z1070 93),Z4401,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z5255,Z1850,Z1850⟩,⟨(R u126 Z2769 126),Z5856,(R u126 Z2769 126),(R u126 Z2769 126)⟩,⟨Z3503,(R Z7371 u75 75),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z7511 u24 24) u64 64),(R u65 Z21 65)⟩,⟨Z1127,Z4443,Z1127,Z1127⟩,⟨(R u103 Z2011 103),Z5298,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2813 u39 39),(R Z6010 u68 68),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z276,Z3776,(R Z7725 u92 92),Z276⟩,⟨Z1251,Z4588,Z1251,Z1251⟩,⟨(R u108 Z2220 108),Z5439,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2961,Z6547,Z2961,Z2961⟩⟩,⟨⟨Z532,Z4025,Z532,Z532⟩,⟨Z1418,Z4801,Z1418,Z1418⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5566,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3089,(R (R Z6830 u68 68) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z957,Z4310,Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5194,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),Z5704,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3353,(R Z7112 u24 24),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R Z7567 u24 24) u92 92),(R u1 Z38 1)⟩,⟨Z1161,Z4472,Z1161,Z1161⟩,⟨(R (R Z2051 u38 38) u39 39),Z5322,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u103 Z2833 103),Z6150,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z322 u39 39),Z3835,(R Z7786 u64 64),(R Z322 u39 39)⟩,⟨Z1304,Z4680,Z1304,Z1304⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5461,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3003,Z6606,Z3003,Z3003⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4046,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1485 93),Z4822,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),Z5588,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,(R Z6876 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z989,Z4343,Z989,Z989⟩,⟨(R Z1787 u39 39),Z5217,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2664,Z5744,Z2664,Z2664⟩,⟨Z3413,(R Z7285 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3654,(R (R Z7634 u24 24) u92 92),(R u1 Z92 1)⟩,⟨Z1184,Z4525,Z1184,Z1184⟩,⟨(R u102 Z2070 102),Z5362,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2874,(R Z6398 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨Z1342,Z4711,Z1342,Z1342⟩,⟨(R u109 Z2318 109),Z5500,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3031,(R (R Z6720 u68 68) u92 92),Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4215,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4845,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2530 49),Z5633,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u126 Z3292 126),(R (R Z6981 u24 24) u64 64),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z1028,Z4373,Z1028,Z1028⟩,⟨Z1830,Z5237,Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z5787,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3463,(R (R Z7345 u75 75) u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z164,Z3733,(R (R Z7677 u24 24) u64 64),Z164⟩,⟨Z1234,Z4541,Z1234,Z1234⟩,⟨(R Z2159 u44 44),Z5418,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2890,(R Z6482 u24 24),Z2890,Z2890⟩⟩,⟨⟨(R u80 Z399 80),Z3994,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1376,Z4780,Z1376,Z1376⟩,⟨(R u109 Z2412 109),Z5527,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3052,(R (R Z6805 u64 64) u68 68),Z3052,Z3052⟩⟩,⟨⟨Z922,Z4252,Z922,Z922⟩,⟨(R u93 Z1595 93),Z4883,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2578 49),Z5659,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3318,(R (R Z7057 u75 75) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1083 93),Z4408,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1858 108),Z5262,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u126 (R u102 Z2774 102) 126),Z5865,(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩,⟨Z3524,(R (R Z7387 u64 64) u75 75),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,Z7495,(R u1 Z5 1)⟩,⟨Z1102,Z4418,Z1102,Z1102⟩,⟨(R u102 Z1963 102),Z5270,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2779 102),(R Z5954 u68 68),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R (R Z7686 u24 24) u64 64),(R u65 Z221 65)⟩,⟨Z1239,Z4550,Z1239,Z1239⟩,⟨(R u108 Z2176 108),Z5425,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2916,(R Z6499 u92 92),Z2916,Z2916⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4002,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1401,Z4787,Z1401,Z1401⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5535,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z6817 u64 64) u68 68),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z927,Z4266,Z927,Z927⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z4889,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2589 49),Z5667,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3324,(R Z7063 u75 75),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3582,(R (R Z7521 u64 64) u92 92),(R u65 Z26 65)⟩,⟨Z1138,Z4451,Z1138,Z1138⟩,⟨(R u103 Z2023 103),Z5304,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),(R Z6054 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u102 Z289 102),Z3800,(R Z7740 u64 64),(R u102 Z289 102)⟩,⟨(R u29 Z1260 29),Z4656,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2241 u75 75),Z5447,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u126 Z2978 126),(R Z6567 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z537 u12 12),Z4031,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1428,Z4808,Z1428,Z1428⟩,⟨(R u49 Z2493 49),Z5572,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6840 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z968,Z4318,Z968,Z968⟩,⟨Z1712,Z5203,Z1712,Z1712⟩,⟨Z2639,Z5716,Z2639,Z2639⟩,⟨Z3373,(R (R Z7127 u64 64) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R Z7579 u92 92),(R u1 Z43 1)⟩,⟨(R Z1171 u24 24),Z4492,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2056 u38 38),Z5330,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2846,(R (R Z6190 u74 74) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u103 Z333 103),Z3854,(R Z7814 u64 64),(R u103 Z333 103)⟩,⟨Z1315,Z4693,Z1315,Z1315⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5470,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3011,Z6658,Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4194,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1491 93),Z4828,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),Z5601,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3242,Z6949,Z3242,Z3242⟩⟩,⟨⟨Z998,Z4355,Z998,Z998⟩,⟨(R u103 Z1808 103),Z5223,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2673,Z5769,Z2673,Z2673⟩,⟨Z3427,(R (R Z7321 u75 75) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R (R Z7640 u24 24) u92 92),(R u1 Z103 1)⟩,⟨Z1196,Z4530,Z1196,Z1196⟩,⟨(R u109 Z2110 109),Z5377,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2879,Z6430,Z2879,Z2879⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3885,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1358 u74 74),Z4728,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5510,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3038,(R Z6742 u68 68),Z3038,Z3038⟩⟩,⟨⟨Z883,Z4232,Z883,Z883⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4853,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2551 113),Z5642,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3297,(R Z6989 u92 92),Z3297,Z3297⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4380,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R Z1842 u44 44),Z5246,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2747,Z5844,Z2747,Z2747⟩,⟨Z3489,(R Z7362 u75 75),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3555,(R Z7503 u24 24),(R u1 Z10 1)⟩,⟨(R Z1116 u24 24),Z4425,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5274,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨Z2791,(R (R Z5982 u24 24) u68 68),Z2791,Z2791⟩⟩,⟨⟨Z247,Z3762,(R Z7691 u92 92),Z247⟩,⟨Z1243,Z4564,Z1243,Z1243⟩,⟨Z2208,Z5430,Z2208,Z2208⟩,⟨(R u113 Z2933 113),(R Z6522 u92 92),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z477 14),Z4007,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4793,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5539,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z6821 u24 24) u68 68),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z932,Z4290,Z932,Z932⟩,⟨(R u80 Z1646 80),Z4894,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2603 113),Z5692,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3333,(R Z7083 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7541,(R u65 Z30 65)⟩,⟨Z1143,Z4458,Z1143,Z1143⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5311,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u103 Z2823 103),Z6082,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z302,Z3823,Z7757,Z302⟩,⟨Z1278,Z4670,Z1278,Z1278⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5451,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 Z2985 126),Z6579,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u14 Z688 14),Z4035,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1438 u12 12),Z4813,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2505 49),Z5577,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u126 Z3199 126),(R Z6854 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z979,Z4326,Z979,Z979⟩,⟨(R u102 Z1750 102),Z5208,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2647,Z5735,Z2647,Z2647⟩,⟨Z3385,(R (R Z7180 u74 74) u75 75),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7586 u92 92),(R u65 Z68 65)⟩,⟨Z1177,Z4504,Z1177,Z1177⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5341,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6274 u75 75),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z3859,Z7846,(R u103 Z341 103)⟩,⟨Z1323,Z4699,Z1323,Z1323⟩,⟨(R u45 Z2297 45),Z5491,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,Z6682,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4202,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4835,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2521 113),Z5605,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3254,(R Z6958 u64 64),Z3254,Z3254⟩⟩,⟨⟨Z1005,Z4360,Z1005,Z1005⟩,⟨Z1818,Z5229,Z1818,Z1818⟩,⟨Z2677,Z5774,Z2677,Z2677⟩,⟨Z3452,(R (R Z7333 u24 24) u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R Z7646 u24 24),(R u65 Z130 65)⟩,⟨Z1200,Z4534,Z1200,Z1200⟩,⟨(R u109 Z2122 109),Z5398,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2883,(R Z6454 u24 24),Z2883,Z2883⟩⟩,⟨⟨(R u80 Z381 80),Z3983,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1363,Z4771,Z1363,Z1363⟩,⟨(R u45 Z2385 45),Z5516,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3044,(R (R Z6771 u68 68) u75 75),Z3044,Z3044⟩⟩,⟨⟨Z900,Z4236,Z900,Z900⟩,⟨(R u93 Z1582 93),Z4858,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),Z5647,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u126 Z3302 126),Z7029,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u29 Z1056 29),Z4396,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u108 Z1846 108),Z5252,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 Z2762 126),Z5851,(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3498,(R Z7367 u75 75),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R Z7508 u24 24),(R u1 Z18 1)⟩,⟨(R Z1121 u24 24),Z4430,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2008 103),Z5294,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2802,(R Z5995 u68 68),Z2802,Z2802⟩⟩,⟨⟨(R u14 Z261 14),Z3767,(R Z7719 u92 92),(R u14 Z261 14)⟩,⟨Z1248,Z4572,Z1248,Z1248⟩,⟨(R Z2212 u44 44),Z5436,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2946,Z6535,Z2946,Z2946⟩⟩,⟨⟨Z525,Z4022,Z525,Z525⟩,⟨Z1414,Z4798,Z1414,Z1414⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5547,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3083,(R (R Z6827 u24 24) u68 68),Z3083,Z3083⟩⟩,⟨⟨Z941,Z4296,Z941,Z941⟩,⟨Z1659,Z4900,Z1659,Z1659⟩,⟨(R u113 Z2613 113),Z5699,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3341,(R Z7096 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7545 u64 64),Z35⟩,⟨Z1147,Z4469,Z1147,Z1147⟩,⟨Z2048,Z5316,Z2048,Z2048⟩,⟨(R u103 Z2830 103),(R Z6122 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z308,Z3829,Z7774,Z308⟩,⟨(R u93 Z1292 93),Z4674,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5458,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2996,Z6595,Z2996,Z2996⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4039,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1477 29),Z4819,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),Z5583,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R Z6862 u64 64) u68 68),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩⟩,⟨⟨Z985,Z4331,Z985,Z985⟩,⟨(R u102 Z1757 102),Z5212,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2659,Z5740,Z2659,Z2659⟩,⟨Z3395,(R (R Z7216 u74 74) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,Z7625,(R u1 Z89 1)⟩,⟨Z1181,Z4514,Z1181,Z1181⟩,⟨(R u103 Z2066 103),Z5356,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2871,(R Z6359 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u103 Z345 103),Z3866,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1330,Z4707,Z1330,Z1330⟩,⟨(R u45 Z2304 45),Z5496,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3028,(R Z6711 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4208,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4842,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2526 49),Z5613,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3261 u125 125),(R Z6974 u24 24),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z1016,Z4368,Z1016,Z1016⟩,⟨Z1824,Z5234,Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z5780,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3458,(R (R Z7341 u24 24) u75 75),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z160,Z3719,(R (R Z7666 u24 24) u64 64),Z160⟩,⟨Z1231,Z4538,Z1231,Z1231⟩,⟨Z2156,Z5409,Z2156,Z2156⟩,⟨Z2887,(R Z6470 u24 24),Z2887,Z2887⟩⟩,⟨⟨(R u80 Z393 80),Z3988,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1370,Z4777,Z1370,Z1370⟩,⟨(R u45 Z2398 45),Z5521,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3048,(R (R Z6795 u68 68) u92 92),Z3048,Z3048⟩⟩,⟨⟨Z907,Z4243,Z907,Z907⟩,⟨(R u93 Z1592 93),Z4864,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,Z5656,Z2575,Z2575⟩,⟨(R u126 Z3306 126),(R Z7054 u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u93 Z1076 93),Z4402,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1852 108),Z5257,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u102 Z2770 102),Z5857,(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3505,(R Z7373 u75 75),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R Z7514 u92 92),(R u65 Z22 65)⟩,⟨Z1128,Z4447,Z1128,Z1128⟩,⟨(R u103 Z2013 103),Z5299,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2815,(R Z6022 u68 68),Z2815,Z2815⟩⟩,⟨⟨(R u102 Z277 102),Z3793,(R (R Z7729 u64 64) u92 92),(R u102 Z277 102)⟩,⟨Z1252,Z4651,Z1252,Z1252⟩,⟨(R u108 Z2221 108),Z5440,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2962,Z6550,Z2962,Z2962⟩⟩,⟨⟨(R Z533 u12 12),Z4026,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1420,Z4802,Z1420,Z1420⟩,⟨(R u80 Z2481 80),Z5567,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u108 Z3090 108),(R (R Z6831 u68 68) u92 92),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z958,Z4312,Z958,Z958⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5196,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),Z5710,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3355,(R Z7115 u24 24),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R Z7572 u24 24),(R u1 Z39 1)⟩,⟨Z1164,Z4475,Z1164,Z1164⟩,⟨(R (R Z2052 u38 38) u39 39),Z5324,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2835,(R Z6166 u64 64),Z2835,Z2835⟩⟩,⟨⟨(R Z323 u39 39),Z3837,Z7789,(R Z323 u39 39)⟩,⟨Z1307,Z4683,Z1307,Z1307⟩,⟨(R u108 Z2282 108),Z5463,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3004,Z6610,Z3004,Z3004⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4047,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1486 93),Z4823,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),Z5593,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3232 u64 64),(R Z6889 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z991,Z4347,Z991,Z991⟩,⟨(R Z1788 u39 39),Z5218,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2667,Z5746,Z2667,Z2667⟩,⟨Z3417,(R (R Z7308 u24 24) u75 75),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3656,(R (R Z7635 u24 24) u92 92),(R u1 Z99 1)⟩,⟨Z1186,Z4526,Z1186,Z1186⟩,⟨(R u102 Z2072 102),Z5366,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2875,(R Z6399 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨(R (R Z1354 u74 74) u92 92),Z4712,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u109 Z2321 109),Z5502,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3032,(R (R Z6730 u64 64) u68 68),Z3032,Z3032⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4216,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z4846,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),Z5634,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u126 Z3293 126),(R Z6982 u92 92),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4374,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1831,Z5241,Z1831,Z1831⟩,⟨(R u113 Z2720 113),Z5838,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3464,(R (R (R Z7352 u64 64) u75 75) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3735,(R Z7680 u24 24),(R Z165 u12 12)⟩,⟨Z1235,Z4542,Z1235,Z1235⟩,⟨Z2161,Z5419,Z2161,Z2161⟩,⟨Z2891,(R Z6486 u24 24),Z2891,Z2891⟩⟩,⟨⟨(R Z402 u68 68),Z3996,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1380,Z4781,Z1380,Z1380⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5528,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3054,(R (R Z6806 u24 24) u68 68),Z3054,Z3054⟩⟩,⟨⟨Z923,Z4254,Z923,Z923⟩,⟨Z1606,Z4884,Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z5660,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3319,(R Z7058 u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1088 93),Z4409,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u108 Z1861 108),Z5263,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u126 Z2775 126),Z5867,(R u126 Z2775 126),(R u126 Z2775 126)⟩,⟨Z3527,(R Z7390 u75 75),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3538,(R Z7500 u64 64),(R u1 Z7 1)⟩,⟨Z1105,Z4419,Z1105,Z1105⟩,⟨(R u102 Z1966 102),Z5271,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R Z5958 u68 68),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R (R Z7687 u24 24) u64 64),(R u65 Z226 65)⟩,⟨Z1240,Z4551,Z1240,Z1240⟩,⟨(R (R Z2187 u74 74) u110 110),Z5426,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u113 Z2921 113),(R Z6502 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z465 14),Z4004,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1404,Z4788,Z1404,Z1404⟩,⟨(R u109 Z2424 109),Z5536,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3074 u64 64),(R (R (R Z6818 u24 24) u68 68) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z929,Z4270,Z929,Z929⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z4890,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u49 Z2590 49),Z5669,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3325,(R Z7064 u75 75),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3585,Z7523,(R u65 Z27 65)⟩,⟨Z1139,Z4452,Z1139,Z1139⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5306,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2820,(R Z6058 u92 92),Z2820,Z2820⟩⟩,⟨⟨(R u102 Z292 102),Z3810,Z7742,(R u102 Z292 102)⟩,⟨(R u29 Z1261 29),Z4659,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u108 Z2269 108),Z5448,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z2979 126),Z6570,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4032,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1431,Z4809,Z1431,Z1431⟩,⟨(R u49 Z2497 49),Z5573,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6846 u68 68),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z969,Z4322,Z969,Z969⟩,⟨(R Z1735 u38 38),Z5204,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2640,Z5732,Z2640,Z2640⟩,⟨Z3375,(R Z7151 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R Z7580 u92 92),(R u1 Z44 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4495,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5335,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R Z2861 u64 64),(R Z6214 u74 74),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u103 Z335 103),Z3856,Z7835,(R u103 Z335 103)⟩,⟨Z1316,Z4694,Z1316,Z1316⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5472,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3012,Z6666,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4196,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1493 93),Z4832,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),Z5602,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3243,Z6950,Z3243,Z3243⟩⟩,⟨⟨Z999,Z4356,Z999,Z999⟩,⟨(R u103 Z1809 103),Z5224,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2674,Z5770,Z2674,Z2674⟩,⟨Z3428,(R Z7323 u75 75),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R (R Z7641 u24 24) u92 92),(R u1 Z104 1)⟩,⟨Z1197,Z4531,Z1197,Z1197⟩,⟨(R u109 Z2115 109),Z5378,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2880,(R Z6446 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3886,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4768,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5511,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3041,(R (R (R Z6753 u68 68) u74 74) u92 92),Z3041,Z3041⟩⟩,⟨⟨Z894,Z4233,Z894,Z894⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4854,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2552 113),Z5643,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3298,(R (R Z6991 u64 64) u92 92),Z3298,Z3298⟩⟩,⟨⟨Z1042,Z4382,Z1042,Z1042⟩,⟨(R Z1843 u44 44),Z5247,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z2755 u38 38) u62 62),Z5846,(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩,⟨Z3491,(R Z7364 u75 75),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3559,(R Z7504 u24 24),(R u1 Z11 1)⟩,⟨(R Z1117 u24 24),Z4426,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5276,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2792,(R (R Z5986 u68 68) u92 92),Z2792,Z2792⟩⟩,⟨⟨(R u14 Z249 14),Z3763,(R (R Z7704 u64 64) u92 92),(R u14 Z249 14)⟩,⟨Z1244,Z4568,Z1244,Z1244⟩,⟨Z2209,Z5431,Z2209,Z2209⟩,⟨(R u113 Z2934 113),(R (R Z6530 u64 64) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4008,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1410 u75 75) u92 92),Z4794,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5541,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3079,(R (R Z6823 u24 24) u68 68),Z3079,Z3079⟩⟩,⟨⟨Z933,Z4293,Z933,Z933⟩,⟨(R u80 Z1648 80),Z4895,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2604 113),Z5693,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3335,(R Z7084 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7542,(R u65 Z31 65)⟩,⟨Z1144,Z4466,Z1144,Z1144⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5313,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u103 Z2827 103),(R Z6098 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z303,Z3824,(R Z7758 u64 64),Z303⟩,⟨(R u93 Z1281 93),Z4671,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2273 108),Z5453,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z2989 126),Z6582,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4036,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1469 29),Z4814,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2506 113),Z5578,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u126 Z3202 126),(R (R Z6855 u64 64) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z980,Z4327,Z980,Z980⟩,⟨(R u102 Z1751 102),Z5209,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2648,Z5737,Z2648,Z2648⟩,⟨Z3392,(R (R Z7203 u24 24) u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R (R Z7587 u64 64) u92 92),(R u65 Z71 65)⟩,⟨Z1178,Z4510,Z1178,Z1178⟩,⟨(R u103 Z2062 103),Z5347,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6350,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z3860,(R Z7848 u64 64),(R u103 Z342 103)⟩,⟨Z1327,Z4700,Z1327,Z1327⟩,⟨(R u45 Z2298 45),Z5493,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3021,Z6683,Z3021,Z3021⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4203,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1500,Z4837,Z1500,Z1500⟩,⟨Z2522,Z5607,Z2522,Z2522⟩,⟨(R Z3258 u125 125),(R Z6959 u24 24),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z1009,Z4365,Z1009,Z1009⟩,⟨Z1819,Z5230,Z1819,Z1819⟩,⟨Z2678,Z5775,Z2678,Z2678⟩,⟨Z3454,(R (R Z7334 u24 24) u75 75),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3713,(R Z7654 u24 24),(R (R Z139 u68 68) u75 75)⟩,⟨Z1228,Z4535,Z1228,Z1228⟩,⟨(R u109 Z2128 109),Z5402,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2884,(R Z6458 u24 24),Z2884,Z2884⟩⟩,⟨⟨Z382,Z3984,Z382,Z382⟩,⟨Z1364,Z4772,Z1364,Z1364⟩,⟨(R u45 Z2386 45),Z5517,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3045,(R (R Z6773 u68 68) u75 75),Z3045,Z3045⟩⟩,⟨⟨Z901,Z4239,Z901,Z901⟩,⟨(R u93 Z1583 93),Z4861,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2556 113),Z5649,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u126 Z3303 126),(R Z7035 u64 64),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u29 Z1057 29),Z4397,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1847,Z5253,Z1847,Z1847⟩,⟨Z2764,Z5853,Z2764,Z2764⟩,⟨Z3500,(R Z7368 u75 75),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R Z7509 u24 24),(R u65 Z19 65)⟩,⟨Z1122,Z4431,Z1122,Z1122⟩,⟨(R u103 Z2009 103),Z5295,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2805,(R Z5998 u68 68),Z2805,Z2805⟩⟩,⟨⟨(R u14 Z264 14),Z3773,(R Z7721 u92 92),(R u14 Z264 14)⟩,⟨Z1249,Z4576,Z1249,Z1249⟩,⟨(R u108 Z2217 108),Z5437,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2949,Z6538,Z2949,Z2949⟩⟩,⟨⟨Z528,Z4023,Z528,Z528⟩,⟨Z1415,Z4799,Z1415,Z1415⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5548,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u108 Z3084 108),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z953,Z4298,Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4902,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),Z5701,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3351,(R (R Z7107 u24 24) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7556 u64 64),(R u1 Z36 1)⟩,⟨Z1148,Z4470,Z1148,Z1148⟩,⟨Z2049,Z5317,Z2049,Z2049⟩,⟨Z2831,Z6138,Z2831,Z2831⟩⟩,⟨⟨Z314,Z3830,(R Z7775 u64 64),Z314⟩,⟨(R u93 Z1293 93),Z4675,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2279 108),Z5459,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2999,(R Z6598 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z724,Z4040,Z724,Z724⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z4820,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u113 Z2510 113),Z5585,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u126 (R (R Z3208 u110 110) u125 125) 126),(R Z6872 u68 68),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩⟩,⟨⟨Z986,Z4341,Z986,Z986⟩,⟨Z1762,Z5215,Z1762,Z1762⟩,⟨Z2661,Z5742,Z2661,Z2661⟩,⟨Z3399,(R (R (R Z7227 u24 24) u74 74) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R Z7632 u64 64),(R u1 Z90 1)⟩,⟨Z1182,Z4515,Z1182,Z1182⟩,⟨(R u102 Z2068 102),Z5358,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2872,Z6378,Z2872,Z2872⟩⟩,⟨⟨(R u103 Z346 103),Z3868,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1332,Z4708,Z1332,Z1332⟩,⟨(R u45 Z2307 45),Z5498,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3029,(R Z6717 u68 68),Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4211,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),Z4843,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z5614,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3263 u125 125),(R Z6976 u24 24),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z1019,Z4370,Z1019,Z1019⟩,⟨Z1825,Z5235,Z1825,Z1825⟩,⟨(R u49 Z2693 49),Z5782,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3460,(R (R (R Z7342 u24 24) u64 64) u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3722,(R Z7674 u24 24),(R Z162 u12 12)⟩,⟨Z1232,Z4539,Z1232,Z1232⟩,⟨(R Z2157 u44 44),Z5411,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2888,(R Z6474 u24 24),Z2888,Z2888⟩⟩,⟨⟨(R u80 Z394 80),Z3990,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1374,Z4778,Z1374,Z1374⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5525,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3049,(R Z6798 u68 68),Z3049,Z3049⟩⟩,⟨⟨Z920,Z4244,Z920,Z920⟩,⟨(R u93 Z1593 93),Z4865,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),Z5657,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3315,(R Z7055 u75 75),Z3315,Z3315⟩⟩,⟨⟨(R u93 Z1077 93),Z4403,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1855 108),Z5258,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 Z2771 126),Z5859,(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3506,(R Z7375 u75 75),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R Z7516 u92 92),(R u65 Z23 65)⟩,⟨Z1133,Z4448,Z1133,Z1133⟩,⟨(R u103 Z2020 103),Z5300,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2816 103),(R (R Z6026 u64 64) u68 68),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u102 Z283 102),Z3794,(R (R Z7731 u64 64) u92 92),(R u102 Z283 102)⟩,⟨Z1253,Z4652,Z1253,Z1253⟩,⟨(R u108 Z2223 108),Z5442,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2968 u62 62),Z6559,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z534 u12 12),Z4027,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1422,Z4803,Z1422,Z1422⟩,⟨(R u49 Z2490 49),Z5568,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u108 Z3092 108),(R (R Z6833 u68 68) u92 92),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z959,Z4314,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5197,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2626,Z5711,Z2626,Z2626⟩,⟨Z3357,(R Z7116 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R Z7575 u24 24),(R u1 Z40 1)⟩,⟨Z1167,Z4476,Z1167,Z1167⟩,⟨(R (R Z2053 u38 38) u39 39),Z5326,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2840,(R Z6178 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z329,Z3840,Z7806,Z329⟩,⟨Z1309,Z4684,Z1309,Z1309⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5467,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3005,Z6622,Z3005,Z3005⟩⟩,⟨⟨(R u80 Z758 80),Z4048,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1487 93),Z4825,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),Z5594,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z6905 u24 24) u74 74),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z992,Z4350,Z992,Z992⟩,⟨Z1789,Z5219,Z1789,Z1789⟩,⟨Z2669,Z5747,Z2669,Z2669⟩,⟨Z3420,(R Z7311 u75 75),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R (R Z7637 u24 24) u92 92),(R u1 Z100 1)⟩,⟨Z1192,Z4527,Z1192,Z1192⟩,⟨Z2083,Z5368,Z2083,Z2083⟩,⟨Z2876,(R Z6402 u24 24),Z2876,Z2876⟩⟩,⟨⟨Z357,Z3882,Z357,Z357⟩,⟨(R Z1355 u92 92),Z4719,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2324 109),Z5503,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3034,(R Z6734 u68 68),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4227,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),Z4848,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2548,Z5637,Z2548,Z2548⟩,⟨(R u126 Z3294 126),(R Z6983 u92 92),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z1038 u68 68),Z4376,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1834,Z5242,Z1834,Z1834⟩,⟨(R (R Z2731 u101 101) u125 125),Z5839,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,⟨Z3465,(R Z7353 u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3737,(R Z7683 u24 24),(R Z166 u12 12)⟩,⟨Z1236,Z4543,Z1236,Z1236⟩,⟨(R u108 Z2164 108),Z5420,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2892,(R (R Z6490 u24 24) u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z408 1),Z3998,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1382 u31 31),Z4783,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2420 109),Z5529,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3056,(R (R Z6807 u68 68) u92 92),Z3056,Z3056⟩⟩,⟨⟨Z924,Z4256,Z924,Z924⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z4885,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u49 Z2586 49),Z5662,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3320,(R Z7059 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z1091,Z4410,Z1091,Z1091⟩,⟨(R Z1867 u68 68),Z5264,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u102 Z2776 102),(R Z5887 u74 74),(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3528,(R Z7489 u24 24),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42693 ok42693)
