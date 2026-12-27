import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s37464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513899808129212) (lf 1062958374717325348) (lf 57349)) (node (lf 4362330137) (lf 123157382692916) (lf 4362330137) (lf 4362330137)) (node (lf 9298023808193998979228) (lf 1130493675819008012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389402717) (lf 6493920521460625080328) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187370117) (lf 3277077) (lf 9445705840024416354352) (lf 110511187370117)) (node (lf 11745468587) (lf 123155503644696) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789254) (lf 1130522263658627092) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7852564517) (lf 9445705818034183798792) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801155093) (lf 3424599) (lf 8707908156658962727000) (lf 46732801155093)) (node (lf 1369155863667154990) (lf 139649520484396) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16040648847) (lf 108862792491046) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091565) (lf 7231916388498450808846) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 48929945346069) (lf 105563317338136) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651925158) (lf 9298239982621621616704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 138003206422616) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913395) (lf 6789140491931134230550) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409359877) (lf 70927023841377) (lf 9076590809066900946982) (lf 1409359877)) (node (lf 15369412773) (lf 131954281152576) (lf 15369412773) (lf 15369412773)) (node (lf 12819292335) (lf 1130533258238197772) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 6125057697579801018376) (lf 16980353181) (lf 16980353181))) (node (node (lf 9887652997285959254020) (lf 3211559) (lf 1062958376059502648) (lf 9887652997285959254020)) (node (lf 90673421238057828838834188) (lf 6420241643651337650206) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 1130500273559961622) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 8707529812508821061644) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108257235077) (lf 3342691) (lf 9445840982098098176110) (lf 117108257235077)) (node (lf 12282405043) (lf 7896125293534955274286) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1130511270421233712) (lf 16309215443) (lf 16309215443)) (node (lf 13503584177088541573166) (lf 8707836058382994440206) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 48932092846089) (lf 112160655638556) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526455) (lf 139652204838996) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348761) (lf 1130533263338471512) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664461525) (lf 9076626829067826954262) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221666949) (lf 141304224686273) (lf 8707908129171172032550) (lf 13221666949)) (node (lf 100617059360903) (lf 139652204838996) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728441) (lf 1130500273023090702) (lf 141300197728441) (lf 141300197728441)) (node (lf 1826975) (lf 9445480638052814864392) (lf 1826975) (lf 1826975))) (node (node (lf 918828892453707908) (lf 3359031) (lf 1071965576119566404) (lf 918828892453707908)) (node (lf 8707709976289488486564) (lf 105563719991326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772246155) (lf 1130538756467507222) (lf 15772246155) (lf 15772246155)) (node (lf 1621357445551800420) (lf 8707691942095406694412) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 47832447000599) (lf 3441009) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 109963242962996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 882806692436803640) (lf 134704470319301) (lf 134704470319301)) (node (lf 1974385) (lf 9445408587055846572052) (lf 1974385) (lf 1974385))) (node (node (lf 972878684850651272) (lf 131951999451166) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548443) (lf 1130485978969063432) (lf 1548443) (lf 1548443)) (node (lf 123709622493385) (lf 1130534364192292972) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310421687) (lf 9445777883324803252246) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 8781532981377116962864) (lf 13355835527)) (node (lf 15637815461) (lf 6715398552731947221016) (lf 15637815461) (lf 15637815461)) (node (lf 11953940565911115702276) (lf 1153059502846640142) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1594336947366314084) (lf 7969876220142187741192) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 11745353871) (lf 3547567) (lf 1071975471858434136) (lf 11745353871)) (node (lf 131403384971407) (lf 9297969755648862617644) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 1130531060825522212) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 9076861010750892507148) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 3473789) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772698647) (lf 9298059833138968330294) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 138001998446660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194349) (lf 1044943975134068756) (lf 16175194349) (lf 16175194349))) (node (node (lf 8117414155484147122316) (lf 98967723868206) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 1130531058946473992) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 1153056754939986038) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 8781442902787499622436) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 155655) (lf 115457138711704186634747998) (lf 8707836070477622345764) (lf 155655)) (node (lf 6509797401) (lf 139650057355316) (lf 6509797401) (lf 6509797401)) (node (lf 4362592287) (lf 1130500272888872972) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 8707529810309797806088) (lf 8389369933) (lf 8389369933))) (node (node (lf 1138699) (lf 3490077) (lf 9445804919216218685488) (lf 1138699)) (node (lf 15772016811) (lf 6346391615862070296604) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 1130533258775068692) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 9003074032256896827400) (lf 15638241477) (lf 15638241477))) (node (node (lf 83418980840616371656237074) (lf 3359067) (lf 9445795934007196483672) (lf 83418980840616371656237074)) (node (lf 132503030849709) (lf 98967723868206) (lf 132503030849709) (lf 132503030849709)) (node (lf 1974477) (lf 1130531060959739942) (lf 1974477) (lf 1974477)) (node (lf 139104127393965) (lf 9445561706144642564110) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 31337759301641) (lf 117657945423896) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 117661166649416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 138004548599916) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 891803995751104534) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630618117) (lf 70927023611969) (lf 891820489499508774) (lf 4630618117)) (node (lf 1026919682631049348) (lf 112163608428616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17114325167) (lf 1107970729880502284) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 891802895299936264) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293049483) (lf 3326247) (lf 8707836081472738623544) (lf 95118293049483)) (node (lf 95119232770189) (lf 8264916051025648255006) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 108862054252566) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 891802895568371724) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136348821) (lf 3260777) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308953267) (lf 8265105211006091182126) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 1130522265537675312) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 8707908115977032499214) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 101715094462601) (lf 1277980) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 138554572243056) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 1108004263508508699) (lf 48933972287513) (lf 48933972287513)) (node (lf 1135041812513980628) (lf 8707745990788493377558) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1006706695) (lf 1157564759124345024) (lf 9445795906519405789222) (lf 1006706695)) (node (lf 11879637157) (lf 138554572243056) (lf 11879637157) (lf 11879637157)) (node (lf 9445602264933595545776) (lf 108862054187022) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12987084341976450695256) (lf 8560081958509419560968) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 9961448981879698046982) (lf 3211577) (lf 8707836088069808390212) (lf 9961448981879698046982)) (node (lf 8707709976289488437388) (lf 117658348077086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249052438445024641036) (lf 1130494776941264932) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1621357445551784008) (lf 9076680866765797359628) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 84023517438318590189256710) (lf 3277173) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 116560312827956) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007239381) (lf 972878684984377400) (lf 134705007239381) (lf 134705007239381)) (node (lf 70926084202601) (lf 891809493175107604) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1286299) (lf 95669054717996) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 1130494775062216712) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638600) (lf 1108015261108060268) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310192311) (lf 9445804904922567524374) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 7305658333200028598407) (lf 3211529) (lf 972886382975057968) (lf 7305658333200028598407)) (node (lf 12416589961) (lf 7379508360984463310872) (lf 12416589961) (lf 12416589961)) (node (lf 125908377182341) (lf 1130493676355878932) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 9076680864566774104072) (lf 1925351) (lf 1925351))) (node (node (lf 82814444134824463330082835) (lf 3293509) (lf 1062977068696698984) (lf 82814444134824463330082835)) (node (lf 8781505959783715651750) (lf 8855301941074556616748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1958091) (lf 1071946881670430756) (lf 1958091) (lf 1958091)) (node (lf 68727060930605) (lf 8781325797102559870990) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118208171532423) (lf 3383707) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 131953610063926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12617996333166656897046) (lf 1130531062973005892) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16175194289) (lf 1153030366191157268) (lf 16175194289) (lf 16175194289))) (node (node (lf 34636696838159) (lf 112161863598126) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107757) (lf 1130534357481406472) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 6789032397843495747592) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672658419804) (lf 891813892295426084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1138821) (lf 141304358953199) (lf 9076861023945032040484) (lf 1138821)) (node (lf 1315079681447600132) (lf 131953610063926) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8523341879) (lf 1130511268005314572) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 6493929528659879837704) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 3490079) (lf 891820490707468344) (lf 11476770955)) (node (lf 24741897609229) (lf 7527046286976412385308) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502125765) (lf 1130537656821645332) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 9445804897225986129928) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190675) (lf 3375457) (lf 9003074085033454960744) (lf 99516071190675)) (node (lf 12953460909) (lf 7896026214343152943150) (lf 12953460909) (lf 12953460909)) (node (lf 15101173961) (lf 1130534359494672422) (lf 15101173961) (lf 15101173961)) (node (lf 9298240007368015970476) (lf 9076680867865308987406) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825410069) (lf 138548666662936) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 9298113888429124780108) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076770979996205891734) (lf 138005085470836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 891809493309325334) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9463472261) (lf 70926084087873) (lf 9445615762534310641702) (lf 9463472261)) (node (lf 1324114368627269638) (lf 123158993305676) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 4362543153) (lf 698139315632504846) (lf 4362543153) (lf 4362543153)) (node (lf 15101321431) (lf 9445471630853560107016) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479093893) (lf 3506477) (lf 9003074058645175894072) (lf 112710479093893)) (node (lf 97318390243469) (lf 7527055295275178770462) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270217) (lf 1044920335768289302) (lf 14564270217) (lf 14564270217)) (node (lf 16577847527) (lf 7969741114352389636108) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822230220957885309074) (lf 3244397) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638579237) (lf 138550143057966) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 1130533260654116912) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718443) (lf 9445795893325266255886) (lf 17114718443) (lf 17114718443))) (node (node (lf 119307280490633) (lf 95668115193886) (lf 119307280490633) (lf 119307280490633)) (node (lf 499763) (lf 129752774959212) (lf 499763) (lf 499763)) (node (lf 12691792317210438467608) (lf 1062977065811017832) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9298262528114529304756) (lf 1044943975268286486) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2617368583) (lf 1157563658807279808) (lf 7969822198936891752496) (lf 2617368583)) (node (lf 12416589991) (lf 139654889193596) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620096901296) (lf 1044920335231418382) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17248821469) (lf 9076590792574226530312) (lf 17248821469) (lf 17248821469))) (node (node (lf 1215997190170861574) (lf 3391803) (lf 9003074065242245660740) (lf 1215997190170861574)) (node (lf 61026184060943) (lf 6641611587432091074604) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980293) (lf 1130504672546062372) (lf 13758980293) (lf 13758980293)) (node (lf 16175145161) (lf 1107994369380499468) (lf 16175145161) (lf 16175145161))) (node (node (lf 100615582834835) (lf 3342711) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322458773) (lf 139650057355316) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 1062950677531951160) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695729) (lf 891813891221684244) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1286173) (lf 109962706092076) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 1130504670667014152) (lf 2056371) (lf 2056371)) (node (lf 1008925627771322520) (lf 1099009161364930670) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1144050111280234678) (lf 7231871364596804927524) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1188989884648439812) (lf 3326217) (lf 1098987172541661232) (lf 1188989884648439812)) (node (lf 828759099600830600) (lf 7822284261949826400280) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026937276696404100) (lf 1130500273425743892) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1876069) (lf 1062958372838277128) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3440973) (lf 1153049061244272744) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 112161729380396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1630351) (lf 1130538757407031332) (lf 1630351) (lf 1630351)) (node (lf 110016382146554406048989228) (lf 7231862345302922264590) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551489900690) (lf 3506559) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 109964048269376) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 1130534361507938372) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419347121) (lf 9076770943156391444500) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 855771350710796430) (lf 1425454) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559197) (lf 1130538755527983112) (lf 12953559197) (lf 12953559197)) (node (lf 2056403) (lf 6493893499862860808200) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 891820489365291044) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204363) (lf 9445881521099197104318) (lf 6789194543922755797030) (lf 1204363)) (node (lf 12148121765) (lf 109964048269376) (lf 12148121765) (lf 12148121765)) (node (lf 12953575607) (lf 1130522263121756172) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 8707538817509052563464) (lf 16980353237) (lf 16980353237))) (node (node (lf 7453250302387237781643) (lf 3260709) (lf 9076680890955053170744) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 98966515908636) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012103) (lf 1130493676490096662) (lf 15638012103) (lf 15638012103)) (node (lf 9003074085041038983332) (lf 8559928838321111941132) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86321931657349) (lf 3514795) (lf 9445804952201567518828) (lf 86321931657349)) (node (lf 1080969475564880044) (lf 8855301942174068244526) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839167571) (lf 1153059504457252902) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 1062958373240930318) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48932092846101) (lf 95667980976156) (lf 48932092846101) (lf 48932092846101)) (node (lf 1405158271937314840) (lf 117661971955796) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 53332287348821) (lf 140754334302336) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724904574675183108148) (lf 891813891355901974) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10000375941) (lf 141304358904033) (lf 1153030367399116838) (lf 10000375941)) (node (lf 11745419399) (lf 139651667968076) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268288241712) (lf 1130493675953225742) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1827031) (lf 7969741112153366380552) (lf 1827031) (lf 1827031))) (node (node (lf 918820095354028164) (lf 3244337) (lf 9445831945212029468728) (lf 918820095354028164)) (node (lf 130304007577741) (lf 7527091324072197799966) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679563) (lf 1071941933532561430) (lf 1679563) (lf 1679563)) (node (lf 16577781927) (lf 7969786150348663422988) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 1130537658700693552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773452463) (lf 6789077440436839301140) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972861642219094152) (lf 109961766567966) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558540946620442) (lf 1130481580922486792) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441764505) (lf 1130537662458789992) (lf 119311441764505) (lf 119311441764505)) (node (lf 69826975031351) (lf 9076770944255903072278) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 891820490170597424) (lf 11208302727)) (node (lf 15637880999) (lf 7379400274593406222360) (lf 15637880999) (lf 15637880999)) (node (lf 11953940565911115726917) (lf 1071941932995690510) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 876645) (lf 8707691939896383438856) (lf 876645) (lf 876645))) (node (node (lf 11745222795) (lf 3350935) (lf 9445831951809099235396) (lf 11745222795)) (node (lf 97318524510351) (lf 7527082324569524437036) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832738501) (lf 138001998184484) (lf 14832738501) (lf 14832738501)) (node (lf 15906726091) (lf 8707908114877520871436) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171548823) (lf 3375485) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 105565330604086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 1130538758749208632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577380161132323242032) (lf 891820488291549204) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 846763051944411276) (lf 131952938975276) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 138001997955080) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 680011) (lf 1153052356893474926) (lf 680011) (lf 680011)) (node (lf 1024123) (lf 891809494248849444) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10268778631) (lf 3162383) (lf 8707836077074692112432) (lf 10268778631)) (node (lf 1044936280432230536) (lf 109961363914776) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 118210990497927) (lf 1130511268542185492) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 1153030365385850888) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3391829) (lf 1153051260267528300) (lf 1220629)) (node (lf 62126769446959) (lf 123156845821996) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040681671) (lf 1130500274633703462) (lf 16040681671) (lf 16040681671)) (node (lf 139104127639725) (lf 7231871352502177021966) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 135801968418967) (lf 116561118134336) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 1130538759554515012) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175145137) (lf 9076861015148939018260) (lf 16175145137) (lf 16175145137))) (node (node (lf 8191210140077751713934) (lf 105565196386356) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 698139315498287116) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 8707502788712033533960) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653501) (lf 9076680879959936892964) (lf 141304224653501) (lf 141304224653501)))))) (node (node (node (node (node (lf 90117) (lf 9335178535360133824700) (lf 1098987171736354852) (lf 90117)) (node (lf 6509813785) (lf 131953475846196) (lf 6509813785) (lf 6509813785)) (node (lf 1564735) (lf 747682759690207244) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 6789068426640514777096) (lf 6510321693) (lf 6510321693))) (node (node (lf 13490004101) (lf 3162391) (lf 9003074054247129382960) (lf 13490004101)) (node (lf 11611234443) (lf 131951596797976) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 1044920335634071572) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 8707908112678497615880) (lf 6778560549) (lf 6778560549))) (node (node (lf 29139004465157) (lf 3490135) (lf 8781713147352444665944) (lf 29139004465157)) (node (lf 1369155863667154988) (lf 7527082325669036064814) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1071978770662473870) (lf 138001998200870) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127590605) (lf 891809492772454414) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1677910025) (lf 109961363914776) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651925142) (lf 138551351017536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 127556637646952) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 7969732112650693017622) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483101701) (lf 70927023841345) (lf 9445525690541763067942) (lf 2483101701)) (node (lf 15369281669) (lf 1572928) (lf 15369281669) (lf 15369281669)) (node (lf 12819292319) (lf 1071941932861472780) (lf 12819292319) (lf 12819292319)) (node (lf 9298167940976408625308) (lf 6493992579054663139336) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 9887797112474035109892) (lf 3227943) (lf 1098987173078532152) (lf 9887797112474035109892)) (node (lf 97318390292645) (lf 6641602572536254922782) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 1130504671606538262) (lf 14564270277) (lf 14564270277)) (node (lf 7986864231) (lf 8707538819708075819020) (lf 7986864231) (lf 7986864231))) (node (node (lf 117110136316053) (lf 3178857) (lf 9445840985396633059444) (lf 117110136316053)) (node (lf 12148170899) (lf 112161863598126) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 108863463579696) (lf 14430134419) (lf 14430134419)) (node (lf 13503584177088541540398) (lf 8781623034677966864398) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 84122774184073) (lf 116558702215196) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 131956428636256) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106505241) (lf 1071975468972752984) (lf 48934106505241) (lf 48934106505241)) (node (lf 139104664461493) (lf 9445561710542689075222) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221798021) (lf 141304224555201) (lf 8781713119864653971494) (lf 13221798021)) (node (lf 127005875364007) (lf 1753174) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728433) (lf 1130504671069667342) (lf 141300197728433) (lf 141300197728433)) (node (lf 17114587295) (lf 7231916385199915925512) (lf 17114587295) (lf 17114587295))) (node (node (lf 1171471) (lf 3408183) (lf 1098987173883838532) (lf 1171471)) (node (lf 8707655931444491223180) (lf 112160789856286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1153006726825377814) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 891820487754678284) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 30238650327059) (lf 3457393) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593222676) (lf 8855355988668131672116) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117112149942421) (lf 1130511270958104632) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 6493992585651732906004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 1294366) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 738675560167014408) (lf 2056381) (lf 2056381)) (node (lf 123709622493337) (lf 1099008061853302892) (lf 123709622493337) (lf 123709622493337)) (node (lf 135805995245751) (lf 9076861016248450646038) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 9002893910262034235440) (lf 11208417415)) (node (lf 12416491657) (lf 7084333434206809341976) (lf 12416491657) (lf 12416491657)) (node (lf 117111478853765) (lf 698140415546802196) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 8707745983091911983112) (lf 1892581) (lf 1892581))) (node (node (lf 783713206178758790) (lf 3178821) (lf 1098997069622706264) (lf 783713206178758790)) (node (lf 105015105872015) (lf 7084369473998944649260) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 1062939679260966939) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 9445795892225754628108) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118208171532435) (lf 3506557) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508519) (lf 8855401025763917086774) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 972885282054144068) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303419363561) (lf 1062958373643583508) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302559) (lf 100067235512366) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 1062934733338279944) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1153059509825962102) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 9002803831672416895012) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 155659) (lf 115457138711704186634616894) (lf 8781623046772594769956) (lf 155659)) (node (lf 6510092317) (lf 105565330604086) (lf 6510092317) (lf 6510092317)) (node (lf 8523358271) (lf 828747552983023628) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 9076464691784659927048) (lf 6241755165) (lf 6241755165))) (node (node (lf 1006739467) (lf 3522845) (lf 9076897059339120836656) (lf 1006739467)) (node (lf 15771984011) (lf 86871887822876) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745161) (lf 1071941933398343700) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 9076861008551869251592) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980840614172431630340) (lf 3490139) (lf 9445804941206451241048) (lf 83418980840614172431630340)) (node (lf 12953460911) (lf 7084369475098456277038) (lf 12953460911) (lf 12953460911)) (node (lf 1843401) (lf 1062940781927301158) (lf 1843401) (lf 1843401)) (node (lf 9298240007368016167116) (lf 891820487888896014) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 48929945346057) (lf 123155503644696) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515577) (lf 131954818023496) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 130855172530286) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 9076545764274534137878) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483200005) (lf 70926889525345) (lf 7969876236634862157862) (lf 2483200005)) (node (lf 1368103) (lf 117661166649416) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 1130538755796418572) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 7969732104954111623176) (lf 8523604055) (lf 8523604055))) (node (node (lf 112710479093899) (lf 3375405) (lf 8781623057767711047736) (lf 112710479093899)) (node (lf 130303739125925) (lf 8855211861385427648542) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 138001998069782) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 7969732107153134878732) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283269) (lf 3309929) (lf 117110136283269) (lf 117110136283269)) (node (lf 16308920467) (lf 117659421818926) (lf 16308920467) (lf 16308920467)) (node (lf 48933972369477) (lf 1044931880975925296) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114734831) (lf 8781713106670514438158) (lf 17114734831) (lf 17114734831))) (node (node (lf 119307280507017) (lf 138548935098396) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 139654083887216) (lf 12416622745) (lf 12416622745)) (node (lf 53332287234073) (lf 1108004263844298840) (lf 53332287234073) (lf 53332287234073)) (node (lf 1135041812513980596) (lf 9076680872263355498518) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1543577607) (lf 1157564759124213952) (lf 9445804913718660546598) (lf 1543577607)) (node (lf 12416508069) (lf 139654083887216) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231151800) (lf 138001998004238) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321433) (lf 8707655911099364409352) (lf 15101321433) (lf 15101321433))) (node (node (lf 1215988393071165446) (lf 3277113) (lf 9076770969544670511172) (lf 1215988393071165446)) (node (lf 1433647) (lf 131951999451166) (lf 1433647) (lf 1433647)) (node (lf 12249124496039062568972) (lf 792723704772952100) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175145191) (lf 972886380559138828) (lf 16175145191) (lf 16175145191))) (node (node (lf 84023517546404981246148614) (lf 3162487) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 131953475846196) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 1130522266074546232) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856913457) (lf 8707655917696434176020) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302683) (lf 98967589650476) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 792718755695558664) (lf 2056383) (lf 2056383)) (node (lf 1008925627905638552) (lf 1108015258960576620) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 135805189939383) (lf 9076897045045469675542) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1122313) (lf 3227913) (lf 1044943977013116976) (lf 1122313)) (node (lf 15637881009) (lf 98966247473176) (lf 15637881009) (lf 15637881009)) (node (lf 1026937276964864197) (lf 747682760227078164) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1990887) (lf 9445615746041636225032) (lf 1990887) (lf 1990887))) (node (node (lf 10134659219) (lf 3342661) (lf 1071984267951456360) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 7527172396562072010796) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663119) (lf 1130534359360454692) (lf 1663119) (lf 1663119)) (node (lf 62129722466349) (lf 9445408583757311688718) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782210711) (lf 3408255) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730988573316399126) (lf 9372026953419035902006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 1062957274601717828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347177) (lf 8560262109091584475156) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 52228882882575) (lf 116559910174766) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107741) (lf 1098963530357309448) (lf 8389107741) (lf 8389107741)) (node (lf 2056415) (lf 8707493781512778776584) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672658419772) (lf 7969822192339821985828) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1204357) (lf 141304358887615) (lf 9445795905419894161444) (lf 1204357)) (node (lf 1315106070263595045) (lf 1490998) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 4228243487) (lf 108862054170636) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 6789077433839769534472) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624254603) (lf 3178789) (lf 7969876246530466807864) (lf 13624254603)) (node (lf 26941055082509) (lf 8264916049926136627228) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 1130538756333289492) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 9445831918823750402056) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235091) (lf 3408225) (lf 9076861061328427384936) (lf 117108257235091)) (node (lf 16174686381) (lf 8855256906177794457646) (lf 16174686381) (lf 16174686381)) (node (lf 16175079629) (lf 1130537658029604902) (lf 16175079629) (lf 16175079629)) (node (lf 9298226494919463764140) (lf 9445615749340171108366) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5972893717) (lf 139648178307096) (lf 5972893717) (lf 5972893717)) (node (lf 35737953542169) (lf 131955086458956) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 135253219041398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 64329148440629) (lf 7969786155846221561878) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 10000343173) (lf 141304359002353) (lf 972886382303969318) (lf 10000343173)) (node (lf 1324114369164140550) (lf 131955086458956) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 70922862534705) (lf 698140415144149006) (lf 70922862534705) (lf 70922862534705)) (node (lf 1843423) (lf 6494001586253917896712) (lf 1843423) (lf 1843423))) (node (node (lf 112711552835717) (lf 3457327) (lf 9076861034940148318264) (lf 112711552835717)) (node (lf 130304007577765) (lf 8855220868584682405918) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906121) (lf 1130531059885998102) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 8560036924712169029644) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230218758660702340) (lf 3309933) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864371) (lf 139649654702126) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 1071953478740197424) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 9445804900524521013262) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119309428007061) (lf 98966650126366) (lf 119309428007061) (lf 119309428007061)) (node (lf 516147) (lf 698134917183275016) (lf 516147) (lf 516147)) (node (lf 12691792317210304249880) (lf 1130533264412213352) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1135041811574325428) (lf 1107994370051588118) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2617434119) (lf 3162371) (lf 8707691961886615994416) (lf 2617434119)) (node (lf 11879637129) (lf 5829873772398985314328) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 1130531059349127182) (lf 1613893) (lf 1613893)) (node (lf 17248821465) (lf 9445525674049088651272) (lf 17248821465) (lf 17248821465))) (node (node (lf 9961448981879698046982) (lf 3473723) (lf 9076861041537218084932) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 7527055302971760164908) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480331) (lf 882795697320525860) (lf 15906480331) (lf 15906480331)) (node (lf 1080992019110461640) (lf 1153030365654286348) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 7379562420672666271798) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206597) (lf 1130533261190987832) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926084186161) (lf 7969822183543728963604) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1946329101) (lf 112161729380396) (lf 1946329101) (lf 1946329101)) (node (lf 1400987) (lf 882790748243132424) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 1130537662861443182) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 9445480653445977653284) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 9740205143286557491204) (lf 3178765) (lf 1107994371796418608) (lf 9740205143286557491204)) (node (lf 1044936280432230564) (lf 7896071238244798824472) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1026937276964839556) (lf 828747553519894548) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315726437) (lf 1071965572093034504) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161207443) (lf 3457357) (lf 1071986466974711916) (lf 14161207443)) (node (lf 1450033) (lf 9298077842039919706156) (lf 1450033) (lf 1450033)) (node (lf 1958111) (lf 1153011674963247140) (lf 1958111) (lf 1958111)) (node (lf 139104396091627) (lf 7969732108252646506510) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7896026202252887867526) (lf 3539327) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 112163071557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 1098986071620747332) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175177905) (lf 9445705824631253565460) (lf 16175177905) (lf 16175177905))) (node (node (lf 999886538786652302) (lf 138550143057966) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980123837) (lf 1153006725885853704) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 7231763262812585050120) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 7969876235535350530084) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 80273610948740) (lf 9408965512754617893054) (lf 7231916401692590342182) (lf 80273610948740)) (node (lf 11611185285) (lf 112163071557696) (lf 11611185285) (lf 11611185285)) (node (lf 12953575599) (lf 1044920335097200652) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 8781325793804024987656) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3309861) (lf 9445615772429915291704) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 105563585773596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512009) (lf 747682760361295894) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 8707502790911056789516) (lf 1892455) (lf 1892455))) (node (node (lf 99516339658901) (lf 3162467) (lf 9076897092324469669996) (lf 99516339658901)) (node (lf 1466419) (lf 7822320302841473335342) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 828759098861748272) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 1098987170259959822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410057) (lf 98966515908636) (lf 3825410057) (lf 3825410057)) (node (lf 106115288719541) (lf 123159530176596) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603593) (lf 1044953871208480856) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724936101521842143284) (lf 7969822184643240591382) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 11074117765) (lf 141304358904001) (lf 8707836071577133973542) (lf 11074117765)) (node (lf 15503581351) (lf 131955623329876) (lf 15503581351) (lf 15503581351)) (node (lf 106115691389105) (lf 747682759824424974) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587351) (lf 8707610875103090622472) (lf 17114587351) (lf 17114587351))) (node (node (lf 918828891447050372) (lf 3391797) (lf 972886384317235268) (lf 918828891447050372)) (node (lf 130304812884133) (lf 8855256897381701435422) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 1130534358420930582) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 7231952416195958210572) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830433718291) (lf 3342703) (lf 47830433718291) (lf 47830433718291)) (node (lf 64325255864357) (lf 9371765743541136310324) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530437) (lf 1107982275759226928) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040911023) (lf 891795199523733524) (lf 16040911023) (lf 16040911023))) (node (node (lf 972878684850667668) (lf 112160789856286) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564861) (lf 698139315229851656) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 1130538761970434152) (lf 123709622509769) (lf 123709622509769)) (node (lf 13798732086116386390070) (lf 9445705825730765193238) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 13355786375) (lf 3293443) (lf 7969876242132420296752) (lf 13355786375)) (node (lf 15637733513) (lf 6346391613663047041048) (lf 15637733513) (lf 15637733513)) (node (lf 11953868503918762827780) (lf 1130534357884059662) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 942181) (lf 8781478916191355863048) (lf 942181) (lf 942181))) (node (node (lf 96217938911367) (lf 3408193) (lf 9445840959008353992772) (lf 96217938911367)) (node (lf 105015240155303) (lf 7822230229749414133804) (lf 105015240155303) (lf 105015240155303)) (node (lf 15906480325) (lf 972867689868099620) (lf 15906480325) (lf 15906480325)) (node (lf 15906726059) (lf 8781695091172493295628) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615582834823) (lf 3391869) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857884217955877012) (lf 7896107283534492270646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 1153022670079524920) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577380161132188991536) (lf 8707745989688981749780) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 990878240020267148) (lf 1409068) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548349) (lf 972862740790706184) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 1153059509289091182) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 7969786163542802956324) (lf 1040507) (lf 1040507)))) (node (node (node (lf 110511187370119) (lf 3244303) (lf 8781623053369664536624) (lf 110511187370119)) (node (lf 1044936280432214152) (lf 116558433779736) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15503909063) (lf 108862054236180) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 8707836055084459556872) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004465171) (lf 3424597) (lf 1153052359779156078) (lf 29139004465171)) (node (lf 62126769446957) (lf 131952938975276) (lf 62126769446957) (lf 62126769446957)) (node (lf 13624729743) (lf 1130504672680280102) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091621) (lf 7969741115451901263886) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1677910037) (lf 95667712540696) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322663) (lf 117660629778496) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 1153029267149291588) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248952497) (lf 9076897043945958047764) (lf 17248952497) (lf 17248952497))) (node (node (lf 2080612377) (lf 109963242962996) (lf 2080612377) (lf 2080612377)) (node (lf 12684992669) (lf 1130484879725854732) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 8781289765007005958152) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 9445615761434799013924) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 1107994370991112228) (lf 155653)) (node (lf 6510092319) (lf 1474612) (lf 6510092319) (lf 6510092319)) (node (lf 4362592311) (lf 1130494775330652172) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 891794099206782984) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490135177) (lf 3277079) (lf 9076861030542101807152) (lf 13490135177)) (node (lf 15772000427) (lf 138548666662936) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745221) (lf 1130531059751780372) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 9076842994153359736840) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801187861) (lf 3211609) (lf 9003074076237361938520) (lf 46732801187861)) (node (lf 11879702701) (lf 7822230230848925761582) (lf 11879702701) (lf 11879702701)) (node (lf 1679561) (lf 1130522264866586662) (lf 1679561) (lf 1679561)) (node (lf 139104127590573) (lf 7969786151448175050766) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825410071) (lf 112160387203096) (lf 3825410071) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 139650862661696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 138004280164456) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662547) (lf 6494001593950499291158) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630585349) (lf 70927023743073) (lf 7969822193439333613606) (lf 4630585349)) (node (lf 99517413499013) (lf 138551351017536) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 1130534357749841932) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 6789140484234552836104) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797121270128132100) (lf 3260711) (lf 1107994372333289528) (lf 9887797121270128132100)) (node (lf 97318390292621) (lf 6715389548831227346974) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 882790749182656534) (lf 15638012101) (lf 15638012101)) (node (lf 7449927719) (lf 6493992581253686394892) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339626117) (lf 3211625) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308936883) (lf 8855392014166615818286) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 138001998282800) (lf 16309182611) (lf 16309182611)) (node (lf 13503584176538450182190) (lf 9076770939857856561166) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 101715094462613) (lf 123155772080156) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 138553498501216) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332425) (lf 1130534362850115672) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664330421) (lf 891820488425766934) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 7231862348606289805445) (lf 141303419248833) (lf 9003074048749571244070) (lf 7231862348606289805445)) (node (lf 127005338427527) (lf 1835104) (lf 127005338427527) (lf 127005338427527)) (node (lf 141300197695665) (lf 882790748645785614) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 891809492369801224) (lf 1843297) (lf 1843297))) (node (node (lf 25840603750411) (lf 3424567) (lf 1107994373138595908) (lf 25840603750411)) (node (lf 8707709976289488486540) (lf 8855392005370522796062) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 1153059503383511062) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621353597059760200) (lf 8707745985290935238668) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 47832447049751) (lf 3482023) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 112162266251316) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319253) (lf 108864000450616) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926084202605) (lf 7969741118750436147220) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 237595) (lf 138549069316126) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 1130493675550572552) (lf 1564851) (lf 1564851)) (node (lf 119311307448473) (lf 1130537662727225452) (lf 119311307448473) (lf 119311307448473)) (node (lf 140204310323415) (lf 9445795897723312766998) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 9076680886557006659632) (lf 13355901063)) (node (lf 15637880997) (lf 95667712540696) (lf 15637880997) (lf 15637880997)) (node (lf 125908377247941) (lf 1130485979774369812) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 8781532959386884407304) (lf 1925349) (lf 1925349))) (node (node (lf 1204243) (lf 3195205) (lf 1108004268877463640) (lf 1204243)) (node (lf 131403384938639) (lf 8855256905078282829868) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1062939682415673380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478765) (lf 6124994650483552600078) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508503) (lf 117659958689846) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1130522266879852612) (lf 1761367) (lf 1761367)) (node (lf 16175194345) (lf 1098987170662613012) (lf 16175194345) (lf 16175194345))) (node (node (lf 2080563215) (lf 105564793733166) (lf 2080563215) (lf 2080563215)) (node (lf 8389107765) (lf 1130533257969762312) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 5460866824533992112136) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 9076590807967389319204) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1161938600137375748) (lf 115457138711704186097745982) (lf 9076770951952484466724) (lf 1161938600137375748)) (node (lf 6510092313) (lf 109963377180726) (lf 6510092313) (lf 6510092313)) (node (lf 4228309039) (lf 1130504670935449612) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 9445399573259522048008) (lf 8389369885) (lf 8389369885))) (node (node (lf 2885804043) (lf 3359007) (lf 9445831940813982957616) (lf 2885804043)) (node (lf 1053937981860438154) (lf 6420241642551826022428) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1477237858288345156) (lf 1130534358286712852) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 16443613413) (lf 9445795890026731372552) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840616371656237060) (lf 3539291) (lf 9076897081329353392216) (lf 83418980840616371656237060)) (node (lf 16174686383) (lf 7379517380278345973806) (lf 16174686383) (lf 16174686383)) (node (lf 1974473) (lf 1130533259983028262) (lf 1974473) (lf 1974473)) (node (lf 9298240007368016167084) (lf 8707745986390446866446) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 48932092846103) (lf 131951596797976) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558581) (lf 8855392030659290234956) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 138004682817646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 6789194535126662774806) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630683653) (lf 70926889525313) (lf 8707745999584586399782) (lf 4630683653)) (node (lf 1324087980348203014) (lf 1638472) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 9371810785588483047582) (lf 1153006726154289164) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6376054815) (lf 8707601867903835865096) (lf 6376054815) (lf 6376054815))) (node (node (lf 112711552835723) (lf 3391789) (lf 9076770962947600744504) (lf 112711552835723)) (node (lf 130303739125901) (lf 94568603549726) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 972862741730230294) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 8707601870102859120652) (lf 15638257863) (lf 15638257863))) (node (node (lf 6641530511650192507012) (lf 3342697) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1089971177462849682) (lf 123156980039726) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327403610181) (lf 1130531061630828592) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735727) (lf 9003074035555431710734) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119309428007063) (lf 139648446742556) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953526425) (lf 139654889193596) (lf 12953526425) (lf 12953526425)) (node (lf 12691792317210438565912) (lf 1130538760896692312) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1135041812513849524) (lf 9445615753738217619478) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 2617319431) (lf 9482770506746634698944) (lf 9445831935316424818726) (lf 2617319431)) (node (lf 11208532105) (lf 2064508) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620231151792) (lf 972862741193359374) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17248821471) (lf 8781442887394336833544) (lf 17248821471) (lf 17248821471))) (node (node (lf 1215997189164187654) (lf 3309881) (lf 8707908145663846449220) (lf 1215997189164187654)) (node (lf 26941189316623) (lf 138549069316126) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153036) (lf 1130500274499485732) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175145189) (lf 1044943974597197836) (lf 16175145189) (lf 16175145189))) (node (node (lf 84023517546408279848181766) (lf 3252619) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025301) (lf 9298239976024551850036) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771141) (lf 1044936279022436408) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084202545) (lf 9002803822876323872788) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1269907) (lf 100067101294636) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 1130500272620437512) (lf 1466539) (lf 1466539)) (node (lf 977398781112287384) (lf 1130538762238869612) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1144050111280365782) (lf 9445840933719586553878) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 40133852209159) (lf 3260681) (lf 1062958375522631728) (lf 40133852209159)) (node (lf 15637815433) (lf 7896026202248525037592) (lf 15637815433) (lf 15637815433)) (node (lf 954875284611965060) (lf 1130494775867523092) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990891) (lf 972886380290703368) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3424585) (lf 1099005865715728488) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 7822320301741961707564) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1827015) (lf 1098968479434702884) (lf 1827015) (lf 1827015)) (node (lf 68726792233005) (lf 6125057700878335901710) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6715326495144419672198) (lf 3441023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672278) (lf 1130533261996294212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175177961) (lf 8707836061681529323540) (lf 16175177961) (lf 16175177961))) (node (node (lf 86441664369572064459407374) (lf 117659421818926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 1130537656016338952) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 6051171642093026263048) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672658288700) (lf 8707691955289546227748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1138823) (lf 9445881521099734106334) (lf 9445804912619148918820) (lf 1138823)) (node (lf 1315106069726666756) (lf 138550679928886) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 8523341871) (lf 138001997987852) (lf 8523341871) (lf 8523341871)) (node (lf 15101304989) (lf 891795198718427144) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476787339) (lf 3195173) (lf 8707746009480191049784) (lf 11476787339)) (node (lf 59926672416805) (lf 94568469331996) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 1153059503249293332) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 7231763265011608305676) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516339626131) (lf 3440993) (lf 9003083094431732973676) (lf 99516339626131)) (node (lf 132504104607917) (lf 100067235512366) (lf 132504104607917) (lf 132504104607917)) (node (lf 131956429390024) (lf 1130538757541249062) (lf 131956429390024) (lf 131956429390024)) (node (lf 9298240007367613317292) (lf 972886380693356558) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 31337759285257) (lf 86871887822876) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405154423445291032) (lf 138552156323916) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 9076798001593970114710) (lf 138005219688566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 9076590800270807924758) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074084997) (lf 141304359002337) (lf 1062958374851543078) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 1671244) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8657575993) (lf 1130485979371716622) (lf 8657575993) (lf 8657575993)) (node (lf 17114603743) (lf 7231871349203642138632) (lf 17114603743) (lf 17114603743))) (node (node (lf 112711552966797) (lf 3178801) (lf 9445795916415010439224) (lf 112711552966797)) (node (lf 103915728511117) (lf 98966650126366) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262138234951729288) (lf 1062934734277804054) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 6789194529629104635916) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230220957683957892) (lf 3162479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140480991253) (lf 7896026217641687826484) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 1130534360165761072) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040943791) (lf 9445831922122285285390) (lf 16040943791) (lf 16040943791))) (node (node (lf 119309428007049) (lf 100066161770526) (lf 119309428007049) (lf 119309428007049)) (node (lf 516139) (lf 1130480481410842632) (lf 516139) (lf 516139)) (node (lf 123709622509781) (lf 1071984265065775208) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023543) (lf 1153030366325374998) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9076626843361478115376) (lf 9597689991)) (node (lf 15637815463) (lf 6346382606463792283672) (lf 15637815463) (lf 15637815463)) (node (lf 46734412161093) (lf 1062934733740933134) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942040) (lf 891813890416377864) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96217938911371) (lf 3506491) (lf 9445795923012080205892) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 8855220876281263800364) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980237) (lf 1130511269615927332) (lf 13758980237) (lf 13758980237)) (node (lf 7449976939) (lf 8707836057283482812428) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301511) (lf 3187075) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759972) (lf 7527136373262611120182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 1130534360702631992) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084153393) (lf 8707691946493453205524) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 85837127663780156267462668) (lf 116559775957036) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056363) (lf 1130511267736879112) (lf 2056363) (lf 2056363)) (node (lf 778323) (lf 1108016360619688046) (lf 778323) (lf 778323)) (node (lf 1144050110474928310) (lf 6789194542823244169252) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1188989885655097350) (lf 3195149) (lf 1153030368070205488) (lf 1188989885655097350)) (node (lf 1044931881714614408) (lf 105563317338136) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14430052551) (lf 1130504671472320532) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 1098987169857306632) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161436819) (lf 3490125) (lf 1099008064738984044) (lf 14161436819)) (node (lf 35737416622125) (lf 8855392013067104190508) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826959) (lf 1153059504323035172) (lf 1826959) (lf 1826959)) (node (lf 132507057873069) (lf 8781388847497343172622) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7896026205551489900678) (lf 85772107743256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 9298077853035035983936) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 1130537660042870852) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248952553) (lf 8707908119275567382548) (lf 17248952553) (lf 17248952553))) (node (node (lf 999903581552459926) (lf 139649654702126) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 1153059502443986952) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 891790800671850504) (lf 2056395) (lf 2056395)) (node (lf 141304224719069) (lf 8707745998485074772004) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1089541) (lf 2105473) (lf 891809494383067174) (lf 1089541)) (node (lf 15369347237) (lf 116561118134336) (lf 15369347237) (lf 15369347237)) (node (lf 12953575583) (lf 1130531059214909452) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 9076473698983914684424) (lf 16980353229) (lf 16980353229))) (node (node (lf 42334217674763) (lf 3326245) (lf 972886383511928888) (lf 42334217674763)) (node (lf 90673421238059478307651620) (lf 7822320292945868685340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906183) (lf 1130494776001740822) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 5534689831825006821388) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525703317) (lf 3195235) (lf 9445831973799331790956) (lf 117108525703317)) (node (lf 3691421747) (lf 8855337970971087274030) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 1130504673351368752) (lf 16309199059) (lf 16309199059)) (node (lf 69826438324271) (lf 1107994369514717198) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5972893705) (lf 105563585773596) (lf 5972893705) (lf 5972893705)) (node (lf 12416639157) (lf 131955623329876) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603545) (lf 1130531064315183192) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664576213) (lf 8781478923887937257494) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221601413) (lf 141304358772929) (lf 8781623047872106397734) (lf 13221601413)) (node (lf 12282290311) (lf 1736788) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744825) (lf 1130494775464869902) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967038111) (lf 8781397851398063046664) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828892453707914) (lf 3424565) (lf 1044943978355294276) (lf 918828892453707914)) (node (lf 130303739076749) (lf 100066161770526) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 1130537656955863062) (lf 1925323) (lf 1925323)) (node (lf 9076870068535266164902) (lf 891813890684813324) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238650343447) (lf 3375473) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864341) (lf 105565196386356) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771155) (lf 1130538758212337712) (lf 134704738771155) (lf 134704738771155)) (node (lf 17114718383) (lf 7969669061156398088212) (lf 17114718383) (lf 17114718383))) (node (node (lf 7969822186296669536392) (lf 116558836432926) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548467) (lf 1130484879457419272) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 1153059508886437992) (lf 123709622509721) (lf 123709622509721)) (node (lf 13798700558169410289718) (lf 8707908120375079010326) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 8560172052492199690288) (lf 10134610055)) (node (lf 12416589989) (lf 86871619387416) (lf 12416589989) (lf 12416589989)) (node (lf 11953940561512800755716) (lf 1130537656418992142) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 876647) (lf 9445561702846107680776) (lf 876647) (lf 876647))) (node (node (lf 10671480967) (lf 3473729) (lf 1044953874094162008) (lf 10671480967)) (node (lf 131403519221927) (lf 8855247897879028072492) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758931085) (lf 1130522264732368932) (lf 13758931085) (lf 13758931085)) (node (lf 16040943787) (lf 8781713105571002810380) (lf 16040943787) (lf 16040943787))) (node (node (lf 118207768879239) (lf 3416479) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424645268) (lf 8855337975369133785142) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 1153059505665212472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 9076680871163843870740) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990895282651873428) (lf 138550008840236) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 1130522262853320712) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1130538762775740532) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 8560081973902582349860) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13490004103) (lf 3522835) (lf 9002983982254581809200) (lf 13490004103)) (node (lf 1400875) (lf 9298113859841822457880) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 138001998053396) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 8781623031379431981064) (lf 7315693605) (lf 7315693605))) (node (node (lf 29139004497941) (lf 3359063) (lf 1153055658314039412) (lf 29139004497941)) (node (lf 1369129474381430828) (lf 9298239971626505338924) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040681615) (lf 882796796832153638) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823917) (lf 8707610878401625505806) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13745439023113) (lf 98966247473176) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1153059506470518852) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818464107210014896) (lf 9445840932620074926100) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 4362330141) (lf 112162266251316) (lf 4362330141) (lf 4362330141)) (node (lf 16980091053) (lf 698140415009931276) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 9445372551661757775880) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131196) (lf 972886382169751588) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 90119) (lf 70927023792239) (lf 1153030367264899108) (lf 90119)) (node (lf 4362313753) (lf 138550545711156) (lf 4362313753) (lf 4362313753)) (node (lf 4362592303) (lf 792718755963994124) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 7969660047360073564168) (lf 8389369941) (lf 8389369941))) (node (node (lf 900803497552822404) (lf 3293463) (lf 9445795912016963928112) (lf 900803497552822404)) (node (lf 11745452171) (lf 139648178307096) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 1062934734143586324) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 8781713103371979554824) (lf 16443580645) (lf 16443580645))) (node (node (lf 83417800140907063963435012) (lf 3277145) (lf 9076861052532334362712) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 8855247898978539700270) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843405) (lf 1044926383417786406) (lf 1843405) (lf 1843405)) (node (lf 130307497500845) (lf 9445525677347623534606) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972893719) (lf 116558433779736) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651826838) (lf 116561655005256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 129755660902508) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662515) (lf 7231871356900223533078) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2483134469) (lf 70927023743041) (lf 9445561719338782097446) (lf 2483134469)) (node (lf 125906229502117) (lf 139650862661696) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 1098963530625744908) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 7231862342004387381256) (lf 8523620447) (lf 8523620447))) (node (node (lf 81000834017453136196747268) (lf 3309863) (lf 1153030368607076408) (lf 81000834017453136196747268)) (node (lf 130304007577771) (lf 7527046288075924013086) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495625) (lf 1130511268676403222) (lf 13490495625) (lf 13490495625)) (node (lf 7986798631) (lf 6789140486433576091660) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670533) (lf 3228009) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 116559910174766) (lf 12282388627) (lf 12282388627)) (node (lf 1089988771796639890) (lf 972874286937866288) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140203907735787) (lf 9445705821332718682126) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 119307280507029) (lf 131951865233436) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526453) (lf 139653010145376) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332377) (lf 1130537661385048152) (lf 53332287332377) (lf 53332287332377)) (node (lf 134705544077493) (lf 7969876227838769135638) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1105927) (lf 1157564759124345056) (lf 9076861025044543668262) (lf 1105927)) (node (lf 1035927981531652230) (lf 1966192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 869299194305118384) (lf 1130511268139532302) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338137) (lf 7969786148149640167432) (lf 6510338137) (lf 6510338137))) (node (node (lf 25840603750407) (lf 3178809) (lf 1153030369412382788) (lf 25840603750407)) (node (lf 8707709974640019669132) (lf 116558836432926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 747687708499165220) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621357445551800392) (lf 8781532961585907662860) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 84022336846697872777953286) (lf 3195253) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702322573461) (lf 9298077846437966217268) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510599237829) (lf 138001998348344) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856946225) (lf 6789194534027151147028) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 253979) (lf 139648580960286) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 747682759421771784) (lf 1564843) (lf 1564843)) (node (lf 123709622395033) (lf 1108015258624950299) (lf 123709622395033) (lf 123709622395033)) (node (lf 140204310323383) (lf 9076870023447705403414) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 9445615768031868780592) (lf 13356032135)) (node (lf 15637717129) (lf 6715425574329711493144) (lf 15637717129) (lf 15637717129)) (node (lf 117111747289221) (lf 738675560972320788) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 9002893888271801679880) (lf 1990885) (lf 1990885))) (node (node (lf 1543675923) (lf 3260741) (lf 1153040265151250520) (lf 1543675923)) (node (lf 7010555477762724118670) (lf 100067101294636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663175) (lf 1130533259848810532) (lf 1663175) (lf 1663175)) (node (lf 68727060930637) (lf 8707538820807587446798) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 100615985488007) (lf 3359103) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424633159703) (lf 123157516910646) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 1044942876092203076) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248952559) (lf 1107994369917370388) (lf 17248952559) (lf 17248952559))) (node (node (lf 6375596047) (lf 109962840309806) (lf 6375596047) (lf 6375596047)) (node (lf 4094009373) (lf 1071941932593037320) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 5534653800828964536328) (lf 1827027) (lf 1827027)) (node (lf 70926889558125) (lf 9445525689442251440164) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 8707908128071660404772) (lf 1106053)) (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 882790748511567884) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 6051207670890045292552) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3408159) (lf 9445840948013237714992) (lf 9597722763)) (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1098963531162615828) (lf 13490512069) (lf 13490512069)) (node (lf 15906676933) (lf 9003083039456151584776) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321931657363) (lf 3318163) (lf 8781713156148537688168) (lf 86321931657363)) (node (lf 132504104607919) (lf 7527091332868290822190) (lf 132504104607919) (lf 132504104607919)) (node (lf 1974497) (lf 1071947981182058534) (lf 1974497) (lf 1974497)) (node (lf 8855504637150434525356) (lf 8781532962685419290638) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677893641) (lf 1245208) (lf 1677893641) (lf 1677893641)) (node (lf 31339772813337) (lf 116561923440716) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 134153707413620) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 7231916392896497319958) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630814725) (lf 70926889394241) (lf 9076680881059448520742) (lf 4630814725)) (node (lf 1324114369164197927) (lf 116561923440716) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1581121) (lf 1153059502712422412) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 8781388844198808289288) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293049477) (lf 3457325) (lf 9445705844422462865464) (lf 95118293049477)) (node (lf 103915728511141) (lf 9297933719155262193694) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638143177) (lf 1130522263792844822) (lf 15638143177) (lf 15638143177)) (node (lf 15638257831) (lf 7231871351402665394188) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822122132367603810436) (lf 3195245) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 131953073193006) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1062946279485440048) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 9076861011850404134926) (lf 16175194287) (lf 16175194287))) (node (node (lf 101715094446217) (lf 94568603549726) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 96767426125872) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12691760790363645214744) (lf 1153059507812696152) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1103514964915290292) (lf 972886381230227478) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1543626759) (lf 1157564758318907584) (lf 7231952435987167510576) (lf 1543626759)) (node (lf 15637733541) (lf 2080894) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231119024) (lf 1130522263255973902) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305049) (lf 9002803816279254106120) (lf 15101305049) (lf 15101305049))) (node (node (lf 1215997190170861578) (lf 3359035) (lf 8781713136357328388164) (lf 1215997190170861578)) (node (lf 61026184060967) (lf 139648580960286) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601103884) (lf 828752501791981604) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15638241481) (lf 1062958373106712588) (lf 15638241481) (lf 15638241481))) (node (node (lf 87421443301523) (lf 3277175) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996881045) (lf 138550545711156) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 1130531062167699512) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084186217) (lf 9445525680646158417940) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1269899) (lf 105564659515436) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 828747552714588168) (lf 1466523) (lf 1466523)) (node (lf 1008925627905540248) (lf 1153059509154873452) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1144050111280365750) (lf 6494001601647080685604) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1188963496369373188) (lf 3293449) (lf 1071965574777389104) (lf 1188963496369373188)) (node (lf 15637880969) (lf 100065759117336) (lf 15637880969) (lf 15637880969)) (node (lf 1026932878649892996) (lf 792718756500865044) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 133056612319460) (lf 1044943974328762376) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 14161191059) (lf 3391821) (lf 1108013064970485864) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 7822338316140471222316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958087) (lf 1130537657895387172) (lf 1958087) (lf 1958087)) (node (lf 110016824881924623630630956) (lf 6493992582353198022670) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7895918115861830975622) (lf 3473791) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 139650191573046) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748167) (lf 1071964473856475204) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248952557) (lf 8781623037976501747732) (lf 17248952557) (lf 17248952557))) (node (node (lf 105014031999119) (lf 131953073193006) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559213) (lf 1107970729612066824) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 6124958618387998687240) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672121417788) (lf 9445561718239270469668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1204359) (lf 9445881521099733975230) (lf 9445840941416167948324) (lf 1204359)) (node (lf 1315106070263537668) (lf 139650191573046) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 8523341855) (lf 972862741059141644) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 7969669054559328321544) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624270987) (lf 3227941) (lf 8781532985775163473976) (lf 13624270987)) (node (lf 59926672416781) (lf 7379508363183486566428) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564270279) (lf 738675561106538518) (lf 14564270279) (lf 14564270279)) (node (lf 15369543845) (lf 7969633027961332547596) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108525670547) (lf 3490145) (lf 9076870070726705397868) (lf 117108525670547)) (node (lf 16174817457) (lf 7379562416274619760686) (lf 16174817457) (lf 16174817457)) (node (lf 1728595) (lf 1153012774474874918) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1044943974731415566) (lf 1957999) (lf 1957999))) (node (node (lf 48929945329673) (lf 94568469331996) (lf 48929945329673) (lf 48929945329673)) (node (lf 1405158271937331224) (lf 139651667968076) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1777753) (lf 140750777180288) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781667380) (lf 9445525681745670045718) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 13221568645) (lf 141304359002305) (lf 1107994371125329958) (lf 13221568645)) (node (lf 12282355879) (lf 138552156323916) (lf 12282355879) (lf 12282355879)) (node (lf 8657575985) (lf 738675560569667598) (lf 8657575985) (lf 8657575985)) (node (lf 15101321375) (lf 891803994811580424) (lf 15101321375) (lf 15101321375))) (node (node (lf 774704907278172292) (lf 3211569) (lf 9445804923614265196600) (lf 774704907278172292)) (node (lf 130304812916909) (lf 7084369466302363254814) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 1130533258909286422) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 891809492638236684) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309060) (lf 3244399) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33538930286629) (lf 8855256909476329340980) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632852) (lf 1098975076504469552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718439) (lf 9445840929321540042766) (lf 17114718439) (lf 17114718439))) (node (node (lf 828746454143238280) (lf 105563719991326) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 698136016694919176) (lf 417835) (lf 417835)) (node (lf 119311441764553) (lf 1130534363923857512) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975260759) (lf 8560262110191096102934) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 9445561724836340236336) (lf 10134560903)) (node (lf 12416508041) (lf 6641530511643681980440) (lf 12416508041) (lf 12416508041)) (node (lf 46734143692805) (lf 1130533258372415502) (lf 46734143692805) (lf 46734143692805)) (node (lf 843877) (lf 7969822176946659196936) (lf 843877) (lf 843877))) (node (node (lf 10671480971) (lf 3522875) (lf 9445804930211334963268) (lf 10671480971)) (node (lf 97318524510375) (lf 95669054717996) (lf 97318524510375) (lf 97318524510375)) (node (lf 112713566560397) (lf 108862658273316) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 8781623033578455236620) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985504407) (lf 3219847) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 7822284278442500816950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 1130537659237564472) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577380161132323242088) (lf 9445561709443177447444) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 121506572181645) (lf 123156845821996) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056347) (lf 108862054137864) (lf 2056347) (lf 2056347)) (node (lf 778315) (lf 1130538762373087342) (lf 778315) (lf 778315)) (node (lf 9372058511608756486326) (lf 7231916400593078714404) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1188989885655097348) (lf 3244301) (lf 8560262124484747264048) (lf 1188989885655097348)) (node (lf 1044936279761125512) (lf 7822320290746845429784) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 127008023060679) (lf 882790749048438804) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 1107994369112064008) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3539277) (lf 1108015263993741420) (lf 7748434236364146507923)) (node (lf 62125695688749) (lf 116559775957036) (lf 62125695688749) (lf 62125695688749)) (node (lf 1958031) (lf 792724804284579878) (lf 1958031) (lf 1958031)) (node (lf 139104127639757) (lf 9445471634152094990350) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7896026205551422750854) (lf 86871619387416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418983) (lf 7896161332227578953792) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881943) (lf 1107993270875504708) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419314353) (lf 9076843000750429503508) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 999903581552459918) (lf 100067638165556) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058205) (lf 698136016963354636) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 7969633025762309292040) (lf 1663131) (lf 1663131)) (node (lf 141304224719037) (lf 8781532974780047196196) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 872488965) (lf 70927023841393) (lf 7969786164642314584102) (lf 872488965)) (node (lf 12148056197) (lf 123158187999296) (lf 12148056197) (lf 12148056197)) (node (lf 17114341567) (lf 1062934733606715404) (lf 17114341567) (lf 17114341567)) (node (lf 14832738461) (lf 9445408580458776805384) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3162407) (lf 1044943977549987896) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 139648446742556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125705) (lf 792718756635082774) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986815079) (lf 891794099475218444) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516071190661) (lf 3309923) (lf 9445831974898843418734) (lf 99516071190661)) (node (lf 3557187603) (lf 109962840309806) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 882802294390292528) (lf 14295916691) (lf 14295916691)) (node (lf 13503521126143666995246) (lf 1153030365788504078) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5973155865) (lf 109961632350236) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974297) (lf 138552693194836) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348809) (lf 1062968269717995608) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 9002839852772854530070) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074183301) (lf 141304224686305) (lf 9076770953051996094502) (lf 11074183301)) (node (lf 15503646887) (lf 138552693194836) (lf 15503646887) (lf 15503646887)) (node (lf 141300197744817) (lf 792718756098211854) (lf 141300197744817) (lf 141300197744817)) (node (lf 2089183) (lf 9002758780282980319240) (lf 2089183) (lf 2089183))) (node (node (lf 7527046286980775231620) (lf 3473717) (lf 1062958376864809028) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 9297978755151535980574) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 1107970730551590934) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 7969822179145682452492) (lf 1908841) (lf 1908841))) (node (node (lf 47830836387863) (lf 3408241) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987297813) (lf 7822320306140008218676) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 1153059505128341552) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762366017710) (lf 8707538824106122330132) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 972878684850667656) (lf 123155906297886) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548459) (lf 698140414741495816) (lf 1548459) (lf 1548459)) (node (lf 119311441666201) (lf 1071986464089030764) (lf 119311441666201) (lf 119311441666201)) (node (lf 140204310421719) (lf 9076843001849941131286) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 8707746005082144538672) (lf 11208351879)) (node (lf 11879620745) (lf 8264916047727113371672) (lf 11879620745) (lf 11879620745)) (node (lf 11953940565910847266820) (lf 1130538755930636302) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 942183) (lf 891820487486242824) (lf 942183) (lf 942183))) (node (node (lf 11745222791) (lf 3522881) (lf 1062968272603676760) (lf 11745222791)) (node (lf 131403519221903) (lf 98967589650476) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480269) (lf 1044925283906158628) (lf 15906480269) (lf 15906480269)) (node (lf 9224444023324234301610) (lf 9003074034455920082956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782161559) (lf 3441021) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 108864805756996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363565) (lf 972886381096009748) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 990895282651873420) (lf 139649520484396) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575917) (lf 1044920334828765192) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1153059509691744372) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 8707655926492527198244) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10268778629) (lf 3195157) (lf 9076770958549554233392) (lf 10268778629)) (node (lf 3154485291) (lf 117657945423896) (lf 3154485291) (lf 3154485291)) (node (lf 15503777927) (lf 972862741596012564) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 9076770936559321677832) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190542357) (lf 3408215) (lf 1153056757825667190) (lf 46731190542357)) (node (lf 1369155862660497452) (lf 138550008840236) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14966907023) (lf 1130511269750145062) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091597) (lf 9445480641351349747726) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 31337759301653) (lf 100065759117336) (lf 31337759301653) (lf 31337759301653)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 118760544624728) (lf 135804116164807) (lf 135804116164807)) (node (lf 1990771) (lf 6493992586751244533782) (lf 1990771) (lf 1990771))) (node (node (lf 6509813789) (lf 116560312827956) (lf 6509813789) (lf 6509813789)) (node (lf 16980091037) (lf 738675560435449868) (lf 16980091037) (lf 16980091037)) (node (lf 6510321741) (lf 5534689829625983565832) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345000124) (lf 1044943976207810596) (lf 9445872513900345000124) (lf 9445872513900345000124)))))))
set_option maxRecDepth 524288 in
private def p37464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c2404385870a0f141c352b7806249c20a4c04f03ca052295ac7a9064a1eb2959c1730026021a958c363046648fc36352af859a08c406492ad914621ee4a6887aa55719ac954c57b09014a9e009800f02d94a96007816ea54708c49248072a5431a840298232a53f039c0bf83610466052c94ec8a506bb24e4442435986ba0ef41ac529b8c7211d42c55299823a186c2ae52978c7e1cac40a51af885246ba0bac4a50d121b4a0b8c175002e05c23d9c0eb02591eb63d986670f591c5600c80ab22b51c4638a86650e214a564b088af928a22ba949c1db01d6456a948c6970451150e2a185f8a51f1b5c39f528d8f061eaa945c78325131a4c3d541f787820eec31b81f6a50f035c00d528582c203c41ad83aea507108c2138246a50310841bf527f81d605ba93ec6630cca1cfa8a6c2d50fb6453293dc0270532085293cc78324c549de0758132a4eb023c07152738c7217e2938c08f017549be3ef87dd10951f563c187ae8fa31f4433587d4a2df072c8b785f8a4c3045c930526d8d72091a267c41b099d49ae1df83c724d30c44226526792e6235e1dc88e111ad49961b488c592da254c46252638d6220443e752618c3644a28d8c4272361077e0e481dea4bf106c39f525d811e02e292dc1cf039202e24a3c957128d496627e85f8a4af0a0c00d525586c608ca929c41b088d252644c89391291494619083d8a49f0f041e982bea49b1ad4337524b83060d9c03782332493246c433524781e615cc293524580e2225644a924392ae21a2493c9271173253445c52418d8608c491fc91b124522d64aa88b4a47b0a04173523b9aae0ce4648523992be23ee4a988faa2871f648a144ab895648de01b8470a46b19bc3f087890bf148ce25486d2a463101c21c47eb8fb21faa8aed15d143148be02b8086a45b063c0c1819b1e7148ae4bb81fd13011fa63ec87e8a45326244bf814512ed489e3ec83e50fd5489635486d2a4431f84910522390ee225a910c7850bf1487e19c8679243b00ac10b521b8cee1214362521980a60d841189217872a227c4aa88c6a42b0a0404a80e2a4271e943ff521181d604ba060c6430856206205ec0bd002203028aac42322a9483e3d0879d0cdd48361f486ed0fdd07d60e581f4a40f1b5c09b45d38c6a481a267c281060e0bb2265c4cb0ba6133a905c5fd0b4a1922904c6090dce450a903c7df107a481620f8818900318744004451897a1f8c31f873110320f1c36f41378fba1ffc40087830d1a19ba098c131002604da227c4510776113a901c04108d9216629184f10b19215e006885910ad480604984d5017547fe89f8910a30b0c1c8c251fd8852206a8fdc68908d547e63a5869d0d8d47de33c8214a3eb15e424045538a82154c2fc51f38f0647c61ba87d2a3df151c2fc51cb8002472a8f6c32907b147ae24c91e98d5a12028f3c321070147968e888c8a3c70a3c18c481b8fbe206a465c939119547864038b6ea3bf010c00d51dd8a3617e28edc6170bf121fe4ab887e926b255449a51d989ce475e27685810bf1316e62d8c590bf147568e88924a3a71a5c021846e91d3243c47451d192ae22528e7c7830fa547362bd84970901227607683d890bb03ac01f835102650b6e42e889c8133073c04c42d785b60b5c1ec51cb8cee1b148e4d19908bd241e49c8906a38f13c427782eca38b1f7c12386b50d72206a8e1c0f102d94706075816ca263185489851bf81c20bb28dec3fb03b946ee0938117003546e60898121003546de2788d22a36b19b43d551b385020bb20eec61b03b946c632081cb01c207da8d2c1c9234946be3ef863f0e7a20628d6c6bb048d21de4a68876a3570fcc22651a38392468a440c939110124c64a68930a3531e0c3d451a78fba2002481c95711c923f64b488fc915b257445649019232240a42fc85f1201465e0e49196a34b187c8d1c3f103bd4686474890f1135467e30e84e4a33b16bc4728957120944ce30f9132a32f18848cb519b800219dc22e86c5233323944ab8924a32f0ffc0ef51958616460a4b3c9670eb1464e45e895312bd464614082e8a31f1aac369470785021c1c10e82c0a31b1a1c3d5866b0da5462e3d591898cc61f3a8b3c6b10f9d259e4b389691279250e8b386e912c21d64430c8611285459e1f39166a30f44fc4ac518587de111a8c1c3ad088d46061d49138a2ff0f34178517d8162077a8bdc281058945e606182f0a2ef057c0dc51758fba0ff43848802a2e7458c21c517184320fd415f516f81e607d28b6c8db1177257445d516b8a3215aa8b4c6e9053d459e30686e90fdd459614083f507b1458e4ad88daa2c30fdc8afc11b225145764c18207133d456e0ef81db07ee04ca8acc3a5037d455e09181c0a2ab072c0ab81f4a2a71a4c23851519126246e4aa889e91bf25cc21c886590ca237a42ac855123619828a6d14d1019453e03c815b037d45364b788b3928a22ca8a5c429083621228a4c0eb0035451e0e581f6a28b146c2ae51438eb21fbc49f895b92ba256a446c969111945064b888919232224289fc96912cd44f61de8380a2770e9c89cc3ed088d44de1fa82c0a26b19844918955123544ce0e480b522630fec0ef486390c62222897c9db013e28d20eec1c9023a0772896c66d0cd2072c0fa81592257055c3e9512983920772893c0850381449636f83d30bf1) (ReplayFast.packedGroup 6 0x4ab29cdc3f122514e6621181f0941b28340a28a2aa72f0c8c07b51c98a5e47229cac7630da54e4e30f81daa72321e406546c988de11b4349855c8d8f1b2432b86c6a71f18dc0f9538d8aae454a9c5c05b23d112ee25d8098a713335c66c85f8a70f19040f9538580ae4a728e4d3630cee00b48e453838c66173a9a3c051268d4dce3508230a6c719dc36153358d661202993c6750d914c26347846ea60703ac94e52b3908a113a958c637228d4abe30a81daa55b03349568230a54719042159146a53b05bc0b98423252719048a352858d0a1b4a925c6bb09010536027814ca2e31a348b8524181d64a12919c04b2495051e3508146a42f0144957521380ba4aca906c6a12561482602692a2a2fb072494951698fb248228adc1c922b5250e3ec8942a24b1a8492049698ce64cd24aec6a126c5255e026921692ab1f8c892495387d245a24a7c1b32539251602493469273013499349218e8e4c0a48fc04d25c124660299308922f1f64906490f8fba484a486c6892465242e30f917c8fe31f643f841d5838a07520f6c1c703d9203e3ed880e90171f6c40548098fb62022383c3050e0d1fb63ec87ec8fdf1f643f7480d8fb62032470c48526e503a647080e891172384445487d923221f247ac919122d236648c88f490e32364438485b921e216a479c94511e523b64a988ec917b254c45e485392ba214a477c95d11dd23464b488d0918325a446049099272253a43ac95710e900364aa800c8cc3248433048d3923e19822edc90d0bb5234648485da90fb242c2ed43b991a60ee2429c8d1077103a643e80e8801b214c006485b90b600329c0c66d0e194c4e0e49312a5570194955527b8cfa49ea94bc7df252d20063ee8800a30b106c8c252058fbe48128e6c065239944c60e4913081ef073407b478f8fc21e3a40ac7df1029205e3ef881690331f7c40c41d9839207620edc1c903b507860e481e08dbf1f8c36f47ff8fba1ffa3fec7dd0ff91fee3ee87fa83e7072c0f941f9839607e20f8c1cb03e1200e3ee8802a66f18fc99b532d8d6e4cb2060c7df018146b603391aca2eb18748ba537f89ba11ba9bec3cd078e0e029bdc1d313514de628d858aa6cb053c00d5329890a4d9291fc61b0265221e350923f04650b2625f85f8829b0794218814d072e4ca444342c385860efc16448d58bb60ee446a890aa6c312149b053778e3e196436053758e961b029b9c02d26c14dc624f857925714dbe36b870aa5f31a3c97c488991120ee446ac91911a94db6197813291532364454536b8bbe162a9b4c1e50116032a9a9c6b126a54906167874b24814d9e36b866ea6cb00b490d919926c14d8e92a923fa47e1b1238ac61f0e2923e64ae88f8a5d71a4c97587f30a524a2c197810aa6c319dc962535f8d720dcc8e7486f921e21bc03a535da44217e49adc0f30a4d155607785f88a8715542a1535985a608c29abc6750d894d56350930685b31b6c16c535390221f329a8c06306fa49b29a7c68d25d54d360018070a69700840cb8072a693036400d53478d424b829a2c0930bf14d0e33b869d0e961b0a9a0c6d90bf14cfe3f38ba8a67b1a3499dc6d726731fcc38553378e7a47f299ac7510d854bde924806e8b0b161497b53339152198446c8920a55301949545331830601ba997c53f0bf113fe27f85f8a65b01942c48480a53f014c94f532b8b4a29ea994c90f11994c9e0ca833d242d24be4ab892ea64b12e42fc521786c6485c92a494d819a21e64aa8878926f253449b5303852e19ec2639302a64722d417f4905835a2412976c71f1152236449d52e38d124b8a44fc89f12aa231c976532183ca0342976c18525d94c7e2188300a5c7153c97148cf92d2233c1dc52ef8d5a4bba98ec41f1076113298dc52f005a042a98cc6850dae1d74387531783624c560198086a5e74ab406645638f7a4bcc454455f8abe177c2b153138c36076a988c5ef0bd2162a442c93903ca22140a6530f8c7203bc2c6530d84620c0445ac8b5113d4c2e1df82e69107255444153098cae4c1e1b08232a60b17bc2c552f9807a4be2482c57d06ea05c2472c8e50a5e255c48285b2a6071b5437853018f161f3a97fc78b07b14bf6073814aa5531ab424e92a889c31a2401e849308de11c4270801b25f7147c2fc52f989c611ba26bc4e109ae17e2977c68925dd4bde2bf85f8a3eb1aac24e91f485b30b64153837b812a0a321bbc37706f60f6297ac19d00e94bce46c8950923b255c48e8660929725544a552f1809a4956353925480ef1b5c387407580ea000403b52ef89261b4a967c02508bd45c696787f3050245c43d652ed88620e5a966d2cd0e154bae3c187f30f51490e92188e4a5d300942c952e78d4e0d9c11952e380824b8a972c43306014b8e2548470a5c30b3411852df8856190c0fa52dd92561b12496c92d11514b6e1b0833d25b3485c95042b58a9e04ba152c2b5054a0f6294ec551069a04ca0a3c18506c2051c94e8232a5af1f443e986b10ba54b56336873ea5a719cc36245778aee15ce2b985f8a5a30b3c11852cf8fe61c34966c66d0f51164e33f852d08bd16462c885e70b254b2e2dc92c98a36163a963c7830d2619ba962c52f08bd12ae349854d09554b0e025814b000a01ca960c18300e54afe1b392a0925b236449686c0a57b24ac03992bb921e21ba95cc6b7070f)) (q (ReplayFast.packedGroup 6 0x3a2ca039085222e0b4402493ff10d2219c8e8891b126a138482386af21ee126404687210e82093c80880cf066e446a270c6a5123d0cde19d940c819f1a1c369408da80e421488b8dcb1b8e0b440a38e8b281e01249ff886910ce21ac45c8879019e0334046931f0e9a022448d91d11dc237346e4862f082e1c6440592e112d6411c033824f202213b427384e121a61a0c10b83370662214a390c7210cba1c8aa07c1471d16501c842911705a2012400f808b28024ffe0a38e8b00de06840c4910727fe3f0aa02c6a5003e5012a06c681042d47968f28394a7e34fc4085540b81d607d2a04c19d220d501e13590b3280e445c12a90470d4a051c745804d04c24044a04823105a64fdaa04c1471d16008c97b5407828e066c745540585a601c49248230a807051c745817d032e3f0c9549106a8032534433414d83063f0a0a4c49308dd051e0a4814721ee016c018814d216606d424f8086828f3b840a690b3028e4214131826f04ae404488990470cf24ff4449891b268e4fde9f38f2ea7d306ac917521d83ca2ada442c05127d105360a69047110a1a949fb90f6910b221490e53fd804e0a4c10a48858292221480886810d064ff2442c88504ce444a90ec88522260534823838b28023f0c1c293071142474490e82672021487644291130292500c86984ab25c6446c7bc833d2439500e0a6904706c205249f28f79036206145375401910a444c0a493ffa55243da9f2c02d0672085a983c053260d22160a39085029a411c0a486a121ee127c44293ff0d82248c48d934727ca3cbc02985011f86445c0d5857b059e08bc1af9212a7ff052433b867527fb434c255911aa7cb1a849a382311e5e0b3c9f253e981164e720a6c14909620934808814d06723de40a48059262d05360a693e91ef10536126901104b6444c0a68059243e226446593fd010d053601b803521a6053480853fd828e42140bc84310731053633b8147210a00bc10b90f723a22214492814d0d814fa602c814927d24c5a493c2ff124e1b1a9e4c3f522f54dde0a980f6a4e7474449286c2945724ac36345878a3649ca0a4c14921ed0c060e989968293052402b9107028e4214180801d006e00d4019803121a640447bc8ee1058614bc14993771456444c8f485810b0e0a4c3418dcd1b9208549f3889711363cbc45c88e909ce13bc23085f9222e275426182d10c1e0bfc3a08514945712145155377890628aa180c30109e23cba180c1490936015c0a39085010e05e40d181a91ef242cc2188301222622148d09047049a4044997c339243e47941cc51a180a20b34350930c910b1d2c9fb4301828e421402b8087035242cc21881a31ef237346e4825b0d5a47a413390470b02161c8088051059a0ce4015830125c2195c3528217222e224c44b84f910f222e42fc80cd110a022c770488585fa0a3c06680892792187c05b43019142228c8e888b9042e0c0433887410da505260a390851f864684770803127ce3cbc02790f700b6052488984a104b647a404390470aca05e413782cd21660d8411688851149052687b8149029b1a749fb4149a1ee3f0c9f38f2f009e05240a6932f208d05362b2805b1e5e051c84282cd093608c499a88a31236445c49b89230e964dda0a4d0f700b63f0c9f38f2f009e46847708031028e42149fe9047059a08c4452835d0936021c0bc814902f2051c84281af21660d840a653fda1ee4cbe24d90f700b64f9c79791a11dc23f0c883924b04ae18e4859858f0a364ff4491892910f2232c997835f235a0b2c99053fd8062486c86984dd08d905260a48f78a72b434c344937ea6ab1aa49ca532f828e4cbc84251a19f86441c0a390852342098c12682672166411c889805326aa0d8445288cb265f10c499751a18136051c842901105860a4c4ed4a2b8d0608548d0845e937328ac4c1813f13714fee4bd898105ea25e29fcc3ef088e4fae1e382c4828f4fac9f38f2f00a2051c7bc826d22261a8487b826904be42cc808921f1126246c11882d327ef13bc88b4147828e441c87b805b093e4c5a0a3c033028e3f0c0d190f700ae4fd624d8086828f43dc9f38f2f03ca013c019849b04da094c134825f2226411c859901126aa0d840a386791142001444391d1090a085c869833b271a446a9f9c64103e94fc64408898a7df154409953ed82360fdc30f9128a7d7094c82353e9893643da9f3c4f121ed4f962809116a6db00bc22f82170a524db29edc37127b646b2461c86910ce474448d8217042a08c411983e3066a09fc206885311860da222dc02d08b54f8e5218a4527c3166451e53df85ca1ad412353dd8036058407153db846e03840b8532f831a0e5a2a5c54b265d4f661d18446a7af0f64156c2ad27ab1b6c9e243b9854222bc1dc53d386420d4a9e8c5a114854f3e144866e81a3466436340cf81a2001c06753cd85a21c7a9e5c55708e54f2617e80cd051e022405d53c78cd21c2a9e2c09105194f0e1f883ed0f654c860279320a783107422653bf8ab204ca9dec41d25250526073814888b714bc22d53bb884a0f629dcc6130ff54ede347870aa76b0db40b953b380a64d529d8c34d0ab1239647288e0a75f183c2ad4a6d831a0d942b38a6ca75b190c8a353ab8cee1b129d4c677110d4e9e33f845ea74b153c23853a38cee44929d0c037273f1a24237539d859a) (q (ReplayFast.packedGroup 6 0x1132a4dc41b061e1132a4cc27f05ee0a7aa4bc6ed0c121fc2a4ac3ff234d524e304891691ef219447b549187fe0772a47c7952325523647d8536a917090494046f58dfa1bd433753d988324f62a44c3e50f2a1fb2a43c9010ad552161d08446a2d31c6c8b4548384320c8c1a9531d862a4c72a27c3fd289d520610c8352a8ff1abc369547d8e362032a3dc87d12c551e611e837ea8ef10e48b187eea8eb184c3ff48c5918a202aa39c61528a151be30a946ea8e318d441a8654a8df44c489480390152043c00d546d863a464e1f291930fd9513e309944ea8d71a4c23754698c2a44a2a33c51f01ed513e41f944ea8cb0eb403c81bea8c7107c1f78837089a51868cb86210572469aa2fc7f30581517610c8354a86b0fbc1839434a8b7146c2c654598c6216f432a5457875a4612a2ac71b12cd514e2de847d02ba1642a10c667284151463198654a89f1c048d3544d92c623d4324544b80ca47024b3c967101951265f681831979511e31b9154a86f1f6c3dc831d286d464e8c98340a88b0d6ca21c3cd05815106223943f878e0b02a1ec09b03a950ee20f883d089950e60949128a86f499c40754358836113229ec53d0bf150ce30a939aa8631ee4405542f863a233aa15c631285550b61f18605013e04140ea542b8b6a1952480c90112e150a646c8962850b0afc142870aa84f15742ac942580824c22a11c68d0f565086336870aa27310641cd9138a83f08dc173541d8c2a468aa0dc61503bd506620c83a308953e267c48e3700a638527c4c04b009a3e22a0bc68327f94e2e0d1927e894312849c55415866e0cec8f25413809201baa08c19527ca225403a53ef81d6069c01c93ee83af00e409a81c903ae17e28a4c05d2291503e92293fca81b03b41965409804649147bc54078c7a07d2a01c1a100e94d86010934b24864d829d3c533274d4ffe34b84a30e314fde95d892b27cf1a8436253db8d42486a9d2c66d0f5d4e3626e9202a6db233c455829ea63f0cbc0d98130a58b008424392c4a5e710fc1ec42118672084296ec697271949ce3b28174a237120c3b286d2a22f1a0419f806f112a085a889c68326d9441e31e9146a1ef12bc36947878f0e0cb2869c8cb0729411e01e846ca02312449d24f798cf24ff2797c697008611ca515d2bb14553b8645c82fe9d170a341ec46dd8dba0a3232cc02500e5023604684ef21ed150633686650f5d02369f3808d1e5d051e33c869d0e9649cc9fe408d811a444c2a090110cf23de432c8ee1222e1a740a38e8b25ba3f0e00f804900e1150604691130a82434c33b8f791f86445c34e92dc8a83445c04691130a82441c7e192bb12563de434e86970086128c238854d26ae446a2a0c5411f874bcc7e18f79028e3a2c98f804d208e01d49ed90f6a7e315ec248924aa7b71aec0a38e8b239a502298fcf79028e3a2c32c8ee11b9b007c0384541a1ee3734869848f0a81373695d892b222e0234889869d243515060469113222e4aec4958f790d3a1a5c8e9804309b2134423886c5011a444c6e68dc90cea446c2a0931ea71b010c23852f3a5e643da960c04b003e4b029b4c92b257601c2979c1471d16012c7bc86591dc2007c038886710f213c49b48f2e9ef3023488992f31f864e3480886791ef14e360a38e8b0906023488990f70916441c24490d31b9a372434b91d30086134426c84710a764c7e27685f8a5e71964770808d2226051c74590f70916441c88b91cd0d7613c48238f2f009a0b4c04592f325a13de632c8ee1028e3a2c00f804b2662051c745808d22261224869848b220e43dc24186591dc2007c6e68dc910d2219c8e8891b042e4c7c9c68f79272b139c8594f7989b2151c23592030d263de419f911aa63f0234889911700ce018498f538d811a444c87b8483222e492c278931fa08e4b4479750b38aea15bc2fc4659811a444c0a38e8b0cb2120c245848921ee441c869803d09ba371c8e9846d0ce2198c34990110a52153c8e6911b00463de47e1833f02fa039c842d3f1042d372e437892a8cb3051c745865900924fda32cd085011a444c32c90110cf2372c88b869d028e3a2c96e8072a10b02348898659202219e488b869d2166421496ed2bb25b942ce0bc90f7028e3a2c025804d00923f0c8238f2f033a066c88390b30af64f6a842cdcb028e01c474546599b96051c74593e71e5e012403893e71e5e445c04691130d3a219c95d931f126a24ac842874b0d8619649e6531f828e3a2c024808d2226445c433891b0492411c968c2d326e5372e87b81471d16008c012901121a61a5c6e3c48f0e3125360be807290e7153c90147238d12129438c408d811a43da390c04127191c6601e937e811b13c404644ff8d024ff20a4c689029113ee27d84fe829b1a94968408da80e421488b81471d163cbc04690b3029a246c2708259208d053604690b30e32051c7459407210a0124433887300e201bc3908ee1011605347bc940321ed05363908ee10906051c745872321a6121c0a690f68e471c64344804104ca11bc80884c305260292390c48321ee500c7bc8039272a43dc0a38e8b090e053688392a902991c660a38e8b00460994808408d828e3a2ca039085222e503c770808d003a000c0118025004240448698f790d164b8c88381a10e32219c03a848326fd1c660a38e8b05a201244a6408d828e) (ReplayFast.packedGroup 6 0x31435482972a5200741e083d3058a17dc0e685e50be6073c4aa8aa723be00fc345821f04ca13945488af1098e350467e8c770eca0654026806f10ce246c92a8d770f061ebc36984af0ab52a462f285f709ca0f040e485f3100615846058ad915222bcc5778795020a323a605c4c71a8235cc63b8765067a2b743738ae0954f0a5c1e083d3058a2a9c35485f70bca1d94578817509c92a9e35484c724e6334a4aac955018a1aa414b9529003a093c27b8c3701161d94553886910ea0294263817519a52a9e00e953b282525561278259199d24ce8e888b69243131c4e940c587a60f2406282ed059654a400e89212a4e24cc33e8215112e22e417f8747154d24861e983c9018a0bb41658920925f0dc49534921839e07348ef9521154e1d1c14b82ff116e24bc49084f11abd24ce2fb85ed0bca17cc60548b5839a072c0bc819502fa333c64b877f86e205b2062d52907820f4c16289332a4e03143a395350efe2f0c4aa88b5198d255649995350efe2f0c1e083d3058a54a406287472a4e2554123953904b2333c614886b117210c41814c29803a17dc2f685e50be654eca098c28aa7706840c48cdb192e4aa466b5539803a2f0c13d8cdf06e2325c025953900e201bc244817d19a6010463355398e8e17dc2f685e50be621ac45c9537185330dc605c4f12711255635d8cd68eff1dfc1e083d3058a54a449980c52a4e1d1c93d8897126222e4a9b8921039e072ca9c95272a5201040e781cb01c60f041e982c503920c04618477faa6a0f041e982c52a5224cc06295270bca17b42fb85f312aa00745ff8bb30cfa0854449891b0efe300c42ac04d02991dfe36a874717fe19f400e821523a2249444d92bb1126220c1e083cf2a76306c3578259181630a442a877f0cde1a1c3668c2706aa0cec56e4c298d4630a460991f509e2305c5fb81a1282554ee34e86c3090612242458c0f1826305c02093f1249646b45fc8bfd0aca0d7c025817d25f954d61e083d3058a54a449980c52a4e54d45ff867d0e8e007410a8897117254bca9b8bf6aa6b17942fb9529006e13941e083d3058a24cc06287472a4e073c0e5953524f6225c49888b9124254dca9cc0e3188954de16882feaa6b00dc0e781cb19a6131c56982d101c630da062d52719d2308c00e927b112e226c43b92bb018a00dc0208be71916316e2fb85ed0bca17cc0c7941318b62a9e2788d8a818b308c00e85f70bca072c2728d6f098e2b4c55385f70bda17942f980a51b160314a92c4f118b524cea9483c107a60b142fb81cd039217940e791df007e13944998d6f1846322c263829703a62a42499c5e50bee073c0e691df09ca54a41e083d3058a1d1c01f8035039e07348ef801d043e549414b893317a631dca9a8cfd116b0b3c352804d05fe22d41185535839e07348ef824b049e35046b381950d3a31ac6e5896898d70f241e784830916357c6b191ad24961aec8e68579070524ce14b81c9098e19ec4908ad315222b6449982cf11d21174230810518d62eec1278489190554963a386d5006a073c0e691df181e2ecc33d95351806093c60d869d2a4954d616786a5009a4bb69768230aa4f54d4a938c1eaa6b0a4c14b8ce4aa6754cc16882cd1a1d54ce2fb85ed0bca17cc61d9531859e316aa97c1cf0396038aa96c4ef1b0d54ae8e889250d8154a60e681cf0035549e14a8bfeaa4b073c0e691df181e007401a803f17662fe424486c312564aeca9181950496302aa91d41317ee54862788c12aa3f270c0fd89a8921f18641fc890eaa3b1694516551b8d1e1a342ac55198c36025c04785f90786077aa8bd1970072534aa8ac20b041a25d2a89c16302d2006aa79c35129e5544614382ecaa1f1bec379866e8f471e7c3d1866eaa1b108c31e816b03e9542e33586630f5d5426211815703e1541e31e815903e5541631e815903e9540e349872108e2540605881e0a9ff16e4a6f54fd933a07fc4db54fb883a10ac42740778ec201daa3dc7d9105a51eaa7cc3ff0ffd53de2b885f88a6f14642ce8536a92b1884a4a54d38c42534aa7ac11b06b153ae1ef82f529d553ce34a8228a9ab1884a6a54f1874a08f413854ef8c7211f428142ef8e7a0bae17783c705d553b608e9312a92f0fdca4b49178bfe513448b54eb84fe0a7aa74c50f1091539e29387890709539611b8384a9c7488429354e190721cb4a6c547ba8f61fbaa6fc11d0ab5537611b937d05d1536e0ae81bea9b310a440c54d78c2a4582a6ac11b29a70ffc89454d187fe465c26f8800a99f107c41e94c4a967184ca5952b3862e4acaa66c52301ed465620d9194a9970fcc4219418a98f106ca6354c987e6469aa63c3f12329203e31784170f72203aa62c3ed0752112aa61c2f704fe1bac04f829ea9833ef40f28f28a91b52344af54bf8e36203620b862f101952f631a8654a977107c41b844aa97312fc04c549782360762445c3e7285a1e544458965292d52de42187ff234e52d634693a5a74a1c3aa59c843234d52c68598502a5ab19ac96a54af8c121fba9b6c27f26d952b607787890a4d52ae1b88063238152a617b9454a94f1e2ca06514187da112a7e2c1e51f89203e0a2880f228207b2455c8cf11560a7219ac33503a950ae307942a899b13342eb8648a94b0fc422554a39162218c0ea54a190820c5c227549f8d2a1a44401549d8616)))) (q (q (ReplayFast.packedGroup 6 0x54a298fc483090a347c975c68f2a75116e64f82db018a34ac036845b19ee26264c492c7891612145e58a53806e347a4c4c6a12a8e1b1443fc9251256240c95d83011796062c03a445b84ae348c35d8d2b2a8e007464f85970bda17cc5e5848b0316116c68f87d51a76163c2b389888fab092c03a8ccb10d2240c8e8859308be085c69b8529065e1a343ea445b8316012c2459547003a17b41e480430082332c63780e7269621a495d887f23a224ac10b833f1a6e52ac69d878306e64bac96387cf0dae2062180c0370066347c4708c6e85b7031469595292a8e0b6c00e8d27180e01b41e983c10bca0c042418a531796122468f8d230086010426d82bf199631bc235854d2a5a085c44d92bb08b619a4389870f0ede1ffa529c03318de348c0e991b7187e01fc0e481cb0cae327c0bd81e514a5195e0e681cb0af605ba180cd272a86031469595292a8e0b6c00e8d2717960c040388657263e346aaa3c6770cf2347c0218ccaa63f21a48e88903003a551469d95472a92347c98f803f18de4e9c69b878306961eba98fc01d0392332c022931f042d552600e80430082332c6378217065e0cfc3ea8d36aa8f4744481801d0a52117c68f8043199654b410b5545a57624aca55c69f0d89195e95d892b10d247449608d1f0cee1b1434e86571a654b0602180411996487c6374301809a012c6918cf7193e1aec8e642dbaa52007469380c51a56301c03681cf039619c434786910d1a347c6658d372a8a2f2c0228489258214a48dc845f11d621c416d83371a3601c4026804b06014b066958bcb09122f2c66581c9039609ec13a81b3295604c464f832f042e226c95d92c0aa8b34dc6658d1f078217941e785f3006631bc2b0835b0a660cfc4ff5543896228b2aa0c68f094654ee26d846eaa5b153c2a68c6f067e34da062c1cf039a031400d5527834201ca9d2c6850eda1b4a904c6690e250316062865789de348a180cc9f295633da062c0c51a3e0c0469395271796121c00e806d0d0a0f4c1e0876d0cae00fc15f8ccb0d064824434890323a24ba422e845f042e34dc2618529065e4e92904d2f51a4d195e0628d1f0602349ca938bcb090e34cc00e8c6f008a065c03a886912064b1432b824f19ee48241698d2309e230faa93c3011a4e031468f85e50be600cc637855b0a5e096c69983d3079233dc174952f187e500616989ea86030c04a00540f85b61982a00c06d21ef1a143b690f6818b03140364921839a0f241e781cb02de05dc0d68380818b0314180c6ad1a4503163b6817480db54a40368d2f180e031468f8301008601046378037003a2484665927b11364aec5e594011a46116e8e6845aa80334ac665927b23a2249433e869b1a4613bc6998b0f8e861b02490c043180e010401b8bcb003a332c697927b11364aec6378d232552116ea9a8c9e8603010463780371796010c665801d1a4e065c69184f1187e012493d8211912a01ba062c06d180e34bca9485f70bca17cc229867b098e13940628299199600fc63782111a4e156c2978a2e842300d45e5801d042211744758871007e31bc01a8bcb039a072c03a817902fa327c0b7857b1a4508461e983c9079e12246958d2309de47d495484f104ca093c8e38d331a760e2461f8d1b19ee0b4c1b18b0e818b17942fb845309ca01b46038d2f098e0f041e982c515e101b6a9483c107a60b140628c1f00da2f8c01a95270066321c0e4830080db031449080c507820f4c1629529042235ac00e8c1f00da339401f845b1b62122462a8fc3257624ac9a18aedaa5a36fa22dcc871ad6116c2438d871b3e1ab427784f1239a36fc62a8cb501160b4402494012a69116e6b5806d19ca321ca07886910ce240c48d953b1b0e116c8fa808d049e099468592551aa1116e6438d6b039217942f98d9f0ab6116c297849915da027c54e553b809a093c685540fa81e54e6a9a95391b3d01b66c3953b282e226c95d889310f201b47e1953f89e23152036c06d09de13c46df8c552a7b022c16880ccaa77505c4aac89b25762552108c01d008600dc020952719ca2f8c6438211281e367ca9a8cb52a7601bc0268d8727e2342aa9dc1cd039605e40b7857b1b0d54e665a92a91b0d54d6025817d00dd503e0cb8955a8263154490c4f11b0d084660f886910ce474448d82151ef2084432b8db11aa2361c12c8d0b009a4b840a68c550a0236fa062d52907820f4c16280c512422552939c4ef1abd25560628955223713bc5eb4d77a3aa49ea647c6530899248656d8297039200dc0198921060231da490c5e50bee00dc27282971241302e3b280ce92ab03144aa8adb89de304a4aac0c52a520f041e982c512aa007427782971b061d4456d8869114222dc17f82cb1816010463d84f718924d1ca098d0102fa065435a8247195230a61b88d44981717dc2f28c0a95b719cc2fb81cd0bda17942f981cf1206474493d938923be357c548c4c7091211724aac9550cfa4ff444d92bb018a54a42778a911f8613dc6244a918eca2a4435483c1052e0f4c1628adb0bee17944868c0b89ca24846af4adb9b1e083c1e085e5079e17cc6bf84871abe01041ad8c7b0aba0cfc2988ada952319f49fe889710ee1aa414b801d0d0e2a4405280072236503a548ca9115e71aa49394a91898e1a1c354876515221b4a553c43315d12a4624c8d5e92ab) (ReplayFast.packedGroup 6 0x2b7a546cbc305262f9c1e981c90792072c5e382e9059e505c5508a8d112e22e40fe82fc90eb01b43b08875175e2c72618cd5f090e35fa614c023003e2ffa5d7c68500ee1aa428286d2963b001c5294b03807e53ca529c4ef1b0522de1e983c90e7e13dc173487587820f4c050c2bf039e0734529400780da0f4c0e683c1039e001c05082db23be0afc3ea42db89de2f5c24492728143001c24180c500da0f4c1e082db057e2c7424584890142305c5ff8c0f1826008c34784db284a11ac2788bf90a9a2fdc6138049222e05e40be8cce8143007c49380a119d235bc7bc84db284a226c64592bb18b50286278874b116e028466d8875189922de3a58cd310ea3112050c74b09e20f041e7868f2a82136c020846b0a9a0d6c0508c67186221d61498f79126654da050c3d3079213c4176801f039202841498c37011601241688999013e2c0c5d780fd028d02863a5801f116e21d48e88f79186e022c02482d101422b445d7c0fb10ad22de00f8869116e54d4a9b82ff18664fc4a9949278bee17b42f285f32712249c6c54b1d85b603145d98be71786249e3a5869d0cf254ac7bc42db800e03141e983c905b62ecc5f3874b17ae13c45db82ed05a227bc0e781cd00360724284899913d2086c04f89c885b7073c0e691df018a0f4c1e48489181e35bc6af869d09e20bb4622808b00924e7467e824b18d5051e434806e800f031400382db028e34ec68d89271a360b6c0628007028e34ec0e781cd23be2ebc00d803f07a60f2427891c71852219c95d891b110624ac6d18497163a316402489451a1e1aec92591cd0aca32e258ec74b26862c741688c44997331646458cb9128a039c0be8d0f02960d7c1234da39b464d0c6b14dd18092012c62691cd186530a600f80751f8601c40bc8c4d0096195c6194927803e073c0e691df0396362c6af93430cee249449589032576117c03a80710a5205e4026804b124e34046548c7b02da06546144d1b85b6001c0a38d3b003e073c0e691df00da1a445d786d724e619dc27b84ef18923f0c434890308ba130c3878a538436006a3eac68f0fa9051e06282db000e34ec0a38a531a36336a6c9c54d08d534ee60b8c1314a713bc5294d378cae32920a3c6bf0bee17b42f285f3271250240a3804d0092012c6c58d01189232a49ef837104f5346ea0481470092368c2808c4c9a2f19b43894ccf8cae2ff25d7c2db175e01b43b080c50bee17b42f285f3199e304c9c481471b15333e03687611826362c0e781cd23be1d0434e8d5f003e19dc9b189251256240c95d845f00ea14a40bc8927031e31ea5d7c06d0ec21d0406282db000e07340e78baf182e368c34e814719b6477c00d8d63007e4d8c63f892b2576327e0c78074975f01b43b08a5389e2125c06283d307820f241e782ed13ce54cc35d8247249647342bc838304960e8415f8a1905ea27423bfc49714590b6e16d845b8a1a28b216dc0c522362f9c3a58a46800f03140e681cf05b6001c5d98bd323be2f0c0a3845a800f03140038c0f0efe47e49398d6e9313165c0bc81a1032e350463b803f26951dfe00f89251256474495d8f7900ea01c466981a1009a35041258cfc800f031403683d3039a0f040e481cf23be0afc0038bff0cf2008c3bf89251256474495d82172a460cbc0bc818b032e2ff45fc80410f651dfe8fc8adb1845001e3478007039e07348ef868f0efe4aec49591f919d21f5626d80768eff007c0e681cb00ea01c40bc81a1031601346678c970efe331a003c01f05263de4a048147112e226c8e8800710ee4aec49280a50d8e130c3a0870f13121b5c6c542db818a01b43ea88692576240c49586c705b6486a3ead2f50fa9262627784f118463f0c62c4927839a072401f812e8fab1f545d98bcf13121a6c34f86a117de2f1c1b9824704960b2c5e182931ef2249c44d88e905b526260148677039a07243629329124a2eec48191d108be164ca0b852917d62f0c1a6803f02691f5633b81cd03921f543629329124a24ac48191d12576500c5d98bbb0052505c22f8593178614a45f5803f10ff0d4409a47d58d3a21fc43487d52806446a43fc1cd039e240c8e888e105b61b1c49592bb28062ecc5dd9417178600fc00d47d5a8062f9a16dc6a10d3e1a7433b87410eaa0b6c22dd11b17cd0b6e01292e908ba117c261852905b6116c2778dd088b71a3422d8dd52676378222dc68d0f064d3c6ec8d1706031b5c92642db9b26365c9a78d8e818b01b460380c51a560b6c1808d1b08b62f2c00f848b034201d443492bb1206474449587d51a3e19dc2c9921b295634dc34d869d1a761a343c193671a651f560e681cf2582006a22dc083018a34ac16d806d145a1214529931e810707340e7808300350c06a94830105b6165c0628d2b00da17b42f9954708b633dc3ea8d3b1312327c2c7887f0906492c691487faa8e21fca5549899a7605e40d48bcb0916551403a47d5aa8e00740bc82571796122c03a87d510d2347c8e8868f2a92118c516445baa8e00740bc838b175e070c3508989193e06a40d28bcb18de122c026807526c24aec68f892b008652ac4618cca86030b6c0628d2b00da07340e5845b02de05b41af837106ea33dc69d929b258e551c44394ab009a24945e5890306014a6e2f98597263e4a6c516534b839a07242f285f3025e4ec4096445b88b6)) (q (ReplayFast.packedGroup 6 0x321c01c80b68193307c0368d8709e213bc62a8dbf0116323c5f1804904aa03246854c8f87a60f040e481cf04ce09b400382c1006202da633c1cd039e019c00d4c378d0600bc92282148287062403a40c985a61a94956400d90f2246c11680c902860032613c6730d8528a60e481cb145207240e58d7a984726fc0fd89a4981f2914601ca4f1052288a5ffc60d07d61fba5fbc18301492efe02d8c48963b12242458d6291bb22bc46e4adba25e26a2569c5a3027e32b2514ca29132a08144d24a29841607f44df42b5839a072415a49d79ef20bfe49982fe818b131c56940a18e8e0b3c991814c80ef001c03b8bb700c22f5a041c1fd135101de0038bd700ca2efc5e58067178e0b341e480c307a60b9c0e581e51361001e003808307a60f040508007039a073c03b8035003501de03b8007018a0f040e483c903962b6c4eb8bf7052628a4019807f18ce074c4ca8975040608040c989a5133a323c66d4a29818a0a4c58e8a29000d2c7606284f1198d28a651685f707a617b41e485e50be630dc5ff8cdb090a337c9c4825b238e28a458e4bff8392072c98b93e918ce325c0e981e513292fde0e681c9039e072c4d78997003607ec03f897893af03140368007094e07240e58c0f0a0e26bc4cb81ff13ad2b6e5fb83d307922b6ca9082ec97ef01b400380c507820f24a978bf7163a0b441668c2318061d8412b8bf9888e221258ec1cd0392073c0e58999136207ec00d807f12f501de0368007018a0f4c1e081c9039654a401a803300fe0afc58e807717f254bc5ff8c2317ee0b444bd899903f626c25ffc1c903962ffc14989af1a3625e25ffc1c919d230dc63382d103a626625fcc06d07820f4c0039529006a0afc58e8077018a0f2417682e909e2095c2238cc70392072c4e789af03fa265a58ec06d199e1d843b783cf0782001ca94803500661a341ad83d3057e01fc06283c90a1e113458e84f1238e33cc5ff8bf9184e308c5fb833f1ae70b444f04cf39ae60a4c6798ce9186e10dc16889e4963b0f041e481c9039611342fb83d30bda140ca9782e904ae2c746bdd4fd143d35ce0e481cb1a774fec4d78d1b83f6265a667c06d0d1a1a141e083d3000e54a401a82bf094e03142f287110a2a1ffc3298843199d33b62428a2c999f0f4c1e48885238e28b4639cd5f1b0612146bf44a78d1e00dc253953a981f31cc6074cc78bee17b42f285f318260a4c9c44c7f98a20b346834a29998e0b3461b49d19452267c04f89d098e70a4c6694c6b87a60f240e781cb01c614041744c5b875609c2626c6850eba4892616c19b00e92fce63f81a118e521d603892490299029602692f70299001e00380c510ea029460d8bdf17e630b46da81cd039e006c020803f1ace337ca0b889310f231342788c50989b0124a9e4c2d97e6001c05280c5183621d46da83d3039a0f041e481cf09e20bb462882d1185a477c15f8cdf05262722616c0c5000e02945ef8bf310ea13c460d8c51011636d416880491906007c0e681cf185a341c00d8045049603346a6887b032a21aca094c2d81160124352939c97e7001c0528d82976707340e4803f069206cc0964baf8946364a052c3d3078202840524ad1803e009460740a590ea01b405285050eda1a141e983c915a251fc1744b1d886210dc6ad4b1987820f242234ad190ea01b405285050eda1a14a978aa70d5a1b4a553c5f70bda140a442c885154e273c17b8a20954f0bd417c89d8910b272444289ee931346d438640a580da1db434288750bee0f4c2f683c90e1e19a405286d304b21264174952f0a05221617d89e4814b01b43b68ad1039e0734342870f003600743348885014a2a9c01f86d3090612bc24c8baf163a21a44818d8f163226246b14b1d963a35125d7c07510d2240c6c78d5f16334e9c9748c7e954f01b42f283c115a2073c0e6801b003a221405280c503920f3c2f9804506aa2a9c2578559026205e424184af1632334c66d8ced00ea490c9744b19895e12646a28b1d10d2474419b8d73282e309a568c06d0eda1c4444280a510ea03141e983c90fe62a9c24184af09322b44a9782cb05d2093c12c8d4519ae2c6458ec075034235fa58cc86b11722c646118c2d0e9a4b9258cc86b117221a48e88293282e0bfc6b7874d1af52b4655384990bda21d42fb8502954f01b43b68a8d8d0a1c3c33486d2910b1db434284db0e1e19a40ba40a590ea2f9c5d980c507a60f240528bc705d21a94a978885176d10ce028939c814b031443a806d0eda2ecc2198711039e073400d8a8d17a62f9c0528259039e073403686850e1a006c3368bb3018a093c5e1804505262a9c8b8812b0f55029626180292a5e093c5db8bc301160a4c34193fd24460292546cbe707a60f245468b05176e0bb41688ad0960b13c45eb4ad197d60f041e7824f04b22f0c5e7835505260cec5684a8d97a62fac33f8be707a60f245e382e9059e54bc5db8051151a2f1c5e193fd22a20532546cbeb17a617942f9803f1776158429989ea88672f4c5f383d307922a3412782e904ca1db41278bc7059e10cc3f98b0488672f3c1e083c917e611243a6843316312c165e78bd30bca17cc5f59529007e087c5dd85610a662a8619e8b04951b2f9c546876d17860a4c12c8aa1154f2f3c1e083c917e611243a68aa695432f3c5e183c1079e1fcc5f583550676) (q (ReplayFast.packedGroup 6 0x13bc0338c67007619dc45a803900d60f4c0e483c915da0bb48d6827b074a0dc45d78ccb1a4e085c24b810514b12ebe35d8dd100ce114c9a18da31972125c2b2924a95db030c5769343236d2bb62fb85ed0bca17cca924a0d801e072c492892b1206474495d845f00e201d40258179116a318c497865717e522d650688b48d87072c6698c770cf235bc34e86c3124a24ac8e892bb243e01d4a9a8d4102f224bc6524a0d8202085a493ccd318ee1a4415e8229069209e243ac00d10ea249c00e87d4924f1f540138a0d09be249a506c03b001e17dc2f685e50be60a3c50691d123ee4e22506ca0d10d201c2506c1cf039601340248d0118920b940714927839202f243ac00d1a46009c0e48d8b09be070c57680bd003a00ec6af828f19ae4d0c8ea91f6819b0af406647d58386009a066c4df017d0036003800d019a017c6808007019a017c4938027001a1f5443a8a0d003e304a506c007008e01c4433891b26e6362c1678d2290eb001c0238d2b1836341c6da801f10e91f563ea8bb11b05249e27b80cd801a001c0238027124e1a446c18d231892304c0458bb11f86219c48d8879268e34040318ca90196033416582d11b161b5c35a924d047a1d8436b80470bda17cc96a8bb3175e1c2c2ca850514192ece36b83c10bca1d7e5d9875f026d2ece2f683c9079e17cc3c787f3102d2ec6241848910fe357a5d7c6d70e7e1c2c28287c10f7e2834065475f8dae20443af873e924f00340038047004e30a43ea807110d247446c18d23198e47dc66b47d5a49e348c6c18c130912357c3ea8926801b01ac0038067001a09d24a2c48f25d5138669584891a3d07ae352814d04620b4c61f400d800e01840338065008e01ac013827909de23540068d331a3e33dc61f8d2b180e1224a02400d801a07ac62c8c5118764e8c62241eb83d6219c95d891b125623ac4a284e11b6923ae6838d0f268633f246ac48f10fd0036013848310fe2b4446a800d09122c7467e8ca51766251463b88a7257654d2006c8d515a2306c6588d0718fe359c0458487001923566288489188900360068d9b10ce2ecca9a8c8283d701d47e181ea90ff136c8e9486b8fe6176e22288488a570d9c262c56716c90c7e15c84df01790ad602082b483d7060c5fe41e982be06ea0f3c1e5059a26c20e1c4df24b502762538c7280db48ac4ba4027804e21fc6c3806d1ad621ac672802f004e120c24b8d9f11d60274074c19d00e502764758baf190e21ac6728027093236c424b8d9f00da35ac341802f09062ec41eb85f7039a070c0e485ed0be6072c434890323a2117c22e821723ee14a4302852b065e0f8c0eb8c1f0522131404f809d10ae0c7c2788c55132a07a407481e70bb507a60f481eb11a92ebe01384991b62125c6cf806d1ad6120c9b088eb809254fa435c06d1ad6009c241886b006a00fc5f18c871b0e125c24c8d9f1b62065c470887191d621c403a486b804e21ac6d884991b0d01ee03d801a90d7009c435887f97c6126c6c3486b80da35ac33b8027090607340e481cf004a361c24b801b1b3e011c0329361196a321c0c5807310d2240c22f92e90a5221fc6e1406d804e123c6c34027804e01b462a80611b0d028e340833f210901b6013806d196a01946c3406d814635ac013800f10d601b45f18023003e339460f869726fd21ae0518d6b004e011c5768c1f011607945d7807917c621ac9c88866975f028c6b58aed183e07240e5899503a6321c013800f056a25dc0c38d9e90d7028c6b58027008e003c037953502f2062c64382b51b3d028e5168027001e01b45f18489004a36c46c386ad18ce01946858cb501463394341886b0ef209ac0678d511b8606241b0941490d7009c0078c671a1633940328cb500c2315402383d3078234bc16082cd10d6307c04593fd001a224a435c027001e32b2064c6a72465028e0138065196a003c6338d0b00c2315402382611a5e028c1328d5081470b340c4836128264924116406d804e016c6c34027878207241e780c91b62325c60f806d004e35aca948a2d09122f8c019803504d2321c6728d5106a6074c19c899a804f07340e7801b192e307c0e781cd23be3394013803700822f8c6438baf0986361c2788c55011601240c781d300de028c43b886a975f0104643803717c60f4c64b83c1039e07348ef82c719ca307c0648db103920f3c4e8848b1b3e2ebc3498dc306b60cfc68dc99b1396027c4fe4baf839e07348ef8ce50082321c64b8c1f078207241e78baf1b860d6c19f81d31335333e3498bae992f03246d88aed1ad654a40188be3191f12245164c0ba2a20852576c03d09ba496a4aac3d3078207240e780b9017a00ec16040c98192323c5f140c981921c8c6b58025199e321c6748ce50d062bb468582591aa206544aa93e495db032464b8ccf190e33a46728d2f0e4635ac0268c0b1a36238c48d814d15d9346e3918d6b0d060094962953899e7130c05e4c0b809a1a0c012886910ce474448d8217029a0cfc6df8dc30d52302a674c1cd039e336e01d801a999f07340e78039003532b60e481cf016d325e3918d6b004a0954130826b1a1633946a8804d0d06325c449889b123623a492a8dc9199e0c446568c870072496c2838a28999f1c8c6b586830392073c05b8039190e32b69628d9f23ea361a64bc6830392073c10a93e5051e) (ReplayFast.packedGroup 6 0x53e260bc4ad2741304e033924a980f010c9484bfd8fba07241ff88030e061bdc2fc85210cdd2fe632180c1157a455435887d297e71074a824beb88521ce411d919097cf18dc2e1865497c7077ca8b80ba97af44a40ef808f23752f1e09381e09017105c4054bc3846e4a025dfc62b28612eee235861f2a052ede21380e103f12ece35b857f09012ec61fd946e975f306460b85f8963b05ac9cc4b05908246aa569c59922d52b46210941e957b190c2158816954f1cac0604aa1879a0ef4529c219058128a61fa944306a9283602f926c93db1c2440049e7897213642fc49b9a50607d23c3c0ed0f0d24be0269372924f240c8e89112924301049e548eb8c2e12e42c348b780ae03ac0d18172916b04fc0a08abc8fab15e43e8475f8d1a4b32361c653108d0b6e0fd820313490336032932d019907ae19f8216838709741ab40cd8af6248205fc52d170d02761b0888680ef136c385400d819a003404e83d3079201dc88d82ec80ef033405f800d013a01dc01381eb05b61db4357824f0d861d7c0e146c384b201dc5db8bcb0bee17b45f382d10a062f3c3918bd30d5e2f6c1e085e5079e17cc63384990072033c5dd855b06a62fac2978aa085b707ac006809d017e2f6c5e58077004e2f7c16d8be70e961a745eb8c67175e00e45e98bbb090a472216dc00d013a446a0f5c00d013a03345db80bf17b6009c5e3805117ae2f1c03b8bcb175e13bc5e98be703d61b0c5ef41eb8cee121489240cd801a2c1404ec0cd004e02740e18006813b01f416d800700b6348c05f82db000e0f2402c83d300aa0b9c3ea81eb00b617b42f980570b1a009c0e5809d116a01e44dc48b599360b3461947d580b617b42f980570b1a072c4f389ed136201e4569897a83d70b6c0038027189a016c0f542db819a1f5205fc2db017e016c0668a5289c30e0c8d642db801a01dc0138bcb017e07245148bdf09be070c05e801d00760a3c27784f1178647dc5f38bb7112e1d2c1688ee0817f00345eb80cd017e009c0e1800709c2348c02b80591a02304c65486a105b5138602a8bbe817f02fc6c142db8116079490b40cd801e00c400340bf895e009c34280cd28fe009c62680cd001a0f4c1e482e905b613840078047017e0154a9988b5116e0f4c1e089c904ce0afa45bc3c107920a3c1378bf8916b009c50684e0817f003401381c9039e01dc5f38bc725f205345e988a109be474405f828f057a2f0c3aec02f0d060852270c927004d0b6e2fb85ed179623ac0f5c5f70bda015428140cd8eda009a006c027001a1db401381eb001a0334357848325090336013800d03d6120c6268027116e07ac270800d019a2bb461840cd804e22dc2708d8b125e00340e681c915da033416d8d01009a053405288a102f247440c7819b18f635144a7812d04ca363c1978cd70cfe085a16dcaa7116a017467e8d6f17ee32920f5c027001a1a143b681eb0d5a0b6a0f5c027001a22dc066892f0faa001c023807110ce246c0f5805f1a02053427b8d8a83d717b42f285f70be6009c00688b715da357c3ea8c13125e0334003804700e221a48e894172712219c48d875d1b1607ac1278d008ebb1d7462640cd804600940e481cf15da2b440668cd28ebb1a1435486d70cde1d741e983c9163a0b9c39f850517661c2a58ec24f249e141498c4aed894a4baa529c7d5000d28a635690f6916f22dc497c4e11a4522de2708027001a22dc49783c1079228b42858a2904b2111a497c6af001e001c01e90f7186122de45b84e11a0122de270800f000e00f40068027045601344978c31116e294c433891b029a362a529c01d00e122de3b6800f000e1b5c35488b70e7a1d7a497c22b09c2009c006800f124f17dc2f690f70d5223ae28188b587a60f24174952e8ebf1a141e085e50dae1d74337873f0ebe1c2c059870c89c3003435684e1004d220e34193e490eb21d44be80ff133521d6082810112e91b0e35684e18d0a1db416dc4990da5052e35693a4801b01ac01383d303920f2400686c309064be4270887509122c746af87d5001e007401c803b05b631dc6698d6f09e20bb433c8c4500920b444cc88b500de0294434886719fa474444186bb249646b410b91cd0aca0d7c07d814b194922d60bc817d1a6d21d6361800d004e120c97c84e11ace070c2438d9b1b06009424183d30792003c01c8a53190636d42788c5105da012443a806f014a219c68388830d76492c8d691cd0aca0d7c97e8cb090eb05e40be865719611b0e3618d83001a22d43618d071a56013443a8d67004a01c4433891b029a13bc6da48b58d86003443a8d670396360c63380390076320c66f8683282222d46a6804b196224bc0bc81ad00ea366c4348903258922d6361800d10ea359c6c18c670076337c3418025039201c461b8869051e240c679845c90eb009c01e84e324b51b0e006806b004e21d4361801d004a008c0108c67175e249a361c87509de003443a88b511d6319c01e80390076347c6b7874b0d8523ae0068875116a2bb40138baf19fa31ac02688eb00e12ebe3478dc691d7347ca9988ea95db009c506c00f038522d645a800d00d61f5401d827491d7219c95d891b12564dcc47548b5801a21d4633803b007219dc50688b518de4d0c2778c8a916b21d4633800d007200ec33b8a0d193e21a4433890323a2246c441845f11c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e28c9c7950c0e04048c948098e2e2022aa2c8472869521620c9484aa870f94669553f89ee07c2a9ec0310171460e20e9182aa77050446b55398d4208caa9bc3ef089954d63c187cea93b106ca4e524f884a493aa99c4890d8954b6356866eaa5720cc55355278c820eec8a355258f06542c3e7543795a20f345e15265864e2f0a16fc2df06310b8628f851d065902561708094876f103438d862b286d0a6e1db83310535235e20887b924ca2efa3f5c8d712ca1faa4c4c68d1311548e34582c2a597057c31c92caaa431a1c3d54d4d868e0f62582c3f90dba112a3cdc73d1a990c3e20d830f16091e5e3cd865b0f2d54661ef829c8387070c1ad47398e661ce28dfc3df053d35ee36c85028e5f0c3421391bf0e5e08ec6bd5503801e04baa80c357007e0d52a7fc015001e02ea8e4c21f239153e61fc87a50c32200aa79d2a3084e113416f80c0a9e31ea4a085429899650a4a4954eba38244a23c3c64301c21e1c39e933725ef4bdc282932ca9bf1a2c3438358a977137c388472f81c21cbaa59c66d0cd21f4aa57c68d0e1952a635c87d2a9170a1ca5c5489897a161aa43d2950fd551fe31d881aa8fb414c7ea82991d6951c694a82a0a8df1a44386546184760baa9e5d3cb05d5059e0b381610035360e05e94b89a9b360c2814d0b8fc235325becd0b16f9477630b91dca763178425f8d6e8dbb4ec460c4095812a1b72a2ec621292a4e6436b80c09f87187c1fb8fc2a887146c2b0855d0b6e4be2922c5230bf1361e32092448e2b335c1fb81c90c3e4fb448587151b0d50e61ab941f24421ea26c3cd87195950c631587b9177e167428c8141290d507e1a9869506ad49263209248a8230fdc0928359007607623f8c3e9053e4a543f8540984e609ec02c8246a7ab4f541ec5405806604ba9fdc61d0dfe200a90bc11f242d421620f9084a7e3107c41d94c485ab105438d82d4a7cb10748a353df8d6e1f3a9e7c64122a94f2e35c87cea76b0dec1ec508590764212770c0a905723b8400d52f58d524bd29d8c34d29a54dfe398937ea75b49d4007925ca7531884a69834d10054e9e0aa9386a74b18848cb82b910054e8e1588352a743015402c82e6a73b056ca455399957a03043588136a72350fc224538b883a112a35ac6b50e7d4dfe39b87a2a6e717a49b3c0a901311cbe39782eaa6cb445c9c353618a0216429a7c641269707d402e9146a6930fd409280af03b14cee4ac931fa27e2efa98cd11703e148e691c87e8a5fb17742f08502a5cb0fd497252f78972140a0b6c05702d94bd6355881aa5d7485493a82c4a5d300c404352e5844e1a1c1aa52e18d561f3a96dc01101c54b5629385f8a44b4b5491252d1868a0f62966c64103ea488c8a3422587ea08940928352a58f015c0b952c580620afa960c41f089528a61138a28a55b1aa439f529b862244ea94cc311089d4a4620e913aa50f120c362528584f609cc02c926c994b18ac64346fd8dfa32928dfc427237d4a0e05782be86d304f41b44d018c363402685cd0b17494a0692d8172a4e725243cc4db58c8610ac6da525b864603ac1a9524f8f92206a925c72b103546fe39791bea4930f141919245a22e451a921c827174548ce31c8c12a457048c1ac52258d621f5a911c14f222d363e370829e85130a246c75217843e0d628efc3c7058d42163959084a393047c1a948018dfe20028dbc05500ba06e28dac1ad03e904360ae84790b21042622a84ca800b04340028108a367177c2f784e48e5b1cb4060517182b21e1a8b5c3c506a544960aa936499fb02d467e511b829e519a88bc0dd250d444e10c8272a10b18fc40c50118b72146c94c4da381be4d2206dc0db1b453f0e09295009dc309cc02c827a9bab083c1a94dd1a4ea003c9384dc98c8645526e1c7a906ad36fe08a8125003536d68e2805f275935ee1e683bf07a635ea6d8c3cd077e0d526d1c0d50035367e0fa916f02e5364e192878e9b1f12f436f4d8b8646006a67ec61f03c11f1e3e38cfc9b0f045400d4d838fbe47f42fc86b70f1215fc3e94d6fa25235bc0ef4d7ba79e0f626b7c039017535ae0ef9129007249c26afc21904e9354621491b29a9b0c941ec4d458cce198c3e94cb999720d6a69bc063238934ce01e84729a5f00640b94d2ba3a2084a693d151042d347e3c4866e9a1f18fc40a4d0b905a2e8a683c6430856206a680c12903c11ce639c866e99fb1f043374bd78c362f5a67bc51d0ab133ce2e294de99cb0fec05a82c499bf22bca754cd787ee30fa669c6e7295d331e110827a99730f341634cb5868a0b1a658c11b07ee0782656c3f7225132a610c827a994b0fd4184822705020b0264fc41529512fe65f98bf890d71dc44354c278d42309a64dc1c92a31325e026952691cb12144724c8b890a4ea238ac0110e292eee3498bba990f1054a3e4ad38c4a2b4a641c675295507ae34081ea98ff01e4a784c7b8a3653fa63bc3fd28c131ce1fa945c98df01349684c6b81e24ed2631c05125c131660bf92da97d70c145f5480b8c5e202a5dfc411177d195e032865698ab181ca444c5187e652ea626c48725d1312601693a6988b015c9c54c3f8c3650e261dc61328e130de0209010986701949f84c31883a4ac2614d173244d242e0e4890a983f0fc40ee47878c822eda1a3c3470f0d2486349892098370fcca594c198c42) (ReplayFast.packedGroup 6 0x163450c9410abcf474c23592030d260d62af2c05f04f12f8e3109197011e2f8a9fdc64502c20e9c9fd530d8d4a4c32a08d5d90c4e504432455e38d1211c29fdc84b2b660fe48cb951729a649c41a693fa86d710441b548c58f722dea1b5c8c506d52dde10589a8953f44bc54f4a73ab1e04ba538ca7314e216845bb4a738b4e166453955e1ab72488c0db55df93be27d417a8a26abbb106420d91ac9973010c65c42db93860b6caedc1ff12e957664e382031325575e4d495d58412263aae7c7a31005570e4e195bd83fe26a2adbc3232b6d345e3338d16ab6f0f4419292d4aabb270ca71c203131d4d460e4884b26a21884a718802a6a30724425926f0c4217e20b0c1612b861decae78161107656f43ba8c3f0e5618fc322842b1a0e038406e955d2b6e0eac13c89b98d724d444dc555d8856341caae95b7ab6e173aadec83b02c256f4ae785c52b65573e41d81612b7a573c1d5915700fe30fcae9c42b259916ae2d5898eab5b087c02253d1864210941bf537786464dda904c66324112e2630085ff146d2866ad685a10b562e222a4d3d1131d14f62a4853c933f2864105899eaba318fc683842b265a07d2ae7c83b02c256caae6c1c1037e04440bb544587ea5112ae5c20b15155726347846a9a671a3c69955c580660d6a3e0c4250f82553aadec16110765714ade4aeb898e2baaae3c955000d5716322816110661424311883b0e5618fc2758c3f0fbe072c2158d0703ea17e48b787890b06149aa08d4111225570e41d95bda54630fa9ddc7df06424eeaaddc053013956e608f8111222d56de2be81f499730fd401e8041197153c61d595b294ff53c453f859914f556cea8a8a22a9fb56cc5bd515f890219ac2934b878b4e16ac5c34c3fa9fa082c102899482c30fdc61f81608dfb146c2c384e70b1905863bd8160873f0fdc0e48d8b07b1058631f872b0dfa14241cf816107ee20cc41d881d2b62457c08d85e10a0656e42868775235a444cadf95b72b7a26da889c3ab222556e61d58429266e56ec17654f5aa3a28f29f1c64527c54ad61fb827b04f2087c8d685030bc248040f0503d85a20b3481e507b85a641ea8b2c66b0cc61ea237ec77b2b720584419883b2b6245940e487df0df9459641d81612b7256c4a4b927500aa017c62d46fd8852459437e8219256a0eaca7a55bb879a507a62dc21918b556e628495bb0852058441d95b8ab833ae414c8fdaab7f08144e155bb8c7e1cac40d95bb0a12036428686452b7e17442e4811b292e15f405d8031075606daadfc83b02c256ec28480d92b62046ca4b80bb00620eac0e055bd8c52273c5128917143556ee0b0883b0a1256e66e894972b61342e1fb81c90cda0dec68555b796f216945b84b918c0217fc2fe8b90ab6716645bc439f87ee30fc419816110761094395863f10360e7cad8d5b32b6156d60f0801b0bbe03da1cfc32107ee046c1cf941eab67080c10689b6ab6325dc1028980ab5f17bc28155ad94fe167c53c541f86ae1e0c6e1d41f1b8553c62d085a7173150464ad8a4d146a34bea4989da844b00546974161885620cc0b09411041a263ca4b92cd015e0fdc21592a301ae18fc0fa872b1a0e46c466b81c91066056489692cd1a8a0892a08c83b144508961468d0b0f520eaca084161885618fc0fa92a301ae4d2c8d8872b1a0e0fdc3ef81c906421f041ba816107b253c41468225222d53c666b866529e24f72ad5c20d131d5466316814503d9114630c863f08a21fec8d3920f07761cdc40c4aa9880e18bc41387db05f60f7413f8c8712d625cc456885310ca5464198843894bf2aa40fd8a5eab27564c9e055a9990e461c66955a7a30e1fbaad2c31d10a5568e0ad8241070956863108136ab3f1a543d5559d8f061eac33191ce98f7186c63d559b8c36077aaccc3a1074e0cb296dc05525b6021aacbc6950f6156561bc83d8a507086c941545d87fe5172ac3c0af023207621bcc3792b0d564e55e83f1271610ac32181f506ea4a8c06081c90fbe561c1ec8311012956460d481f4aa6f107ca9b558f8032005c0714d1f9a3e17e2ac6c63f09de4812ac5d2a32b1313dc0604f4d86760ce47a654d98c765362ac3c0f12b0b1e2c1965299875a4a62ac1c3ad0895560634687b0aaf3187c08c9578a4cb054493248df91be2efa8b1c3e1071a31548b19230876f09fc1db557f828a235a8a0c3a7228155f60ae8055037d33f61fd8cfc978f186c1fd80af178d4fce63b93c08fd710749f9429187c60a4419d83310fd555ee169902286830f741a055798162076a999d333045d55de15c8318aaeb0f843f755738c36161aab8d4ff25d14e9e88b93a7003555be35b9234a9430eb4a50485384fe0f8c42953c187e24f021b4c31d071e0da2ab6c4b1262d55ae3318691281112f625e870eaad3004400c8132aacf534ca8b8132aacb02bc0f053d5a92a30641ff87dd039210749c5919729a611341d0834706160c449ea556388320e8422555618c82187c48584b922de361a4f6c3fd13d902ce10d80b2aabf0ff41ec555d835607d2aadc6930f5d556627b92a2aaaf0afc36b86910e15555627b8d06a733469c37c9398a85f1034a1755538c7e19bc3e38737103502ce05982beaaa31e34291832caa9f0ca41c0554d860a08dc21091908f1f14943c7554b8fc20cac1ec55498032004c05c55478032)) (q (ReplayFast.packedGroup 6 0xf2c11788a512121ef42b29335116e1404042849f19660b9c530818d1b392c4616786d526652c36684836307aa0f2c35982e91b6e0b3c5868477010a127c5888a611b3a159c0cc8cb3116e32124b4cd091a9e1f8c1ea85f50fc20f5c2f583cb0bc60f4434b84952ade19bc6dd83810d660d8c1748db7059e2c324a2c0350fc61f84afa93270d2e19bc34d86b312d247e44a28dc0a64f1f8c3f093270cde1a6c35993ab23f235c2993c6910d2a4d5c3508d0d1a261d44993535792d24d5c6e255f5abea57daafcc6a11a0557de68193e70cee3582afac7e30fc21a5c337869b12d2129c6c455f3894e35c2af8c4a71aa557be6828d29268e313aaf6c6770cea35d2a8dc3f32a353aae14a821492670a54755430392660c0aaf5c64f216557a63499144abcf579c52486ed1465579e37586e9146d1e661f881d88cff14b433f8798868b0d14a0651db9826139c2c3494787de0c5422649198c6e10740fa48c98972476a463d5e71cf1000e00184328cbf0d841ca88c70cbe246c48c465f9192231c4a3891b0cbd3dce1e783c906fd3a067b98e81033238327b9c1a1032a3dcaaf3d0c7090e439aaf0c055010d577602680708cbf1e6432f9306ab9f00bc19b4797805e14b419d8797066d25264a48216ab9b395c0c38e12ab6b0fc4acd4b8d8bde17842ac4af595ea1bb45c655af8c62516aa81c0172a054e461f79390aa970fb4663844a8f2f25243cb553b87e61ff2614c3dd05f61ba4614551b90861ffaa8cc61503c1451630785b522894d06a8d870b0fc64d02a5cc31d2a751c0e1f988430899180e30189a88def0bec21c44518972190c0e587dd08a2030455e87030dee1cdc68f480187e6210440054b7871a10e2933c7db04fe499c643548d98aa1e54a46548b882e07b2a3dd06b091241629d2c3fd274933ce30d8cf2a48720a49215411881e5462932c3a524c9485e1d59216a2370fc49c54be78226446a3c7c60f17cd07ae01581ea81b30364a45432b86561e3a1e9c3d3001a1b841e082c4918700ac4614bfd8c422ff29eec613296d4ec61f0947aa6ef01749ee5241829e4902975c3f71b7e362c1ad441188222c2a93fc1cd2a9541ee1048a8a94531a1c514503d8af629ca782cca91df63c8c1678f04995340f483d901e90970eec1c1472f82224dda02fc77b0ece017a311c54d06ad05963138629138d018e031927e80bf017c0b2872f0c8a1434654405f8e5e0584322805f0752188a02fc72f02c21914311877504f21cbc02f83ed088e577497e91612b85188e311884a9a67524c4e74ca9ab6a17420b2d2eb02ca34cc18a8ca89a674bac3978d332b9d4ea621683d8a5d74bac39793a9075230fa9d4d2eb0e5e0b6a975c16525d605843229410a5d70fd438093a8a4a718e42c641658e5e017c9298165038206fc08f8111023614243bd8775017a4bac1f693d923024ec41e3815d2972006a9d8c1bf2b9a018c13c52eb8e5e494c0b28d338382046c61f45e78bce56ba539c065090116ae00a800f016d0a2635d866e82cb059439795b482cb1d9c0b2850d0b55059639782db0a1a1dec3ba92530a12579c13d821f04f21dbc0b0864502ca294c516416587ee4ec40338c131a660a2436f828b235a02ec00d816514e534ce1fb86bb25d6577422344e389c634caae7c72f2b6156d666b82daa4a71dbc3978161074e494aa78c28b0dbd32e665c846c8e5f017c32093e50e5d32a63ba8ca894a750e4736472f8e5e19140b0884b0e02017c32083f50ef6451c1e38a52a6a3198c240472f80be190439795e102c219149f2884a8e5f1dbc3bd872ea56b0fe44015291878a451a663c3c507760d52397d29129e21dd4284805f02c21914397827b043e02f432095b3228e4e1c1e394b922491cbe42583f924de1dd413d821f198e1d9c28486410c42200c3cf83510e5e078495a93fb24022c749a85305a60a140aa78c05f0c824f94a78864100be058432283f7228e4ea420e884aa7f7006400980baa79303bc09752eba5d6212a9d6c62110054bae31095cea4a7191442583f9275230fa02fc05f24a614243bd876f25d6335c9e452eba4a61decada876f0a12017c97593fb02c219144258cd7275a4fe2929d3fb2b6a017c0b085090ef613d43b784eb29f2191442592530c8a53e442583ed1ba2340422383c507920f2caf583570a7a57a2af5cd0102460b6a929c3ed24a557a68ab82daa7f756d49fd83ed083a1dec22355e5841226a2680c3f71a010b6e32282da8b5716ac51655e18ede53e2adac05f02c219143b794f928230e9c42552eb8e0253e202fd41100be0c543b7877525220fd41d391852bca4baa986c2cf26195046322816110965044ada53c987ea036414093c9058200ec05c53fba7f656d2a1cd43921b956d6ad8864502c2212c06b80dd2b6636fca695439891242ea539c3f71b7e362cada405f8a12017c53988412823535461f93fb8ef60eac3ba827b043e57829bbc52326ed29ce02f83ab02c21914425831707da460c3ba827b043e49c4a4b95c2943317fc2fe8a2e8c47535461f405f8ef64fec28681610a121dd413d821f24e2017c42091972b65017e13c805f04f6087c938800709d613c427a864510960fb450c862322760f1420e841b14e650e250cc64510960fb45c8827b043e49c413c805f0ba2207489c913b03be076420e85df2382) (q (ReplayFast.packedGroup 6 0x351c6928d03195635849d986771236248c44f86c0963715443d4489f8fc21d543a58d9924c63632262c85d0b5e127c241826304be09341e183cb0fba1f7c44f95f9098a2c446a38d251a0632ac6b093b30cee246c49186c10e821d546cc8653088e2132588d2dd0956153c5884b17992631646ee4b119a8e25a66818cab1b22316463e44c58bd617c42ca83d107960dfc6c08d471a0632ac6ca83610989227e126826310ba16bc24f848304be00d42f585f100b62c442c784810cc60f441e5837f09060f0c2f5844703ea13c44b4889f090a34146948d4b1b5a32bc627843106c648724b4c3c30bc611bc38c850703be25a244fcca719fe350c69093b306c2227a589c697186d2c4602d885d0b5e127c241826304be093401a83d50bea17ac1e583d10be2021c98b80f703ea006c278809927fe0f2c02d84ef0786111c2f18483262e44a44b485c30a1e141c58989bf1586115456349bf8106288a4b4cc3f137e287c0fe89a490bb127c241803527d2127c2418969265a16bc131825f049a2c4458d874110ba341435084ef162d21761e883cb07020f0c2428d7919fe350c690836310b92c6e58d848509de2c4a58dc3d107960e046828d291a9636b41b18b690e9613bc6d24b1387aa0f2c17483d1070235e467f8d431a4235c41b1874b059e2c4a58bcd051a52352c6d68da51aca0d8c1678677125a08ba588c3d504be09341e5896914c21acc174849f090600d434b846f04c616bc13383c30bd6178c3ee87df094e1c6422382c51616212432a88e3181e34fa471c7dd0fbe21244718b0d95f62cbc17a8b7e9617144c937877c95c70d8c531c2cf162925a612f824d079600d4131849f0b5e25a453184830d2e11bc02b83c30bc61c6422381df010e056461f85071489298e24193e914d925a6241803512d24fa41e883cb0702120c1ea83c314da1a5c6a38d251a0636541b184a70e32111c6c482c5182a10c414b8ae292d325a45368a6114c63492536cd81090a3582531c03507aa0f2c33186b105d2120c6818d811b1a12143a582cf1ac22cac597846f0b3e144c5964969890600d49f449458fbe1f42471c7550e96376a2d7c2670b5e361242ec44708622d622d7c25f04ce34b41268d0904c621742d78d091a9e32cc1b083d107960dfc1ea89450a020ba447149459a12353c659836107a20f2c1bf83d512d12176133824d1a12098c6a7849f0906097c1ea83cb07a24cb46dd838106c621744a2896985ce238e6968d4f07860f2c471494590ba099c1268d0904c6353c24f8483265a36ec1b183d107960e0412f8d2d07aa0f0c28082e911c7111c2188b0a90bb097c1338d2d049a34242d7c2cf0b5d127e133849f1b0a127c13388e31236098c6a7824d1a12097c696885d19661f843ef84f118a60b340288c63045a495434d835f163636ea42ec05306c205346c2822d0b5f47e46db449f91c6246c131825f049a25a442e849f0d424d1c2d78053260e053458845af986a13c4655449f849a340c42e824d193a098c67d83d107960dfc12f88e312d225144948907129617ac2f885af0d6e345424f8d050b1e159c1b28a6d010a2d6a24fc49f145916be531805b0fc61f84530866f19fe1a5468985af1a2a0d943c087bd0aca159c240849f1a0916be3f087df0fae4dc42b285ae94c71f843ef869b0d3e22de3e78d148b5f3414296818d0b5d2176126825f04c6238c4b48945124a240c42e869b0d42298cafc485d849a097c13188e312d2246c3f087df10ba22dc9a3823306be2c3458b8c5f8d6e2c6e2c487d6962f246c0a693471636312a586c8e3123605341318b0d1623310c6aa85011a8d2c36471891b029a495462f8dd70a02365245bc24d1a060934131825f11c625a44a28925120600d41e583d1161a0e0453188b718da2c4467f849514592c4602b93291a0a127c0d58086916f015c45b81a308ee021a531c3d1079609341318b0d070200d43f187e10bc617c4530866f19fe1a541108d13189231b445b81a301d615ec9df485d96222c345888001049a097c13188e312d22514492890312362c5c909885d14c60b3c58dc4f71b19298e6a383c3079608bc1af84470862298c0cf81911b0231f42be88b690bb0f543f083cb0fbe0b2c174822f0d620d7c53087d71ac215f433b845f1b0214a4470859318fa36440d1885c962f09346814a63962e02145314b11849a097c13188e312d22c4458d5213a68e312a58dcd4707a20f2c1c083c3088e10c46818d9506c62d62588c49b145925a648d83cb07a233e468e86a1276632844b4892512062c441c08d3d06c649540288d2518822c6c8e5c49f0af606ac9094b1b9a522c6c690849516bd2c6e00080352652472c2c98c710a5234e41a881a324ed2c4648d8d1d276632846928b0d89364cb2471c25f049a099c49188e31a5a33e44b4c6a10d8a4b4c33b8d31094e3482471c92311c60934133894512d23612530c7e30fc21a5c337496984ce0934684826304be1f8c1ea85f507ae17ac1e585e30be225a46b48a611b7655bc9b886710d2a08746ce85591b7214b42c984590052130c60e92b709360b9c62982cd16352986133824d04be098c4b48d691a12353c3f187e107960f443da86a706c60e04586866f0ce21a4434a8db31b7231243c08c85162236dc53091f9859a14046294a619a120d8c353805b07aa) (ReplayFast.packedGroup 6 0xf5cab78bf10fbe47845fa486f893e1afc13c886f127236243b9c773128924e6437894d093e1afc13c89390d2e1f8c2fa83d70bd6178cab7896911aa34340468da1009a122c90649698bd61a5c2f187e30bea0f5cab783c307a22c4c24892dd0a9a070c60382b31a1a298c046486f929a127c35f827912721a5c3f185f507ae0f0c2f583cb0bc60f44548956f070221bc589849125ba15340e18c0706260c445a58b7f071a2da2437ca610bd61a5c2f187e30bea0f5cab786730d36325c4b486c11a0a24ac24581a110dd325e530869b1b5a122c0d08dcb25a52a46339894d093e1afc13c893914c21a6c04e8d03009a25a46ca8a91124624ac48d92bb04660d7c64b8d810916500a64bc7df0afa1f42548ca610d3619cc4b48d950d622c3c6c64969925a4bc249cca6108a61d044a289691a06362402686730e8636343588d9512ba120c24592dd243a153c2a68c7d127236424b4ca610d2e1f8c2fa83d70bd6178cab786b312d2375c3a1808c92d32984359845312d237046888673009a2574241848b25ba4874589854d191a24e46e949698d2e114c3a1929f25e2371c24788a718424b7495d801f12d23684589854d14c7322449c8dc492d3122c64b494d893e2f4467d894d1a86351c53086b31aaa1ab46a78a6314c21acc6aa86ad1a9e1a6c46a8b0f1aa525366a387e30fc225346a7868b2a59253667d809d093e2f444a68d590d4e1afc244827912d21acc6aa8a6326c61d043a189451aa5298e491891b18de13c462149698cee1a9c24f8bd1009a1f8c3f087df0cde1a4434a82211aa6355c5488781124a248c48e891b0daa08c46aa82cb0ed21cfa4a6c7e10fbe22de2c486238d6e1f3204ec49f0fc20f2c3ef83d106fe298c130809d17a233ec6a78ca3009a1a843118d5912d225346a188b712564aec6a386590d6e062c3eb85791a9522de3f087df26c61d044a29167116e354a4b4c4891a8625366a386b714c1188e24f809d17a233ec0268ca314c609846a783c307a24afc453891b2576248c4b4894d0906122c2448d4b1a86351c5898c070c464b724a6cc831aae2c0c63a802112992a463f087dd0912320cacf8d5692d3298c130809d1a9e33ec65192bf1236248c35082b31aa6351c2778b0f1aa922de3a18d548cb7007c3398a90813b298c130809d116e196c6848cb3009a4bc40c488a7257625a46b4802500dd31662788c5292d3098468492f1114e4aec0c48969180e0cbc4ab4c358a9a1ea24b4c2611a12013415887bb1839196e531809d07a20f2c1bf89690cb6251461a8c9d1a1a0d943a18b68986b196c4a2869f116e013497888a712364aec4918b0f196e06244ab832f186a19646b64c35928a301c1588c210f77007c037465b8d3e22dc3a0831318b21b1c36084830912196c339929f06c64bc445289090f76201c61a877b1af930d696e8c07065e255c0c48c34a53f33fc68188d51a19316649189291256246c46592bb25e23274025836503120e5432c832f180e33fa4b4c09d14c622dc4b48d1109de340a4b4c969197613bc65549458fc61f744a24969809a495445392bb031201d40c4804d24aa229c95d86590906122c90e896909de35c496e8b130a9a323462c8dd292d3358496e854f0a9a25a290ecd811aca36943598a60916f098424f8be117922f0445b921d162e2fa43598bd8a43b4afc48d8923114a242402983630d42127c90686c10906196c33b86750f7a2f545f6856725ba15345ee4b178fc61f743a0874317ca2516159946e916f4afc48d89230d42127c3f187e114c22f5433b86c117b219bc3488be50e860d762778be8813b298c13083d107960dfc24f87e10fbe0d7404e93df17e102763f185f50fc20f5c2f585e30fbe02746848c9d1a2a012c0c486b72ade29843eb869519fe15e468986591a0a2514434409d809a027435b8dbb19824ecc0c488a7257619646bc80750906122c96e8dad0a9e153458b46598912196204ec04d0fc61f843ef8a610cde19c434a88b7243a02743eb8579253d027604e8cc0a53f1f842f587df0be21f3c2c7521d916e1f843ef8cb31b7635a46dc81890fae0094039857910d236744a2c903189922de3f087df116e36ec6b487d7090e15e46ce48b78fc21f7c24584891af235942bc87d686bb298c13083d107960dfc24f894514c20d746c288b7242712246b048b7893e2f621aecf890fc21f7c1ae87cf17e10d76909835d116d484e3f087df0f9e33021aec36103120d749d98d8486bb1f843ef88a5114e0d7495d92c300e6159401287d71af122de3f087df116d251668189450d6236524a2c49f1f12298c13083d107960dfc35e894506c232aa61ac1a1032a32bc2a78c64928b1a6c130849f0bd617c411988a5114e0d7495d89450aca16346c28cab17b24a7c0c48c7d2586120c2448d610a9e4b72587c673161d298e1e883cb06fe127c1ea8279098a30d435486ad05d2484c6ac8d151a7a33046eb836114c5484e1e583d106fe351c1ea83cb05d234946818ae31b1947e61b187dd0fbe2d645b6882316dd30d624f827916231a2c44fc7e30fc219ba42ec3c307961f743ef8447109116be6c08d61090e2f62262c7e10fbe4b8224fc7e107961f7c1e8824d04be098c24f85af10ba0dfc26293df113e0f441e5837f0bd61f7c2f8858d0fa1227e2419371162257e41e883cb06fe)))) (q (q (ReplayFast.packedGroup 6 0x1dc45f88bcd07aa0f2c35982e917d21d841678477163d1dc63f087df27bd1b960e1849f00860274350825d179a01dc491891b268e2ee431186e517e24afc5e08bd90af614043b0cbcd07aa0f2c3ef82e917d20b3c59987b91655188e11782cf0c462f62372c6e506be0dd49508bc08dcb1f7c3ea8bd880ef010c24f86e517aa1a5c0e186a10fc61f743b092d30d8e2f943a080768ec3010c24f86e517aa027412e8bcd03861a8424187610d8219d438e8bec8ec31d4443f8be48dcb127c04e825d00862f340e186a10cee1b045ec874b06b90d2e35b85790f99010e372891b1246228448181c3013a0974021834b0e3a1d846908d29189a34e23b0d5ed0d424f9c360848b09121d2c90e47138cee1224967434b8fc21f74389834b0ee51c4e3f087dd06961a843b084330e26123c6924761a50e21fa389c4330906123c3898d8888671a5c1ea83c30bc617c496e87190aba0b1421940438dca246c49181c30d420274132825d0e3a1d8402186970ee608742519541074e474c44f87710ea21b023b8c3d50796362427782e91b822c2c3a582cf165d1d8604e871d0dca246c49181c30d420974af695332bda34846b084ef26ea35c2372c04d03860274132825d0dca120c24584890ee21c74437821f044208641d387611a4235840a687b68ec31dcc8e9892f0596550444f9347116e13bc3b048b79616238a44fc6a10fc617d41eb85eb0bc6349469c8d312ade13bc69e8d35110f1e0458786d5226921be437821d1a4121be0a6821d1ac21ede2778d70843b301c02183d5078608723b9c6730cea371446a8d908ee334a40a6921c8dcb02743f087dd0696070c372877312564aec3db804d013a09740e186e50ee205349a38d71188e14046b047b7804a57723b9d5ed27cd1dc6350804d1a4219dc38e8d390d8a19dc492892b12064aec9678c490cb214a46388179007e0d2409980eb0306328238ec7e10fba0d2a372c1c3013a09743f185f50fc20f5c2f585e30fba1a5c372871d1a4a55bc69e8c83069634e238ec92b257601340388075003e30249ff819d1a511b96026814d03864d1c53086e512564aec6e6871d0d661d8627b8c4a8e3b1a5c6128dc71b191b96026814d14c21a5c0e1809d04ca1f8c2fa83d70bd6178c37286b12ade3632372c713009a05349a38a610d2e1f8c3ee871d0d661b94046876100ed1c7653086bd11aa3702389c751184d1b966418a610fc21f7435e84f718ba0d2e1a5959e88670d2460341c383860274132849f17c2342412e8d2d009a361427784f11b6e314c352814d114e10cc95d934c83870274132849f17c23424026825d1a5a070c6b48d85004a121c6ce84ef1b6e0b3c0a688a3114e21ec95d84f118a6504c0bc9321196601942bd9303031e32120e1c09d04ca3614530809d04ca342424f8be104ba34b40e186b3180e36dc1a48c850042063c052421da7fe550416241c38d2e070c6e38c1c83870f541e1809b11aa0b1204ec71d0e26070c4a6809d0fc61f843ef87710ee619bc33886910d2a08746d98db90dca16243e646e59a120f2c3ee83d1070236ec353836325e21e044548b6d15ce1b9433047738e3a070c6c2477183861c743b886b71b091dc60e1871d1a12127c13c894d07960f441c08dbb06c61dc418b91f90ef636f23b8c9451b661f743ef8b6916de2db4374881f15ce36f418888488e3b25341308b110d961aac345845d07a20f2c1c083c31a06365442e844923f23662389c1c3129a127c5f082610d16227c5e48bcd07aa0f2c1e886ab0d520e045f882e915c62fa2248c57d0f9911763f187e12a59070e4a6809d093e1afc13c81c308ba2f245ea8bd9092201442788bb88c4714045f442b180760ac49384491893e2f6435087e10fbe1244491891b24aa08cc5f8835f18bd124624f8bd900ca19dc35093db17ba15ec2488bf112ba1b042418b17266a2fa2248c7e10fbe188a22ec1c3093e1afc13c894d013a117467f8d61009a1a8424892f11236248c2778d71161e1dcc6b644919ac21f843ef8d790922162435b932d0ce21f5c241835f110d117604e894d08ba1c4c24486770ee24aec49593e70e391dc604e894d08ba1c4c38e804d0336196238ec7e10fbe340c45b8d148e27122433b83cb07a21ed434f83810d8a2494491890312364bc46818d1300ca31346248d0518da15ec32dc0eb034e05ca22ec4890cee00943f187e10fba1a5438e869f0d8a2494491892b1206246c95d92cf08ba4bc429484c30f62087c10c83510e2631b468681950cb601cc602804924e230f238ec695091219dc3f185f50fc20f5c2f585e30fba1dc4337956f0d361b14492892b12064aec967871d0a520d443d84771891219dc3f087dd1a064f9c4928903259e14a43d4471d9a2a324c02681950cb112463f185f507ae17ac2f18d792ade3582189c1a1032a32020e1ca610d361a5c24f86bf04f225343f185f507ae17ac1e585e30fbe0f444378bc917b255bc359838117e22fa41b18b171272070c5ee8491062625145b58be50ce61b545878925123a1edc23d8b628627298434d849f06261dc46038b0317ca0cbc5de8b0f0332434c494449197e21f7c5f686750f022da45b786c1061a249458a871d1239070e24f83c307a22c4c2488bbd25ba15345f681c3067a301c1898b36927329843598be90bd61a5c2f187e30bea) (q (ReplayFast.packedGroup 6 0x1b149b88d988efb1aec81e46c580861b14139867f0d8a36641ea83cb07a21aec81e8383238e46b233fc67f1a32096c6ac8d991b5e0f0c1e586c5089234fc02183d51b7a12146be84ef238e129c6ed877d1b9e0b043a38b0c9ab335743628d3f07860f2c224843116e12426344866e8cff1b1433f8d9907960f44115837f0ee208ac02185eb0be2163c8f482728cff08ac0218d5d0d8a34fc33f88a5121236649968de30d4e0d8c13987e30fc247a435685650f7a1e046ef86870cdd19fe6cc932d1bc61a9c33f8c631bb6140463046c59aba010c67a86c504a634641368dbd0d42355c6ac8daf090a36646be84ef006e129c6ed80871b9e2c3c492892323a2246c90f93b3192a068c6624d599aae09b46de82531a3235740218cf507960f4498b8c95243e224c48d93b3198a06ac9f480131b324dc42bd838102e5355e02d8d988d8b1b141298d188d8b1b141368dbc8d8b35740218cf50cf21a8436289251246474448d921f276632546628d538066015c0d180869a7b198c3e64aeb9afa373c0218cf507aa17d41e185e3185e0b1c272829915d534e6077916f077644a2674c51b0b6a1562650c3cd077e0d4a4ebc29313ad325e9168e0302f6384a544c4e32ab6200a003cce9000d296e00992a494ab2954544820914b529560ff820314a923ee08d948091e323ec4784c838f6a2b4a638c62718bf24bc6434c5d8c6a2052625c425103131268da938a985b190c5b74c27882a5152611c627190d301e783957b21112ef620d830723212dbe41b920496d731ac1ec4b638b3224ba595c41524cd2c7e300944d09c12c6e1f893d8962f1bac64f4b139b9e0a5469f4a6387aa298a588c6070a320404a464b0b8b321922581c3a323092b9e58d835295c7569c4064aa1906e46aa548cc190aa2534a531c043058121fe43f82572309298610e8d8494570c1c43f4a1f87e2111a0cac1951e79269637f94948e03210438094c893170ffc0f04969885654124aeccd30dce258447984ca929b0f948b98c5492932a84639494586420e6c20c837e927309bc6de492fa3fe1922494c6310b19238e20e910691ab41b47ec82991d6d22de1f79440913f13dc785487f883648f2438c63710df185432a477f852a1d723b9c5dd22511da634e8b0e8ec30fbc98e471d85263b52389d4390916121c85e46f18c7617e2372c4851cdd1b8e26f82b901751b1e31985f88d87454419b46b586420fd4a4046b38ca6436234ac1d303220012348c6630cd21c3a33fc363059e08ba330c681005e252433f462387e2526a2edc6370ca9164ea3d8e4489c30fa437486010fdd127e0cc839488ef2b242cd8ac688bf156ca35855c88b319f47554433805e117a1b9c6132a350d763a7933e86af0134050434b8fba1f7c180c77b0bb50b162c991992435092e3b4824a84bb1dec124424f8fc21f7c35c83730f9d092e3f187df05ba1ad2124c7dd0fbe1b0a111c653044508d63ba884884471f743ef8775108d08769098bd882870b6c611898a81a356cc4c58a1f040e269204ec6d50e861bc2038c78106ce1984454823480870f541e583d1093e010c1278249049601c4241809d0d76304c5308143043a2f8424380d11b3908762418c130d760f541e583d1091212140688bdc8287120c60986bb07aa0f2c1e88bd51ad2122c6b280d1a38e40f42bc84e0813b01c4021824f093e2f646c2848b0912360410e8d6080e3010c125824f04ba01c46a38d8501a201c402182491a4a093c6c287e10ea21d2c6c48d8d00eb1a44180407180860a24348825d0496092412780711a5a347469880d10e8613bc69a407180860a2411082230d2a1a4435d814306960974125824f00ea01c41ab809c80e3010c127824b04ba0a2434886950696050c35d8223044201d40128db91966012c0388869120631343bf8d9c813b0344651804b013a4d0c2778d5481a30b1436340758bc617c48e6855901a201d41abc7510e960c4e2778dc081a300946a78db91b3a0c4c438859280eb009403a8d571a9603442c94075862628ac03a431382f249dc189414386960974021824b0492093c6b08d431ad2348435d82890d2235b43a886c712564aec03a81430342329c8e68d6486970974021824b0492093c3f187e10d2e49341448d8d1a8e3614692874b043a360436381a11b950b1649592bb18590a263f187e1051109760218249049e127c3f187e117c22f345ec86bb0cde1a445f287510d8e248c49a835d179a2f845f287510d3a1b5427893cd177102fe2ac80be843b010c125824907860f4425192dd0a9a153c1ab821c8387111c937409d804a4da203bc7e10fbe1ae43e64043893e027412e81c3008633e45e4807719fe340c24482c50efe34121a4c7e10fbe0d2a162c4890fc617d41eb85eb0bc60b1468a956f0d221a546868d130ea2034462642c5891219dc01287e10fba1a7ca559329124a31b448183490e26164c29495971a2501de021809d04ba33e40e1826507aa0f0c1e5869714c2340c35982e91a221d2c46a848f1b8e474c1628c07074e2c2c5864043893e070c3508043013a09745e680771246246c9a38bb90c46249438e8bed0cea1b945ee8bd908b2120c2428bd510fe10ca22ccbed06be1dc45f8878117ba240c3f187e10bc61f742f8847714c219bc5ea85590d2214b45f2891d173e1b8c22c447786be) (ReplayFast.packedGroup 6 0x93c1ea85eb079617c460991c7235a0dc41d0858f0ca649ba115c09d009e0d2c1158cf9049e0f541e5867f0ca649bc69291c7074246b233fc3d50bd60f2c2f88d251826163c8e38371235908ae021822b0cfe09d235dc7dd0fbe53a4937467f8d7619fc3868a2c8cff1aec350867f049206d43a087670ede1b0469a8d31124a248c8e8891b24f63024974804700aa08c41698c408e1b1a8469484851a4a348402d84ef006e129c69a8d31161e24948e8927b1812137497481af08650d2e1a5804e8d9313c462746bb80861f743ef8301199919fe02187df0cf219cc2958ccd10d6339a33ec7e10fba1a4c61a452b808619e433a8cee87130b441c48c3c8867178c2f886c8871317d42f585e30be20b34a98430d8bd60f2c186417580860e240ba8ce687130a541498c208707010c1ea83c3057e4be4531430d810e564493a409d84b202720bac2971801027602780430fc60f541e183cb0fba1f7c04e86ad01d21dd411184f102ea212436982f1088a09bc34282c1061a0e245168383090e369466e8d051b4202fe02680be8707010c67f8cd51ae20e0c6b6438980862f245e28be917ca0e0e1678747052a2b52186cd291a422f3416ec487145903a635685010ec61cfc424830b05cd02fe14a80a0813b013c04e8d031b2a1a9c0218cd90fc60f541e187dd0fbe09bc1358bd91a4a008c02680bf1b1219f414a82151126246c118814d059636343b192ac817f1a143b5870d0e16137c15f409d8bd617c4262809d06ea088c2c6409d8fc21f7c039c6ab0f99013e6cc87e30fc2013c0398dbd0d5a2422039c04f008633d433c80bf192a03a48e88925112e24c40398de309de376c16e84dd013a30ba16ec69f008633d433c87e30fba1b045878741276e373a04ec04319ea19e426184db1b9e0a6404e40bf808633d433c804f017e36bc61b854f0d1e480c6e784c305ba30bc14c927b112e24c404e84ef1bb50b7602780bf1b5e153c9c642c58d260a22074c04319ea00ac3f087dd042e07ac19792891bbd013e5168d7d017e36bc16e804319ea03a46de848917ea016c0da84ef1bb64ba4617804f0d7634641348d3f0e960b3c4eb404f80b602fc6d782dd036a4ba461780731bc6010c67a802f207a13c46628c61009e4c5c64a80e70116215c45092bf04ae3462074c04319ea35f401780bf1b5e0b7435692a9198a03a45fa84f121ee09ac6308dcf1a7e1dfc44d92bb0306504a074c26f05b902fe0398de30bd60f2c1e885f10b2e03a46be80bf198a163c2b38c131a320e241b38b5b090a121c6de84a117e902fe0748d7d00e6378c16e82c51b7a02fc243826f17e902fe0398de301d20b146de86ad0fc61f843378d7d0b2e178c2f88687017e377a162c04319ea35f4341802f05ba1f843ee869f090a0b14994921b1bbe3254492834d01d606944818927086600e4294958115d503a6039830d0d761ab46de838300ca14ac039830d0d761ab41c18d1901d21df45fa452b85ba122c33f8bf48707378c68c85970bd60f2c1e885f1198a163c1c4852a861b165c0398de3008633d42f585f1061a36f433c83832956248c48d8867198a163c95f8c131a31219e0398de3061a36f40218cf50cf20e0ca55892523a20b743be8bf5004647dc0748d19051209443478b1281d3010c67a8de31b7a19e4a55802312564aec02680e88efb019416e867f806e06a4043438380e6378c1868dbd0d3e0b742458bf509de129c2788ddb1b9e318458782571246346448d82d300a208c2186c7e30fc22422039ca2d00e636f41a48daf0d6e1f8c3f0830d17ea121c4848d7c861b0b7449c8073a65a331416e83491b5e01cc5fa82571a321a840298a2d090a35f427784a709e2376c6e78c610daa1d0c16992ec80e74cb466282dd069236bc0218cf50046012c0c5848b00e6219c48d824f0ee234641af953885bb0e0c6bc8de312ae36f41c1867f17ea010c3be8d991aae2d7c14491ad1b5e1a3413d82dd061a122c6e78ddb0e862e2a6abc04304ed2d7e3be89571b7a0e0c33f8bf51aba1aec144903d0d2633146be836509122d7a3bec9571b7a0e0c6ae804319ea19fc5fa83c307a2377c1aa833b16822ce4245836504ee36646d7877d1989255e6ae804319ea19fc5fa8d571b5e06846ac8de31ac2377c19d878112ae198468c8d7d1b321a241444d618d0e11746cc4d59870613126abc3831aae13146f14d579aba35841c1804307860f44573835516720d8c1b28d19198a1abc81e8d98870719fc5fa83831b7a35646cc8289008633d46ae802306be355ca0a8ddf0d26323c6be4d579ab2366435d867f17ea35740c481a1198a40f46d743839ab2366414486bb1aae35740218cf50cfe2fd401183cb07a21a1c3448ddf1afa0cdc44d88e9189a36bc8fa903d070535661e583d107020dfc9968d989aaf0f2c1e88d571b8e35641bf4dc7847a355e6ab80671b31355e6ab8de31af31dc46cc4d579aae35660328d989aaf35740218cf50cfe2fd40118d19008e495445392bb198a1b160c4806e8cff355c6ae867f0d8a35846ac825b09231f841e587df07a20e041bf86ab09212b9e02187e107861f741e88ae69ac3010c67a87e10fba0cbc19d95211bbd3566362867f00860f0c3f087dd07a23564573c68715ce54826acc4c51bc6357402183c307a20d5412d8d19161b0d8c59c46c58cfe))) (q (ReplayFast.packedGroup 6 0x10c6778cdd07a20f0c1aa85e30be2354c2ae8c690a622d220a6c09d07a21f7c3ee85e3009e05346a9824900860f0c1aa82f310922d445a78b4b06160c448948b0915be2a6438d89428603141c426414d813a03a40a68a2d00b617ac1e584ef03ea0c04242834b19f635546a18ca32be21a840298b0f124a248c8e8891b24f608c460682cb05a649d4621434b87a2010c1e183550696344c6888cff0676129c2488d0c8697010c1e883c306aa0d2c65e8cbb194e0cec2538cb709231d0c501434b8d4206341b09307114a246c4658923072a0d2c19d84a71ba62c3c6e2430187960f441bf804307860d543ef8d4b1a0a32bc2438da50d4206141b0921916761c6c59b414d813a28b42f585f10b1a0f2c1e8837f00860f0c1aa8d47071236040cf8d911a0632ac32f83610b362cd2074c14d060209b407444879a960cec6d343899b220cec6a3422384460e2456c86e715b90e2637686e91685088e5a38ae10dd62d32074c14d009e0c0404e80e904461ddc12a838917da033c3568bd887132f240218bc517a21f8c3f083c307960f443c8833b06aa121c5f886ab07122d0433786890b5d121e3da836308bb0e0459c422380862f145e883c307a22b9c12a835517da2f24248833b098a2c345f840e9829a013c111814d008603a466e8a2d0086121c66a834919b103a60748a2c87130f2c1e8932d06fe13121a4c68908b903a60a68301013a095402187e107861f741e880e90b5e0d2439083532a410d261a48d8086e3066c1084349804636446a38d03066e0684026821081d30534180804f013a09543bb80430fc60f541e183cb0fba1f7c1e886ad019e0d5442492ef01d20c2c1a484f10712121c6ba8d7119fe0dc462343899b4e34146d28c4f06e30cec16989e08697350c19d8d748693352c6a1848717a10c060a6804f013a0f2c1e18447046b1f743ef82348493010c1248cd119de0cf46344249a4760cec19f8c74829b0274027814d078608ae1e584470d750536021809d009e053413b8a2d17c209246c283011ad2121c11543018512353c65981890096010c67080230d2636e4127c211066d09260218ce117c2008c6a78d85265a304c144857b1b7619c46ce8a2d090e35a4349868f049636e46d98db7066e1e0435186d5281d08ae12e8d9c843b2984516414d813a053410e8253008633846a78d09245e00cc01b8c851ad20ce444188931132246c4658249045636ec92a836300a2127c6c28c5323963672124c3cb07a20e04115d32d1b0908760218ce1013a353c1e183cb07a232cc10e832f06aa0d4c3908d6904a61a0c017837f1a12014c10b8893123649546dd87711b0908760a6804319c202746a7821d06723214019808700b6361210ec14d013a094c6598d4f07960f441bf8d0906c20614533414d809e02740218ce11a9e0f0c1e8877b1b0a13bc6db8249043a05341aa83530e42068c1298d6919663424341802f0d4a349c983421d89de36dc0218ce11a9e1f8c2f583cb0fba0f4419d83391b72321439081a31ad2094c65981f506fe34241b086a5260e22848e8875d051e52bc6d981e103ca31620f0cabb0dd22afa0a6cd9d0786178c2f881e103463214894814d1ad2156c29789fe83c3353c1e583d11966094c1bf8d0906c227da0a6cc85008633841ea83c3006e129c2198db309ba307416381d305322a3a04ec09d029a361402787dd0fbe0c040a6809d009e13c42778db707aa0f2c696834b05d20e244f8414d813a010c11582f3043a0534035827482eb021c01981e0829b19f404e822b043a05d40a68a2c82eb0bcc1b8414d809e13bc10e822b0fc217ac3ee85f100b6093c27f8175035206d42c784810d76198c0a683a90f55053602d85f1009e08ac10e84ef09fe05d40da824f0bd606a42c784810d3605341a444ff8e82092410a417585e60f541e584ef05d205d2127c24f009d0d2629584ef06920c3610a86c082eb016c179804307aa0f0c2f583cb0bc61f743ef92e9057e077c2789147061a13fc424876f02ea34ea27fc84508ef27044d381fb13190c361ea82f30786010c15f87dd0fbe211c186876f02e90d2629582490e821b02186ca5514be2a4a0a6c05b09de08ac027814d04920d240da876f25d20c320a6c04f043a0534115430d808624948e8852b02ea021c00e91f719e21df4673414d829a093e3b883a10d750536491891b124a474402d82f307aa0f2c27782e9078617ac2f185f1029a00c4974830d035206bcac883ad2bde163c894855d137e11da0a6c043029a377467884ff1855053627782150a56010c34f86c1124a05348e8824f199108563a587511b4a370424295f2829b1a7c02d852b09de249449191d112364d1c95f876b02ea1c343be8f79042a3094000814c8efb010c6758cef0daa1e0448e476b8086129c3b593fd09e230e23b5c5f50bd6178c2f88baf090a3042386c043196e339c0d48f7925d2308233fc4dd24e119f6027822b05e628b433e821d07aa0f2c5ec8d030cfe1c343b382e91b1a0b3c56b470d8cfe092453684a715f61d446c4467f808633643ee82950526362460a876f297519f61e18a6307061dbc1248a6c86e3010c13a424f9ef2301210ec22b05e6013c12b834b17b2013c11582f30696095c1278043145a08742458d8119b23654124867d0cf21a7c3b3876f1b2236344438d888697) (q (ReplayFast.packedGroup 6 0xda6207836895af0ff49cc4abf8756472254cc63b0b5e205a549c63b151f0fcc20f8a6694db04e424f4a67906e08ac5b74389906a0e22444c2f311123ccc166904a94c31f74aaf4a5f88520f624fbc42913ed295620f925e86830e3418e834093ef1cf417449d7869a0eba4e9c6351031262e29d924692af1fcc663494b90422efa4a1c3f506a524e6a74878e924f53a42ed483990722a9a491c63529c1242618e9192920718844c542c592060c041628f8c86030d9c1809018920741541808f94914b207c64348898e2e301c16882cf1dfd221e444942c90d73fb482982931d81219e0c88dfe90bb21740c9819d033e380a42ec85d1cae0644703485d8336063c7a9484d909a21740c1818f1e7921764268e0702f6385a426c193033a061c6ff47c58336060c7cd43b592c225944578865237e0ed421c47bb8272235a3dbd1d926091ec627785908f570ce490f819923c91bce1dd837e8dbf1bcc3d588190bba17a48d383bf0dbd1eae1dd83c7234e178436f477d8f8a117203ac42105020bb40e483fb07b20c9c19480750eef02a4057801a8ed701fc10d82708e63579c4e989d90dce277205cc015001e02e2390c41d0c6e4d2c48c8c3103961f741f98c1b10861c0c22582d916d51c363848ce48bb313242ec85348d93109c95846c5884e10ca360c2f524611aee20d830b227508ae115881689ff0fc430a941b09fe44a2351c6410cfb451c9a58bd68cbf148c0b1858e8b5f1f143df866e8a574b1c00993e889ff246412e8c3089c712e41ff870922ea02d42828bbb233d131620e9560893f11d4929407585020b9c8bd8075057d124631a883d083e205a243c73d1aa1117631d8814886718dc958914903e90e2631a8613102e08ac40c43838c2a52f21a5c7370e6219ba15dc023009a302c11942ab85560aec1ec43138092066c037430d866e1e04449894b0f790c061b2836120410b167ca83631f0901ee040807a851319dc02693f70cb1097604780392291092e8a383bb03bd0926309863707fe44a4a0d9517256207d4047914884571ac490391a6844701243dd42158fbe10ac8b742138c624de20e1c03d09c611cc074c6931005027602586c4809f013c074825d009e03a4329809d07860f2c0e141e18c0e52320a6c03708d903a6516814d01d21afc04e804f00860f541e183cb07a209243c8835503c2084c53684ef051213c434c876f0446122c2428bd519aa1edc6238253067634848e3821505a22c1a111ca6d09de07841248675008633746b28da5091200bc34e8bdd066e094c8e88d29124a0c32109c04f013a03a40a681e104921e4402183d107860d541098cdd090e3604144868f1b42088c1298d29070608aa111c04319ba2f7427780231b4a0cdc34e91d5161d084e124879100860f441e183550cea122c1118cd907122f642538d890496363434e8b0f124a4744109829504a63492125c04319b2092c3b38d2507060a543a88adc8447122c0f0824905121a3c111831300860f441e1879106aa13bc6758be90676094c1c18d3504570a5456f422385121a3c24581e104921e4402183d107860d541ea83cb04462f946738253067613c48e38d311ae6315a111c69d09160784124879100860f441e183550cea1f743a186d504562f14278833b17722c3c492892323a224d493d8213279a2ed41478bcd09ba1dec11141e180860f541e58d4b19a2351c0f0848504a6350c68e838309de13c48e395f1052a355462182d115ad0926162824904570f0c129822a858b122c2448da71b020b146b2424997ba2fb42428bd9058a2f520a6c0e90d7e0274021814d04ed07866a5848b17a10536027814d0ef6027402180e90d7e09ca0a6c09d009e2174074809d009e010c1e185e30fba1f7c1e885f1029a09240f08d5306a60d2c248845d1a2a33ec636869f03324ca49978cff085e00dc180843288bb07846a982490d42117427f80370866351caf884ef09ba35546068d77161d11761e883cb0be21f742f181e11aa6010c1e1835309220e04124834b07aa127c22e84c5006e10cc63e84a709de13746448c8d058e2fec3a1829915c9131635087e10bc61f742f88c790ab61214645919b0f622d845ae868d0dce3222248c7ad2516156a22ec7e10fba1f7c1af83632316324a1a5c04307a20f0c3ef87dd1aa60d4c3f08d4b1a0a320419c834b06be0d8c8c58dac86970f2c1e88d81265a11720f0c2490fc617ac1e587dd07a20dfc1a58d4b1a0a32bc1b093b31142474490f8c810e4235943ae828f295e36840fa8a2d03c229b40f286c8869709242488cfb193a06341a58c6d0e4233b467f434b8fba1f7c1a5449187a2092402187e107861f7424884c506a64a2427fc04307a20f0c1a985e30fba17c42ad87ac898b1c846768d428923124424f8c650e4233b4653449f8fba1f7c0cc834b86964cba248c7dd0fbe06341b093b3114a232c1cb834b885e2122124c04307860f446688cdd199209241a987211aa6335464c8677090a56ea124c04319921a846688cdd0fc21f741a58c991aa631a499482488697010c3f087dd06c2014c6458249a51233520a6c0e9013a010c2fa85eb0bc617c4295814d19a2337466486a1069609246a98c9906c2014c9d98c8b1236335449193890d8213bc2538ceb0e86339a1a5c04319a2332466e834b193206341b092d88697) (ReplayFast.packedGroup 6 0x353c2ea81e09a9f169c5dd4d4b8f2a29ea6a3ccb911c5350e6a18909ab56288a1c7c38f121133be65b934926ca445c0b4951324ae33ba65cccb71971350e69a8d0d1a7f54141e2950702b2035c9d38c53299923ee1fd88fa9a7754141e2815917ce4d9269acd351a732ddc5114d3597e6575a650cca128be0d62039c32900e534b600b800f026534a6320940b1b0d349e11b83a52a9d34960d3938e9a43109c1244d1d802e1202624d4d3023231248cb4cab8d5612d23c4c78926b51e2e38286f90cdd172e53f85cb21011dce1d692b286ef0ddc3c594a881b7109c14083fb1a1a1dcc65580db224a4dcc8a34773829e043c3b94d198cce4e02288c6110c9a14446344d1580ae05da689c3ef0622460a688c6151a1a0fec5d89129002a314a686c3fb2b0d23262af84658fbe190c464851f169e10ac2324953a52a254a684c0b1234934161d68311143d340e8c38c5481ef02a42ef93a7224a03da469c85b11a5139632095790c3e302c9c384e504950abe15182af07b1340620e8cfb259933fe08d81ba99f70464057879899f31f848f646c58c2a1b12384c70908e133d6188872099e3411c90192ae99df12fc9b34715a69e1c52675c31127212d9609e8b6499d310ac3ee81cb07e630b441b8bf9012a4bfc55e4c85a86618540e487df0c6a174c248883d070613a464294ad0bf11b2621386c903ea053c06d4ce78c2a506c89480391843108c610808f25612a8620f8aa096931bd45a44bf5a6924584a4b811b0bbe02a48928bf5078a03dc9d34c498152314a390c4190742287a380c6210e011c2600985268aaf18dc20e83f310861c846248c74898b10743ee8641098a2cfc8a344e581564492271c83d235d02d6310870922ea12e427180b519fa155c272470d85020c143864623908a188a393c7270cdd27b61fe89ed08d6572434987fc99cb1a4c2354c9d8c32483c3fd47278a42364a36fc6d9234d119e39386de88cb1194233834b193a4c6497b8d068e5718fc3954cbb883a18f465d88e299c3159c86241f98c7a544c0fc4cdda2da0d0266dc4dd08e502c605580b1003533663438685168d335623e925299a307741dd9504822f045ca694c37811e06e48db80310035045e31e851b022e049c6668c9b2a26006c23c8c36999b18f428d861b039207cc8a3824b2a260f2c9a24c0b81ae302a2aec51b0c3615743d294f90252340497c85609993240c3109443168d32f631e88e3083a465ca698cbb84ba07d22aec6210a361e9409485b70ab92a3e3108a8e99734d2488b472b902e206c3958850996f148c0b18115272d2a3e31f8a8e995f10749664cab884e036c0f84c9d9192147c88b4c998c7e299a64ad1bb2625324e97d9116991b0fc420e867c88e70ffc31081c31206010449084730d1e2d1a48ac85f122a1922645d2df232e534c12e92a2990b192c30a939b03921f7c2e988f189d2152a29ac63318e9132626488f10a6932066088ccf0ff531f623e808698f313ac2fc4b4189162d0263ac61310861952280d2a30a0257425d7c631175d31b6a89938e98d3013c2fc48f788de2c3a265c8f709951b161fd9131015244a405786c498cb184c41f865498c311b4235800f26a1316601b8c5780b6021a629c10f274d313e27790d6871310a41c44c478c2a0fec898825d2251310e1b0903298831b9c5ff4c3d907a195261cc425071130de31e945a986b0fb492842bb86ce0aea617c63f24952d2614083bd064e0b0466d8b48985743c424490c694eb186c8dd856094d729ac1c78391167929ae535838d14e930963098802825f00e4aa3812e98470c145684c218c6e30760b381f4982b1db48c74c1189b6572237bc3df0ded3036210830b07425372404c41906162f0ca728237079a1ed440482e89817190425c861f222e2f8c1e583c303ea45248944be3839234e42fc44c587e2131259fc3ff17c52a76370881d2929299e20f83f30c3a299a54bc5671f3129de00d812d026602a4acd4a6987f6077a52cc31d291d04061e2917e81ff03fc0808a59020a29da080c0fd02022a7207fca9714d203fc59f4c098dae35ea602c03100aa49745d892e8845b0b34028822c867f0cfc93982169803014c973430385260c0a4ddca1b134207f44dd4bfb83b2076c1dd8bf58bba07d25aec53100562d725f4c89503d52f8620a914c97bb152c2e6416182c22a9a5ecc3f90f5d0b5613f82d497ab0f242f6881897a348fc0ec4bc98dd2450a5e2d13f16252eee300944d18a92ee61fa93ba976b18c42de877b0ca9274e21489d2975f146c2da858e88d3150c2349528971718744014b6184f200d413947738ee607d25afc76f0fe61d7a295c1ab0a550bfe22c829505fd2d7607380a296b713c41754b4f8a3a23225a6c6ed2851135e0e4863b0a36135c63d4b49861245ea5a3c3ff27592d0e34386850ff52d06025818b257a52aa59dc46f08e21364268853b0bf1173e009800f02e512be32984af0b9d2cde7a9817d1cad0aae02182aa842b190c10a4b35871e52e2589c82518451b7e41986de842716d4109465f8c7a197a587c60f19d12c36317948a94c70f0c5314b0980863332270c82b09c10a4614c8290960f02bc7704aeba696367a573c3f327b92aa60e38aa8876f0f8c1db4ae5ab9232e2570c3cf2b6d2b76212955295b31a14ab5429b87620a6a514c6851451)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x208422d82da80bf017c4c7445b932257644bb862712120fc44bc949312b2258c89f88f510161ed42db89872416116a2dbc6390392146c30d85b70a1a163c2c58d93809e476202fc9092bae207403d8d931b8a107431e8c8d27ca1f2c7f68a4114a2285c1c78a0900be376c95b8c569fdb2934313891713b5371610189c29b27080ca8689c294bb576c52e4d71840641ea6b2c4150fb65692549c6211525350e524949313b13326528949313bd16de0e486390c3616dc8948d6f009e12fc2a547e38fba316425f861903921f8c23d847d241e33225c3d27d26a929e65c38a789a4f207cad44cffa4ae3712629c51b1a85144640e8510822f16dc08b4c05980a4ada26bc11918a50c063ef84d680e31ed4180405380a601c265ac82d1ac931660e49572869f0d3c6b844658396119261ac3a919fd30a61fa8cb4984710846934c1587ea520a47dc3ab11f50b5617b82d496fb106461a4b4f8d0a3052588c7e1169d16762ce8b10905720ac5be4495892a3162583c28118451ede31c87b68dfb18e437e487f860e21fa148c7d905210ed61ef83b480e31a9c03847fd905a30a23d1c2bd160d028e01580a288a3186422846fb87fe56822d7c83308ce0fe47f687a30bbe1ff437d950f0b5e364a80cc7110e6222148434fed87f21e8c3ff4d658dce55d2664d1bb199129e69958a78910f09fc44346c187be1b02443c3e7038a0c744434d6184062b0262bc3f7024a0762125d147078e359412544c1898253c2481c48918ad08a6114803f0076240a244c0311ac10a262448288969309cc13c8035010d001e140800687a700345a483d29f1b1ab42c54f85949e209452347e38fc65222737c31107de52126deca49138a52fc5284c0799b21b4a515ca87104a2a0a410ca8510422a1a444c889180d1ce65658825159d1c1e737859086b704346de43298d1a0d6a120c3ef24d60b02059c3ad04f1001e1208329000e0f62056c28101660a0438382390e7249fc0564075860e28ac120807496931b844aa43298652090c5a44f79a3720702378c7df0de13d4e0af87b09e7b1a14a914ee18c76493a755c66723113a0610d92c49cdf14843e747c98c72493c3e493609bbb146c2ad8ddd010d378e14180988ab700dc019855a9bbb015c02d945a8f6318e492787c90f61328610c8ca09b5b09e46d682709bb718e40fa8163222d371e1ec8dc72b0a163a6e6ce811cba37348574dd78cc64f1a6e9c5f31b8d22760e6889c850b0a141614dcfa35a49b42c84dcd832e3d5a6e5d3a303b1341628d8d049b8f17c4aa883d89b8b006c3bb809898fb127c63e92528547010c1f782a325e53706511882f149936f62df849e9b77288c6dcc831148d20ae4158831105e2ea25abc7370ef920ae5bf882b17052d565c2882516fd2d4e5ab8b5508aa2d4a2bec57d157936de202840713c5089e113834a95cb11ac3498ae49b5f544ca6646df8d5a164209bc6df026d350e1fe85df0a421ffc6a191a69b5b1a2c369457d8afa4b7a6d3c4630969369601b93089b3f191428a4d9d818210aca9f4d95839a491243ac037008206e225dc7af0f0a162a056c4bb015a006a07ec8751346261c07e89fe94bf1f7c1408a5e9af7244c4ad8d7a9b2301748e04d8d87f644a215dc6a70d060aea6c3d203208e076259cc6f90a822d1a535cb3914d62d6259cca6b14de0e4c59c4b3d967a2e0c3ca8b789b0b264c2d38a409b0328745128c5513f135f63bb8a689aeb35d463d4d7b949a35e65028c55147935de51e8a4d0f2a28126bad46b202135ce28d92528f971f2c51e4cb5879a32d225dc4bb00351f2e2d3898e8f871f2c3e1866e9ae3010c9684411881610542084d69815235a2615cc2b1cf112ee92b84ba9ad302bca894d658bc202626acc281060a35626b0c03312053576099801b0152240a6acc3fb2505355e2f39252821b05740864d438e0a1eba682c3fb0bbe148c5349129015e04ca5e2c05b27e901ee5e281ff00f626a267dc01b128f0574a32407b928e55741fd807b232a350a5e2c9471385054e1028a22821b054c00d407b928e557403d881d1a8644cc1fd8645183e33eca0c8bc519721884a69919729aa518c3ff8c77021e02a4a92844f003606cc0868514997329344158a4699572b344158aca978b1c043b08891949e2084526472f9382080c4c645dd9362080c4bd407b928e01ecaae43a392fa080c4d9407b9a8644cc1fd8645183e33ec2ee89f11a86307c51e8d431122518c52789471a86270c2098cfb1122534c08791970152006c0ae8c1f226611cca3187010c5228645238b1312e211f447a86490b2e53d439792530b2201ec1d1852119561f3a448c9f11a86307c51e8891178a293c6a1841f1a092f165028a4d18aa25645e28a469123350c60f8a3d1a861d845278a0519722932397ca6d1a8633ec44888f5241628b439780a91a8d29b60a9810f03751cbe67d879914d2043c2ef85e11a8e0a0c04c80c314da07b22eed16129aa046c1d4872f292e177c2ee80a91a8e006c0ae81b700b61654a0f83c523020c5428a4d478b7e006c03d94da9a87251c69ad5bf144532e63138bbb0b4a116a4a3cd351a8632f420e8cb9103a251c6a395931aab353c6a8ca511056292a6a7c821104a292265cccbd149a2fcc31e898f083a07d40b188e31972323488b80af0f3203e451e8a050b4e) (ReplayFast.packedGroup 6 0x237e20588de93df0c741c6957e9393213c4e441478e360be4844411f90ae051a088c111023e006a4f0c62122c252444e4d495296a3062401c6310fba184c4018c748daf1ee45374251a83a0dcc60d868d1086184c1f987dd1ade1c3c04880930cda1b5c12849b587ca0fac52b48dd8dda2374a4949178dda524c04f88dd99be25823d0c4eb17c5133626694988a7b1c6c57144cd91ba1b0225ec53d0f4212f20b3c4cd02cd205e1df82871add1f1e3e3881a900713ac2bb425184a213fca19941d039218cc2fc886f0a964fec6e894b10a4d094620d844d089635ac12882f08fd30bec4bc476189ce16122d3c58d0b22148493193ca8b433cbc16343a387fa1c14343880286db1c4c72f433f92ea027c4bc4329907a124431a85d30fbe072430a8c8510de13a4a7b42a5850a0f34194428d83920fec52f42838c1232d2113c22705190896340833e83e310741514075946a083403a881d044a0a0c0f8836d054a51742d3436dab6607c614181cb044a01d440e841d054a1f741f995e522364fcca4a8c1929a6465ca8b868d24e21c3c0f886db07b20db41a3432b935a20944d342a5844a32e403a4283850635c41528a8f1ac10a961128075040632aa141c075044a080c39c422580ea20741128aa72b6242141124141828204fc55b422580ea207444895e51b8a4f5460140f185f2291a03ac20d01e20a0c511807525be04e4951864300be059c11285a1054a32344ed86250bfe192448b891109ee28fc47e8c831a0d0a9611285a10c4a017c03a8167041226ac48b89968507080c0788ac1040601d402f841f145616841528d710506189440b8aac854b01d46b88a8f00be01d451586250b42080c84282a50b4218941018816854b17fc5578aa313922aaa141c8371609089e04a89b4844b017c52141678c8610ac9a592df2546072c3ef83f3185a314404a8b6a81e301d42ff805f040603c40b395b319ae4d245388a43136e2874312842b0c864a8c96f934b191604e4512816114421b9c3248911122623f44ad8ad30fd21ed43c8911701ae341c195822725d5059e078820300ea017cad983fb148627e44db842b0c86322c33e8a250b3a2872078c20300ea1f7c02f841f02ce03c4af281c92692270c32192df269608946df8d8b0f320a9489d40f18ec20fbc20f820301e2518c52186250b422a4c1d140f18ec20fbc20f820304121f7c2ff8a431336269c4ca86250b42072c32192df269619240b9891301e2256c1ec9543135620dc935416780ea080c4f095e503924d245dc89c30506059a4f0c0750ec20fbc20f82030bfe017caf29463148618942d083a30c8619f46bd8648874717fc39783a3138a2726a269542936b52cc683416782ce4b7a03ac20d00e9214e8d889e485370a6c42945378912086c13d4075944601d452742a3aa2e34a4a694075abca017c52185a104060a8c03a84c51b8901d63ee805f14861c04a8b94d300ea1074694407587e2189c2ff89c10c92244489f8bbf162626d44d88419050201d444e8da28547017c52185a11b8a0a8c29b86270bfe19244888913227e256c6a18b132362272448b89f28a6f14dc02f8a4313c229dc4b549e196de0c5c89c453780be290c1f88dc5083a2a4a151c05f148637142d086270bfe19145aa89e10c92551466b83f103922444489913f11f22efc5f0913907360c8488d8dcb054603e41aa87910a6e27ac5898a3a93c3017c5218dc516aa10742d083f10c4e17fc32491b1122244fc4f089f3162629224f0c91312b6244489f8c5713de550c4f04c579626280c2ce86a314752f865b48b1313c52d5620e831522762d525b7cbbf14252d5602f8a43083a0fc4549ca4d140a16743518a3c94ef256c6978a4c918b23145ac4a2b84062b224e6d51724ee534a4e5c3df07ba272a02fc05f121346c4aae480987422022471c6452a8923666ca9566916308dc13b48219a66289240bc91715991efe2109250848b091417545dd913a29da003c043000d16de40e91af0b4f19145aa924310622eaa1c7c4e918b1017e51a89f1131e242402f95d715262934484805f00f6575c549955d210a18ec64689db0f961cc465c841f11c60fa4a868a47147a284c22d8ddb071e026c62b8a04899b107c31d81f502c6238c0e587df07e620dc6288b6f102e02543df959907b1116e26688b12931017e51a845b13ea116c02f89090bba25ec31e807b0c4e16dc4f789c9197a323441289f30b4e27aa22dc05f1212116c41088e30186264c03d898d162625bc45982d512f1208622d8a8708b6017c515862708b6017c03d8979162e1cba22dc9091042017c46c8cbd08b63544484805f1042236422d863d191a238ca868cbd083a01ec5288cc91b0a1cc45208a1712c613341c7809b1412315c6ed445b997a353c20a86270c7a3234a868cbd083a01ec39889cd0e36327c4b3845b05e644ea4e6c07b0c4e292451d89d90b4f169c48b48d9939a2f82266c5ff11ea23642664be184062b3a4e6c20300be27344128aca939b189c101805f00f61cbc58b89ae9043017c48488211326242402f88211456189c03d8979162e2632410c20904062a2c47180c300f6269c4cb89ad0e36209413f82f70c4e2f822dbc2091331116e4ee89cd13960e3c4ea405f9212017caae8cbd2bad017e4c7890908b6017c10489a9062e4f0222dc07b1b8a)) (q (ReplayFast.packedGroup 6 0x15a20a9c2051446078caae95bd27da046c3cc809b02a64fc44128731083e4604179816513b60fa43f78961115e0a7c13f86bb13e105964128a4c82a7054c41281652b79172602f8b0b148505960f1955d065e191435d81650aca046c1d48cd703c620bc4188715186a06dc25885c890630c5c58d482f83c61aec08d879927da37441f688470e221cc4a0c8f310e2a3f12415c41f18a220dc1d48b0505b520a60a28900904b538c3d2d4d52b791dee17d8a468e7346c45604729807a51aa38ad49727da4feca7f81768e2706ac96f47078c0217f453e46e5916a48a21b6ca5306da1c4c37246d7806a571231dc3cd077e54022e5c6d7150d0916394824485af0c841f682d7128901a611c807d00d116be310935d168d1526383858c882702d4aae439f8cce198c3eb4195832a385a195c7df0c7e4c92159c25f27a50a8656588311581059652182b313e202d41cf816505ee130c02f93f1065622440ff89a90656130c02f811b292e026c1f684c300be0ea49f881ff00f615243ed8413038e293415089da8a93104c0e389ad13be046ca4b827f01361522195c1ff0986017ca6a89a882cb05940ff8413038e130c02f83a907da01ec2e5832b29aa046ca4b8d55013616bc5258a4913b21f6c150432b8656269c4cb855d1359172e4d484c300be0ea46288cb900f6104c0e383ed0236525c04d85af149227643ec82a184fe0a822d7c07b149a0b544ed41658986017c1d4807b0b5e27040b28c51195627144ca8c4112c226bc4578a2a82cb1ce44e08165135e2c5c4e345af8986017ca4b809b29aa01ec5668aad05aa2702150c2a1292515265288cc90fb20a861f486ed05410e7e17b839f146a4fb4ade439f85ee017c15989f1016a142403d805f0c5219141cf8203028626344bc899319ae469441294bf130e026c4b885fd05aa23d44c885490c910e7e03d805f0c8a18ec5338203028626344bc839f132114f612e81be873f469404d82d485ef02d44e142d584fe0bdc4a984e0854325644b088cf115e0c6c6ea82a085670acc05a82d5040a2b2216acb7b0567054c15980b505aa0e7c414853d0b5e2b3a1cfc2d5073e27c405a820b0b962a2c02f8ac300f60fdc08d81d90136237455645cb959a572ca6a805e8a7b2b044178acc873f02d4ad893ed187d0e6e37483e90a790ace05a82b307362b2c1028b7e873720c4511432da2ca033a192c3e70dd6027c22d42d5816a2b02159c0b50c8a290c03d8319110a56c461f94d527da1c444288731210d0abe8b085e3023607241d483ed08320c8458d82af27a502d64f880b514090ac66a28d0685531e34196422784f22d849f4421f84da113a0b0c64107e2242c60593e4812b4a8c321842b06f602548968d06816b0b542158161253602d20b3c90f02460fd41d582b31941058616a81610c8610ac05a83ed07523724a6284cd254636d441d8caf2b72087c03f8abf242e09dc0e0832525ea537c06785c50f5102d605a8a2282c30b540b0816708564a6a0b3c2d502c2263c0b395e52546035c215864326960fb43ef8aa32ac236fc158839b044d058616a864502c201ecad992a301ae10ac321934b25be0fd43ef8c8b19ae4d246df872b2492445c1cf937703b23514a0f82a9235249020b0c1610632221438a95b30c8a322c66b88511056172a38ad5b302c2190c21587df0396191402f8cb71f8612e430f93190bf2160c55e872b103a29da2aec2f70ab90b5638a80b51446293c20e94c50c8a1dec423841d17e6290c8c083a9148e2c4c4b6896f10be22cc32093cf03ea451c509813901861ee416a8ad313b60acc51e477b883a53143bd918085671e94a7c82b324551c5605a95d50e2a288a158c41d143e0fb432093e503ea4d2c06b8dbf0f320ac49e992808e2b1c544c74aa39546017a38ac41d00ea1c544d44aaf8f72284a551c61f273632ec0ef47cb91d61414027455d8c4e1c6c3758966844f190c215934b25be173c6c592a307ee335c68582271b8502d64f88a05085e191405a8c0f02c236e22a4c7cb0aba152205acaa3016a53545bb40b59546545455780b515552abe557842f0c8a0c644428a7719ae0a8ca7d85ca94ef221418c86410c8a157465b805f0a0a1f2c7e184b90ba2445c53b8b1d109e36d4782937f0e6e2ff2557c509155701d44c74aa396ee08345518bf5131d2a8e2178dc12b564fb4a4b809b149a29e64ed88dd146929de02f8645097214140278c590ba229e48408509063124063dc8bbf12022b4a45fca41177e283a306ccf90a4d089e3ef81cb18d6089c1ec429187c6104c148436b83961f7c21580c1157a4a8c53b92de866b18bc0a287b906d50cc62dc8f78853b18343ec83e3013e0a74a49895912c6233c4318334853b1bb404f947129250a4613f86e90fb20a741988291117d22ae2118c1c853b1f644558333290e0a7254ec013001e05da549ce59031e3d5253bc0952b2929c6020846e8bdb38e40c78f448bcb1ac4337422b8bca17b41158bd4825b003c09645a1ab921682379c34727ad0c9e1de86f282270c9c0899466906720cc2338abd01821ac464e4a6f94de066c0c28e1a94df396c0c18f9c94af35944b54a2b87ce530a45fc2f726d9133667492a283f312fc0fc43df87be1332114c3ff0c42527c11448bb84fe0bd445f88bb115e236c14f8a9d0d8116be4198b570b5d) (q (ReplayFast.packedGroup 6 0x31544ac87950656054c20880450a7a10040e38629082e16fc1f487d90f5a0fc432286e90aba1c4488e88471ea6284c207831d119e09fc2aa455d87e2187cabc91a5225202ac0878cfa899b054c502441794860b6c502440d808a293218dca39114a27a2022c32b0a1a291c0a984110a7a0114a69919713862814087840d075a31441d683e30c52071c52789f1082e15745958a3506360c740588a1302b61064a3c440d88220fcc8ca432b945a01140a9832b13862814314951d08190cae208853d29a6465c07c809b065613344008a34899b547426685fd07e2291c5278c710aab46544f8453d808a570a266cc991b3d13264e28a5110522852232c4652b820a5c4994465a0121c7483c4463936607fc4cd445b8a7a0702228d44d0fd910462088a22888708dc0808bc288230814200c04513850ede0af9158865717fc22a85a505c2244c32485d70baa1322170c8ef11f2176214eccdd044f1014a5b4157874a22c2090c5b922ed044e0a8811281c3057c3e4409582ba3352040c135039a1552022c645053a0edc04a8081183e421465792a3017a011404083b7210a055a040c095076e10ac32187df053a072c0a980812a5630bc0708cd10c3604748aa91b125464d2ca7692cd137244b46a280d7256e00ec01e928d14ea157c2f791b51a3e4bd413b40e1876e10ac0408c2f2a56054c20092a301c210aca82842b0fbe072c96f8dc9029e167a040c64502a60a7404a84110c8a0a741db809502ae048404088512b11020605e86430fbe072c322861909d6324c022c0dd01ae46e428a84f108c602046d3804504ca07020abc0950c8a0a742e2851482434a8c1db4095876e10ac32187df053a072c0a9861702ae13346e4878708ca0cac5889085195e0254170812117f20f6422082270abe07044c480312365089e0ab83b70396190c14e8b11210a1e1c5fc842b0fbe054c6e4861706560b8404a83d90882110c6da92a317e64b7c2e284f71a0e35148c7822682af0a740e587cb053a0edc32181cb0c8a2c440ab850908561cac42880c10e6e44ac6ce4157876e0a740a9845b25be556468384510396185c195851f0f0e10ac32187df02ae055497b859f01ae1fdc8dc88c888b70edc3c3829d08b60c64321842b0e264a8c2e291b509ee341c96f842b0c86055c69b8d45231e09e22cfd4b32b0a4ed222dc6ff10650ede14e83b7148616e428d815919aa541c06b91b9037201fc69d43b7876e167c22d829d03ba0eec60f94910c824f3c2b481f50b5e04e4509831d071a235a2fdc31d071a1eea2d7ca1b10424cec50543b78b3e116c14e94ed0136307ca4889df1472294451388dd076d167e272845b93b6293c2b489a908b607145df896b1aca13168d889f088b74f3c509441183ba0eec08e94910a2a190496685c508c602048a38cf30abe13c428e95211b4d0ede8d889f4864b167c58f42f587ba180a14ec29d05ea322c4b484e5064a2e445218625173e2e3c1db896311ea4f8c32443b7a9262bda192c29d05ea139496f814f02724a8c2158969191646c405a8a430c4a1664192911702320edc842879901362eec2cc8a3713ba1cc452483e308b50ede2cc86250bfa191439587b5122a2b4a192c5990c4a02d45dd8b3085eb28f414e82f50c4e46c405a8325076e290ca8381591a7e004c08c8bfb186e165c206cbbb14990ede05a93cf0b32189c2fe86491776244489f8bbf16d90c9614e8325167e541c8cb83ff0c4235bc04994d3021e545c3ee81cb02a6191432084c526ca4d742d789c90ede306217ac2f5076e2fcc51343b7948618942cc91b1016a0edc5dd8bac876f0a7417a84c5144d0bd6192829d236210bc05a82f5279e29444fa95df22c6285a17ac0b529a6465c59f80f90136542417a432589ca0a7217ac9df13ea285c13f82f507ba0e3445d86c10682236c3c888ad1b1e2d1a14ec3b70822372419289d5236202d42fd81c5041628bc50789eb143a09fc20684cd053a28fa2fdc9a3064b10444b483b7236202d44d4820b020a290c2cc851903c217ec26689f3146e27741929085149117ee2cc80b5020a14640f089cf143628944f2952b064a2882208c153082227544d181c5041627fc50e8bf3148646c42fd4411876e26a49e7841117e6290c20e8a4f0c8207d409c89011425104610581530fde273c4fc8a1b0fb619048d8915513ca282c20888868c070e3446f43b78c0628f44d483b7041625a452185190b32288c26691b1016a04140f08a4c876f26a41db8a3d0c8e082c0e281530b321694521950d17e645c450587ef139e27e44cf89e5063a0f9c595850d144117ee4f593cf1482283c52b88be876f14244d4820b038a054c2fd89d513fe290450e8a3b17e6290c8d893cf13d60edc50745fb9352082c0e281530bf618745f98a430a3246c49e780b5020a07844ee8a4914a227cc1db8a148c3b1fbc6c08a21144a189c4ac913f114a214a2fdd3cf135217ec10587ef1442189c4978c8710a517ee5f9841d0396054c3ee861d07e646c43208caf097245bc2fc80110a4e0aa43368e8a85b716645dd415382a617f42fd882f05b6335c418c987040626f216dc5fb05b620be197882f0bf7054c2fd91610c0520be8d88412904b1bac08447ef935a082c513471587d22f220a9c32f0ad2054c4e14569a36202d20b2c1450a3218a4324891111fa) (ReplayFast.packedGroup 6 0x17a0a9c0b50a0e288c05a8a4d065e210c0a941f1808a2e6a0e2c83f13490596456829a82c350349d44153a9a6043ca8b8c190c42307ca28894f15ce040663b844e816b0114522407ba9223064a4a868d0c42072431a950b0a821ebc37d922109d2317203ac045174d017e5d2804580be56ac022405f808a082c4d4822b2b7e011602295d5008a288c0a981c4808b26a40228909144601d4022955d05aa017c0b0955c80bf01ecaae841d00be290c1f8824b0d4629ea03dc2a912f901164d4822b144601d40b281010fca011403d8a43237a4f8416c86250c0202d20b2c101008a46f4511807500f6290c312860102ca4f8405ac649122244fc080804500f6290c05a82a11296293a0b2c101008a44cc8de807500f6290c3128601016a0594519831b16c628ba0b2c101008a46f4511807500f6290c31280b503e227c40b28a3b148226f44ff86e71a4e1c6c20a82af28aa0ec45078335059a203a0b2c075020201148de81f113e2288c03d8a430c4a18042cc8649122244fc0b288a503fe0b920b2c10100ea011403d8a430b32288c30080b5138e28241578165058107c6080804500f6290c31280b507ca092c51d8a411a4e27aa0a9c1011a26011203ac15303e226ac0a981f10202080c400884100ea25d494c80448407054c54d81f183e2083410182db05aa264216dc203020234040224203816a04044e282031322011460f807b062a28fc5218b1b0991083651281f18202288c3808801008a2aaa0a9c153135207c416d820d132201d41018161138908365248627020201141068c1f05b201ec5c48a3f13e6290c2cc8c5e85b728940f8ca2303e255741158101008a083460f82db28ae0404022807b14864f8450c8627125e0b960808bbf17c10b6e0808045183e01ec52193e1041a28643138b030c92244489f89c302022034523871b13e10b0605a8a1684871f7446c400786120a042108cf90aaa090c00386f505810b660808045016a238a16ac16100e90a8618a8b1b1425054e52780b582a602d469a415382a615a203bcda3266e1cf403b424b8c4a040416d422b820203dc022420d820244cc02241538456054c05a8c8b1a6908260778132840b1fa44c6405f8202017c03d804482a702d40a9820d1445054e05a81010c8a054c104860107ca081412583fb2266017cad88a430c8610ac96f867d0272352c3f6895911fa1cac3da8ad314f5092e05a95b2840b08241f28153065e02d4115824b040a03dc4e1424b87f60774080807b1486189430094fd167a1142115c0b51a7108260a98a85045608141058209138908ae05a8a24841303dc4d54153820201144c740b5816a46c405a81012aba515c02240b5841202d40a98837083e08ac1f987df1056118c60c949529a6465c15695631a9908260a98a8f13520cbc0a98837083e08ac1f981c5185a2af43588c5115424b7c951836b06ea0de403d91cf14c20b64a9d41538496054c03a820902c226a2125cdc502a7263c1258d1302a5092eaae81532b8629344e1810100f6307c9f191331722290c3128a3d177628141578165142507fe1578a02838b07fc4e14153820201141508643016a054c1728c8d14861c1c53f862504960f9420b4153820201144bd82a1016a092c17b8101008a054c4da897905aa0cfc270895904fe1f640808975130a0714a17897f2a1a290c192850513050bde0808045210a2a0a150c101008a4214150897b020201144bb8101008a2644300862912f21cbc27082d512c6026c47a91a52b6a172441842a18202011452e424b82020114542414385720262080c24b02020bdc0a182a10b6e02d2125c30f0aba0bdc1258ac102030404187c2f71805040640e91af061e16942d0407780ee0402187cdc105ef0c3c17b8f8489af18e46ab873b0a910c3e26b85a1105616841f68143103a0c3a26bc2f719710c3ea7980b485ef16ac18781430b3e0bda187c5ab09ae050c55a830f016916ae2d084d70b3e16963d282a88b43050c502459f87da2074a4d44d7a10a2242125c143103a1cb405a41d98d5e0e120a1c59f02863e1207bc0f7021e135c12580150eed03de68692cd078a0fec0ec80f72251092e3208119021e135c88b824a8b3f167c0a18c028b3f050c2cf8891131e200403a459f8286528444844678b564ba21a3caaf149d05be02b816e8287119c6dd84670fbe0cbc40e841f0286072c55e80c10d624b7c951837919720fcc6288aa106d60f6416c807b23e654ea0a1c81d0b3e050cae18c772a6d050e20f881d0b3e08ac1f987df0286570c3108c19292a44a48cb834707b21b6ca4e93c482870fcc40e864528322a3c0a1459f9972119e842881d154e3704233832f103a4a5cad88c3f18321beca48950a8abb207455395be8aab0c248c8453d885a1bca266c3bd10950dde1bb8b84894744940f94215842a149a20bcd4b08a1104600c8410882753643998a9888230eac0888c1486b7148c1ad439b903e0e6a207d0470b41051e4138146879b181c52c43778aca231203bc07706ed089e1ee822685cb0fc4551422b878208aa154c32f082503d607a82a880eb05e403a40ad85ca02b209bc5e1026d0dde1e68376881b128c6404401903e45a2195c4a3167508960158224808b10040ff8411008a307c4d443258c4a0c9218ec36d145901164ed8a3d06561434523840d099a)))) (q (q (ReplayFast.packedGroup 6 0x33542f7847d28a6142c3e18cd924fa53bc02a831c80e701cc0a2d4d70169036e898809b237a281c4fe8a0313fe0a0c373896111e6142c08489fa80e701cc50240778c6e1b22039c0b5007601cc40e807707e2106ca19844b036651ca03bc073016a036c03b850f103a055c0a28a4f104e291a0a2d4950dc2465c04d9491007646c45ac837715822de40a2862d0a32142c5b8859b0ad623fc477810929a22dca03bc0db00e6207405a803b00ee071e287815782ae071c41688231755071e5bf881f1709055e5d48bad104e2e0a06dc073103a46bc01d4077884218540e483ff29223064a4a868d0f5e33e414094d1102d01ce01d94c7016a143c039400783920fec89880a9000d01ce01d807300ee036c8d8815681b701dc06d8073016a2dfc5ac8b85177e25ac4ad95430a0e2dca06dc07700e602d406d8a4d007634840abc9c3142627bc52740db80ee01cc05a803b06ee2e0c5ac8b851a4252443158bbf15822de44b681450a32217c2b6407780e602d401d856500f618d403b811d0b8646f40ee94ed07b607845118a13148e276c1c6840505f61ba4a3b80db0c12157c26e8a3481b71e44913896110c21d6438b959d23f901de05a863500f601cc30a803b149a01dc0ab8a3d0f2a284c4e1840501b602c20abca3d081218b40e387d90fbe072428c87950c0e31544ac88d1096e17e407a828d0163284c52389db071a1ff203bc0b500e601ec52687d90c6a185401d81c916f214643038c5512b21ce44468b59038e18b4a0888d1018612dc3cd4073816a185401d81c9288e01dc05880730fca21243d689c3147a293c31681c70fb2159428c87950c0e31546ef8959227e234440584b70f6a18cc9328c2325a902c630a80b080e702d40ab8073232e2932039ca4d00ee01cc05a41578076075c5d840b1a922170c424945080e708a401d856524ca0e940f680b100f24e74ad1807302ad07b601d926507fe1f7421086150aca072440b8d6f19f2024c29386c683af037c5834077816a511c4e181e1016a01dc5118635007610840eb83831032170c38b89db148e28f417d86070e29075e05a8077144618b40f0803b0aca276c52381ed077a0efc0eb811d0b86044ca768421046e0e948a787c10702449c0e080b126a6301417841d7881235e44ac888d03ad07b637482fb0c5a071c31a87df0076108430a85650392506c0ee9129013628f408785190f2a181c9d887f1096e09f430685f883c302d403d8a4c83af108411b83a50f820dfc1c0813926a645e40f64077816a00ec2b281c907f62ec46868a5f002e01da0e2c04516cd05960228af8807702d4a6b803b1409017e0228a00807707140eb80b50c2a017c27f81650fca00ec49385c3164d00eea2384ff01ee1f9419792df254636d441c814f06321394285911702324abc95b803d0076078459341c58aca017c05a94470a5205943ca81c5065e1f943d6820b0fa2075c27f81ff0a1e0c64442908b06ee20b459741ff80be02d429481650f2a071419787e50f5a082c0eb944703fd082e27f883906322214285850120e107fe62a895916664c7c58a41d780be059405a81d7041608ac0ff81c509fe139411e41ff903a1e3c0ff423d8a1e1f944248319110a1c443c7908715ea1ba43738aee8457059410581c500be02d40eb84ff045620b4411850f175508ae294832f0fca1eb43ca850f10920c64442908c8417017c0b280b503ae082c27f87e512722de2105c05f016a511c27f856502ca075c1bb87d1038a082a107d38f03ea08361dd8d6a84170cbc3f285290f5a1e5427f820b2116143c442420b89fe143c18c41ff90462e820ebc4ff288e1f9419792a3085636d441c80f706322214272850b259a140408c92af01364adc01d803d03ae07845bc8b8f173a2bdc41688dc83c3170c2af918d04e9075e3f2832f0a521e543d69070838b03dc02f416580be02d431b861502ca29341ff94d3038a513c6328d6b1a4905960eb8165103a534452641d780be059440e80f713c229320b2c165016a017c0f08d1100be511c1a385650fa213fc4428319211e21240eb81fe83c3322c526416580be02d427f8a2282a731544af88bd0f2a0d041f2894d06860bcc17c820f18fe284202fc9c3016a07840a9805f149e27c44118165237a53b44ed809b11ba080e2838a3482cb017c0a980b50c2a142c287816483c3270c05a850f02a602d430a805f0a1605942e191bd29da141c1c1809b103a29e44f841658812071c5238a3d13e228b441682f90a32166c4a681e1052203e46c689da82a7054c0adc50f0169054e05a805f02a626dc4d889c1183e0ca44de89c70c56229440f8d0282a727c405a805f14460ca460f862d02a644cc5238a4f147a276c303839a82a70f945238a4f1a4e28d202fc0b50a1e293402f89f080f720d403d4147808a2cb202fc05f016a270c1ff941b292210bc0a9815b18325254abb8805065e542c9478147148d056e3ed862d038e534c08783ff2836026ca4884070fba0f7440e8a4705f2321c4b5897310ca48c40b289db22662ec40ad81d785ea284a0adc15b0fb618b40e383dd065e159417c8c8712e225cc51a8a3d10ca181428c923110fa0e2c31984b7047a539c0eb4153a9a60ffca0d87dd085e0cbc0e4815303fe3064a4a807b0a7907fe41a8a4e82a70ffc61c8a4e80bf288c0a994a10a1e) (q (ReplayFast.packedGroup 6 0x141630a8c471add0006353800089ff02d40e58d070182160c27586510de113967b3818f1ced1386327857689bf02d431e81cb141a091c12c82570426198c235836d09d6193c2b944d7a6d61952265c4cb09ae3e040c58e2489af06340d08e0e89973e0c7f581891c55092605a8249041a13261ad84b7931e12b65118485840e26a223ec2d3165d0e465118391142511e60988a6b075e03f47a3446987f655921adc35b08a316f405a435b816a05640a9845100fe541ca23896906b618f427885910a921aac18e4451aa0e056431e8450853714bc14d446389e23a7a228c859222d0d6e4b4815910ea0564a8380d7222e148c1ad925308f6543432f93010cbe2f9c75584708887474c9154433a40611b401b81bc854b0fd416182a5057d10961ce86b4882f18bc4524403905a2e521f3c7df02ae013a1edca9721490f3621287c687630eec8ef439b8c260e8a1c1c62f1a4d0dde56081fb15350dae3498c24868719ac3844341959620b4566433f98264f4219ac63518790c9628d852302650c8e31885bd18e90c6e1fb941b02124a8c12e92de862b022c469430f89d62baa186c81f0b390c2657d8b01103e2bfa14fc3e729460a7a180cec103323b5217bc30b13e10bd664b922d10cd065617a8195034206646ff42f59c263e6c0cb8f3885e32b2c56686e715850b963988c1b05220594375822a85b713fc05a42d99e96063c72542d5862e1132160ca930336064470442af9d12066c85842ad8c56309a110c2210e4d0aa627385f885430f84a3b429d895a48da000c3630f020c343de800112a222a492a429b890a4674470427d920e09f2022c04511c90a460228a3084fb01142d6424b808a16c2122c0450b6508f60228a80846b0114594422b808a2e8a114ceab231d08360e585571232200c618420b801e005c5e88a6883ff08044e141ed909250cc42341e1960e13dcaa641dd811e54f20ebc2812aae45ea0e1c61522c201ea0dbc015097e11a20d9c5072405046e31b92b1193610ca08ccc4725bd04361dd93ea815301a403983ab11f6046c5218323292e34340548777021a01e40db410f85e621ac14a82971d4d042630a8cac81c31fcc2ac40ab80e6290ca83820d2a0901ee0348073148602d42de86310c2a195403d80ab12d2541ca8288490776144c6b540ab816a143c05540b18f5a29346bb8a2d13b628f451a84550dda4342055c073148602d4055815300f616f431886150caa212407080691ea602c2070c6150b7a146ca76855b060235d206dc4290e7a368ca8840ab816a143c0398a43016a054c05580db00f616f431886150caa01a442480e1016329346bb89c31446281420480b081b702d4283807b016a01cc52185bd0c62185432a8069021e1dd442481530156042412c826b05de221406d410f816a143c05a815300e6290c0558cf100f616f431886150caa2074027806903921c44516836d23b2043a084c07314861dd41db8235039206fc0e0815d23b2046408684bf0a06204c9aa873d0d160c648e2827081b71eb43888d770e62420a03dc0731486545c69f80b50a0e02d406d9491232e18540398a430c6201a404d85bd18ca195440e807b010a288c51689db148e28d451e8a0514260bec22a86eb0996089a03dc0b50c2a0ffc0348b3f29a6036c0d781a300e6290c31885bd18ca01ec32a881d0366309437081091446270c4ed8a4f148e2814204862f1552259c4f88717088506ce05a91970c2a0ffc0348b3f29a6036c0d1949100e6290c0e486310fba545c90085f90a422a242de8c650caa1fcc285810f938628b44ed8a47146a28f437584550365042617994371109036e0398a43039202d431886150fba01a48cb9517240217e429085bd18ca52441ff80db19b21ebc61284df0d22142c60340db82a601cc52180b50c6216f463283ff01b6309403491970c2a137c370810f0716524404d807b0caa207451189cb149e102c0e1843911b623bc51a8a2d021228f20d9cfa903ca3c3206dc153016a52440398a430b7a18c430a86550f22534c08781a507160ffc8cb81c90fba01a4a8b80f918ca20741d285070136036c51184031396070c21c81b311b623bc4ed8a35145a209451e41c38ef6276a0d9cb69053a280a0a9c50b0169043e05a949107fe465c30a80731486072431887dd00d2545c90085f90a422a242de81bf021e160418e40ab823a4044a7685b918f61ca4abc81b9272602ac086410fa32e545ca69810f1a8e024c2df94910c421f740e481bf23ae336c25a40f789ba411a06dd3fb017602446e34069800e01cc52180b50b7a251c5d84007816a2ec4686801701b6368c06d8281016a01cc52186310c2a16f432a881d176205741fd815300d2013c07b892306121d9c122800705d6019c2a440f780e6290c0ae8017039221248a580f71b8d01a60ae847900d1054e06d80b500e6290c2de8bb102ba01ec23e8b0709ad036e05a850f01b503de0ae87b081b702d40398a430c6218542de865501ee21241fd81dd225203e440e8bb102ba44cca298cd51ea620442f794ef2afa0e2c0d98db701b627c451e8153149906ce4fc8a25143a0f3450540f780e6290c05a8bb102ba0fec30a912903ba44c42de81c90fba01ec59c80f728a6335429081b302c254941568c24836701cc52185bd1762057430a83fb03ba44cca2791310386) (ReplayFast.packedGroup 6 0x92e241824a848b120c122448d891a28b222bc4571459168e2d18a2c8b37166c516448b891628b2056c3050159137e36585b088c71a8426f4301aa0e118a124c30104910b9637082e4824f1d8c5c3411b824e046a105c3fb041512a625485be80f732c403d40db8022036a2ccc6190b3103fe02880fe80770b2c01d4411802e10422c1c5830f110a76344829c8c07161c95a4601808211bc2ffc507016917f602880ff114624dc16986a50daa1c92056c429015917ee30a92af0066456a2f4c68914e104b600b812c8bb3296c3d945d78402263a2d4c5a9145917565a5894915d1172e92d835327a64a440bb45c9a34e2f643fd45c5934607f450e45bf931e170c8fd45b79f2241a42b390728b670a041f7841b07b116c65f5823b0d522ef40ab45af9f6243742b390ee8b5b39b40cd909c8b5738e40cd90248a73181c91c853889af18c426b42e18c0a0b822d2c50704a1168650281291479167e5118505872628121bbc1c903960bd628283768303070442e898e82ff06040bf82f486db28b42c5918f06d9152607780f3037306e42a4459d831e064c73e419584ae1af20c0c195166e06040c58e028b331e7467b417f82fe06340c48e068b27147c2b0436ba6120dac23745878c2602d22b9c5ef0a46378c00d456d8086474c96e84d123b915ae02d84e7053e12022b4c59314590a5e1a38a42852723541498ea9052a3b3a149c293052e40022aeca4d149e208c51143918722263a2abc7810449115622a8a2c80f7468c03d44658a364d02062d05b1e0a119406290788aab37940c18e9c8a9321344c7453d992e061417a44fd8bd21952003d4d7000d07e60e486330c261f7467784630486341427d84fd03f1146629882248a0b0804103899489ff11bcaf4846c89c326fc4e144df925a4eca264c5fb148507de30a92af22524ba402a81f6896f4b7c02e92a2895b0d6c521447980a2246c07f4463aa2e18f466689cd03e5025e04b854a881f22d42e544018306063c79d43f9959e207c56643e7830638221eac6671a79043e087947c86f7184425c86c684531f741f3421d843a23da07fc6a526b100d605a8507006a0eec07f801103f24bf49c38229083a13221bcc9e5040e2662114d41b1ad235ba0fcc0ff006a108c215841d084e0f1c1dd81ef03f208a405a835b131e143c329839102c60de47d1817b1ead0de6180824904d23a044428f9702f63d3a180c18f03063d02124ce0d02f6387a114c1f9006a07bc20e83bb06b6494c2ef9129096d07e605a80350a1607bc07f8423085600cc02081f90b22143c516822906d907e605a8035077603fc01c803f008200cc28584230856107421383c706b6141c2878a2d0ca6193c4c7839102c630ac853826b13ae0afc3ff901882c7291c1248a2281ff00d41e281f902c603fa0fcc0b50c7a140c25f8c6c82c700d41e580b50c7a445c0b186150f41058e31e803503de445c29185950856108c05a925301ba142c283887306b6021c20e83cb02c6184c2758d9482c7194c755850f02ae463c615915c806b00d46ed80350c7a07e428140ff81ae36bc88b4035aa1a46c41808035077e0ef405a835b0396143c07f820d07f20ffc5308885063211e207fc1cb016a00d41e1863d03ea4ac427584e10a1e13fc285830106b6141c0b180ff06f221244384379816a142c1ad915c81ff0b6c1f683ef026203fc38880bd05ca27447504163839602d401a83c30c7a07d495884eb09c20c041ad850702c60b6c1bc4163801e02d431e81f50a160d6c0b18d5325d24abc25b4163839602d401a83c30c7a07d495884eb09c2143c27f850b0602141c1bd815702c50dee05a863d03ea4ac428784ff1091058e46391fb02c639e21bcc3ed07de02f4098898f15b60dea180c035078602d40e5829f09d64ac210ecb0f008245120b4c1691d0e1d2474641698e861d3c7484035806a501c05a84ff2561058e873848b21e100d605a940706b6141c4c792b101ae141401a84ac81d311acae480e8806b02d42858a2d016a143c283820d0396058c1ea92b109d60a7ca0384e101ae14146ed850b06b600d40b4832d131e0874135885d0c7604c210ec98f227608740b5cd7721c505a6137826d088d00d605a8507041a072c0b183d5280e4ac427584e101ae14146ed91b10a1605a40b5835b131e0c046a992e9006a0de4935929b06221944161858716be03f46bb8f6486f7118c0c98eca86f30dec33686690f9e084c56d821d1d950c068d8816902d60f541ad898f016a0db48e9804110ba137c13a8311088a0deca15866508d50a7e30785868493209c527421d8b5228f20b1c0b50a0e18f40b185f50a0602d4285804f103a035c28787dd0fbe0d6c31e81f502ae50ac282844d089609a4135821d0e220e9c09882e501fa322210ec40f0439058e05a85070c7a4ac40fa80d70a0a13240b180b5256218f4a8681cb09d609242fc929b1ba50926328926882c702d428392b10c7a07d406b85050992072c1ec81630bc21944270844b09ae0e9c1bc4163816a141c958863d03ea035c28284c904920a7c05a92b10c7a07d40b181cb07b213ac2fc85212b310a7e05a8507256218f40fa80d70a0a13fc1ad898f0896111c42282f305ee194c51a8711017a291c1728519053e27744ef83eb08010a7e305827f013e0c0414f4519935626b44cb83e90801))) (q (ReplayFast.packedGroup 6 0x13bc16e8259019213c417586ad0eea033c9778b0f1e0241840be901a823f008c27784f10d5a047c3ba80cf04b21b4c977906305d6406c3388f0120c2417c35282d301fe1b5459388a123a224743c98216823f13bc064c4f102b6020e9778f0120c2417c83382590e8a0bac23e901a80c318e404180611c861a248fd85090da5020e7268df1179a2f2c14f825905d605f471940618106380406480611c9e14b412c80719c9a01c46f840618d0e0d3412c80610f5e1e142c740c99c9a37c412c81a505d638cc1698b270b522992041ce4d1be214bc12c807185d6500471940619c6637c48c787651c9a0bac1698147164e144c22a8b2280bf052c022ce4505ba416434487231d6e01145a7918f05860a4c0b285130bd24abc56d404585ba4164344802120e6017c3b68c1115da14a40208f49032e263c03086d30cd201142ab907080c32bb40208c1120e61c8c83a80b50c1e4abc2ed8af320de31741d68807170a020c567405f804241b416e90590e463adc011825924f6407444d804d25760674037404589b64ce2010c1b1004209ec7ec849900be3f6c0d88e23019201147ec802105ba3f5c138923318264b242ff91fa808b00840d88e2300be3f6c13880611e860684022861880c306c40108e2301923dfc02f8fdb031603e40de898e808b06c4711805f1fb62c2466582dd1fb23f5c26c84d10b0a304a010c1b11c4603247bf804b00be3f6c0c58fd900c23d0c01080e7008a122c16e8fdd1fae1c8c2788ea51dde022c08f40459fb212640d88e2300c23d0c7ec80c91efe017c7ed818b1fba01142478fd680c33f640d88e2301923dfc02f8fdb036a3f74245848f1fae009433b806116823f92030c1b51fba017c7ed81b11c4603247bf818b1fb2122c2478fd705123f3c0308fe300964d7c32c856500e221b20dacfd900be3f6c0d88e231612332c0d082dd0c323f5c344804109a211c42768542834312647ec40c99fb2017c7ed81b11c4606847eb82dd019212647ee41a181923f740d88e2300be3f6c5848ccb0d1206847ec871909e201947528eef09da18048f58f430aca16040cb89e7044647ec436852904f906860648fdd09263f62064c1b11c46017c7ed848b0d7e07147eb84b50192486c994892b1e864aec0d88e2300be3f6c0da8fd50342196402484f11ddd06d60d88e2300be06d47ed40c98d7e06c402f8e231fb6122c25a869d019107160d88e2300be3f6c245848f1fb106d60d2819d131d06c60d8849b1fb106c67ec805f1fb62c2466580b50a0e143c0698fd719da3f7435686d300be3f6c6658b09016a141c0698fd719da3f743438fe30a5a139c250829f09e23bbc2778fe104b63f3c175940081a700dc069417d85a6051a069c46f029a198c2b54071920e092a030c52d189a239c483824480bf017c24b8fd880bf01c47eb805f00c23f7426d8fdf016a194c2898fe700eb1d3c523407180be01c40308fdd1612332c6478e231fb206ac0da81b126e213bc7bf8fd51e863f941b2823d0a0e034c03a81f1038a14cc7708fe3272a14243fa884681a701c40308fdd191e388c7ec81b5182609ca02fc07101a605f471181b500be3f5c7ec93711faa3dfc7f28365047a0a4432985bd1fce113c6098435070a2d4a148c17d1c46017c7eb8fd926e201c406981b51faa3dfc7f28365047a07c422a8290847b170c2dc81c50313304c1c2405f80e205f471181b11e8606d47ea84ab029a3f8c91585c3067a017a0bec0d31efe01847ee8c8f00963f647eb8873199e3d0c7f1802101ce19d40be8c6101ee30442bc8ea51fbe3f9427784f10d3e1e047f08eef0daa0c520becb091996151c29d84ed0551034e03880611fba2c2466581ab1c46323c7ec8fd70af64aac630898b09da139c8f7407181a6018413a80611fba034c7118c8f1fae3f645848ccb1866304c7bf93950a8e13644c7920300e1034e0be8fd501a6095c7e740d381a606247bf857b1fb106260308fdd06ce3f5c25584a71fc63f7c11e85d1029a193c3298513031108f61b38fd701a616d42a78f4302f608f21b3c0d302fa3f545848ccb1fb24dc402d84ef1fca4ba41b38ea5093a16d403a88eb038a0a4477084c71fbe1dbc1d0884e80eb3f847f28fe708ba01d224ecfe11fca01847ee85d10ca63f9c62e8749100e2eac5d0851308aa2e5a069c0d31fb106263fd835d1fcd034e2778fe109e23bbc169805101fe016c9748ea509e23bbc04588a1114621ec06981e3178a4c5c00e8a5b1e86215c0738f7e82fb263c0c281911efe354c7a1406180c23f62038c17d1e8501860ad849d00e23f948fa8579231e0184033868507aa3bbc7e78fdf100a17f4064c4ef1fc101c60388e23016a4aa47bf86ad093a062412c890d1f9e3f5c01280c88313388c7ea82710312304c2de898e80e34aa47bf86ad093a12849b885651fca056c067826f1fc6096c3c08fcf00e21a9c2b18c0080eb201c03a461b927622a407f461989160b747ee85e91fad0f6e1ed909c8c2f06740c38e1c8c0b1814502460d88aa2b1a303c6150c1900ee30a803b0c0d18360398607a8b2290a302ca4d146a26a451e888b13b5028e7e691231efa405c073817b01450fa61f583e9152917963c185e48b8b16a45bc45bf87de50622c1d2df01822af4951858324b116c62e289bc88bf183c22f44fd8bc213f2241c52718f1) (q (ReplayFast.packedGroup 6 0x9bc72f86cf0d0a1a2c02283d3217e3fc401184591126246c42a90c111364aec026824104de397c40e804f00de067485d8653095e17441c780d088e31a2411e826f1cbe199c342868b008a0f4c85f8ff100461164449891b10aa430412083a124c64314353891f113d061e0c3898e848302d411e804504d61a2c34486850d0e1b349dc8ff1218642fc12090c688bb4ee47138e671cd6398c120c29504810f4e12c9028847b096411e83d308ba100c81c445d84b21a141e9903505b3011436682d887cf1d3498643d3847a0f9c022868b0d0a1b341e980b50ca611c442a88a123a211743a68a4688e343cc16c90fa88df05e403743d3847a13dc1e988a1114e474495d8403047a0f9c01280450d161a1434386cd0ce2117405a82d9004e43d478c8d892002504ca0b81eb0eba085c0bc8ecf1ec60a3c197836488bb401c3bf90f887a708f41f3804504d61a1434386cd08ba02d427b846f08e213a4279864f0a0e4ee41e980271e3236242fc822d0ae20d7c6a243d387a60b6478f43d38cc6199c116873106be298c1e994f70fa511c687f82d9011911be353891f1e363c6478f80b50ea61f9c9dc8ba888bb08f4201c653016908f636783e705ba011412c826f0d161a14333823d20663ff43bf889312362154870840321ce13dc78a822d18c60d7c353926321c9100e36783e705ba096481980450d163ff4342826f047a1dfc449891b10aa438444b8931052a1a1c87186710ea61f9c377865d09ee247c78a43e7808a0964137868b0d121a1434386cd0d9e198c33386711c5238dc73a8e71005e1dfc449889b123624d447483e71cda14b423084c30a2a0bfc73984f71bea0b341168c6306be1a9c73b92630fa63aac58791af164d0f9e137868b1c5201143428e71052a1a1c73a826b0d9a02d432786531686090473c4367808a09bc34582591c421a1471d82950d0e38fc13586cd0c9e194c5a18e4104831d4c3f3843715fa09045c043658072141c31992010176152cab442ff8e8e1b5416786a50e3d0b663a98a46836b15d49c140b98e8e0bfa022c0b50d9e1a2c137826b017213c402284f709d613d434286cd0a0e193c3299075036a2d0c0ab80c117aa31744828366836b0eb40da4045808a41a205cc68b04d6096413786850d9a1b3c05c83ad016a06d4022836509de41a20dac507131e18cc327865304820b9416c80271a621084836412b9716145205cc0b502561a143438653277202e413581b514990d9e36786cd045209bc34286630cce17e42b887d3074a263c2e6854b03e208165238a4d0dce20b45b940b98d9e1b3411486850d0e198c333864f0ca6192c9dc84ef09ce02e40ab8bd518ba312c85987d2817309ac3428687210e423409592a904b209ac34486850d0e1b3432993b90292081405c906705771f9c5264205a71e141c2778b93040a1f9c2018b74840b22247838f9703ca2ac2095c68b04d609bc34486cf008a416c83480c5040602d2062c6cd0d9e130c28a80b989860964135826f0d9a1b3c27884ef01723364309839b040a02f406240b989de13c4367845509860964135826f0d161a1434386cd0576193c30a860f018a02f405c812b06ce01146bb907c86cf35dc1f382dd148e3a243a38e8e857713c412c826b09de0bac27386cf0d9a08a43198455098609bc34586890d0a1a1c1b38205018a255405e80b9025617e414791e917662c3c8ec82bb1aee0f9c16e8e891c7e3a3c167874716490f9e1758f0513d50aee01080451c8e407c83f82bb1f250316175868b0d121a1479e8885008a031475c420589e209ac36786cd045218cc22a84c304de1a14954938f07ce02f4102898f0b8616c2102c179040a0ddc210c4e7272a2f72102c1f1098e08121f3c3d31e7a4e5405c91e886cf139c27784f1045218cc0e481c306ce4e548f485cd0a96076c89483fb29fd0d9e175836501e3288c07889f086cb0bac022812f9e0a27c2095d5490756511489b812f0256495a1a9cdf905ba3c821a7c81d0ca231a21a6c1fd170508f611e8e70867b20d49dc432d83063ef218ac5bd076d0ac660887f3284d0a468748e710916437a144ce77191e431213ec27b1cf6398c6768e8284f709ec864848b219909ee64782dd2201092e55d8ab90dd62a92122ce71217e08f616e90de846b19ac33186910b9108162aa818f02f6379a0f8c1f1031e05ec70c41f187ce3cfa0e2c18f1cc506f667690e8836b41c483687e720e90686835905919da41a20c5c3bb26150626102898082fb108414093a082cb3a146768e6882973c547858ced1e2d052627782ea828f00e4283925c823f0cec50240cfa3020fb41e28cc706a6048c19640c99d2a3a5c6768e9881073b34039cecb19da3b0a038c073148501869b8818880bf0d3c09a40538c6e10ac97a850b09ee0ac43694045808a1ab402f84f100c247a46098a73001e13b427384ef05d6014c6f88e4d1c6638441698071028e2f345e5860f0bf2290c28e85a30ace263c7288c7f0fa501c66f88e4d1c660b4c17595e300e2390c2cd8455046a141c590405385ba020c27786ad14e6304c2788775019e1b4c97790630ce23c04830905f20363e3c36a82d30bfa014c40283d520c9020e16e84ef09e2304c17591e9001e020c2878509028e0524780906105a6406a030c04509e2017c356802109ce13bc03082dd023e) (ReplayFast.packedGroup 6 0x13c00186890cc6001c1258bcf1cae395408f81bf030e384a125c24b1a92427408f81bf0f8a263a125c19d05ba263c6a09091023e06fa123d0a9212a0b7472c4007816a194405f883d0d9e207402780030d121a143318007004e0914277811f037e263c1c8859f1dc20cfa08fd1d914e5001e05a8507017e20f43438685067a000c366811f148e049c003812b00a70d6c6e48053254504ae4dd86e713560d344e24127931e0e442cf832125c9047e283833d0e61043e5c98455173902fe16c812b0d0e0dcc3198685021e009c367881d009e000c34586890d9a199433186670ca6141c08f9433283a0fc401c81b1240249c405d94ff069e024405f8127088e521420d8a55048e140c138856b0161049e013881d009e09b421f824507b247a4a0683b7064902fe095811f283a141c342868b00060fc40d894ff286600e493882db0ca6043c01386cf103a013c3448687065e331c89d82fd06aa1aeca6b826d04aa0bdc75591c3024e263c05f808d14de132c15782d30f0240ec330902c823f141c329812b0d0a043c36780030d161a24343811f198e4a6c89d80bd04da2b6c7628ed505ba37aa08fc5070256043c001868b0d0a1a1c125843f0482047a125c5070ca604ac34383730c66043c40e80030d161a2434286cd0d9e1afc12581b1088e0bcc13682f7048a13c49f28a470eb624f449f913f12b636f41f48bff19a62682125c12b021e0fbc34386850d16000c283811f817a2b6c7568edf023e3b02095c10f00061a2c34486850d0e1b3442788490fca33641cd86530a0e02f456d8ec51d5a3b5476f87971d81043e34286870d9a1b3c095810e83630c44a20412b8ca604aa087c24f0d0a1a1c08782d906ce180c66c8c250736210c28381b115be1bac5a241b18d9a06c4162831883631b34343868b0a0e18cc34486cf0362092c44282c5a3621382125c021067641f472782dd20c506c636686870d16000c0d883bb077a1b3c12d8d5306fe07d475582e9110a0b144df824a85d30efc1dd82e883630efc1dd818104da096c0d8888505d30d4c17441b19e9a06c21b8c50706ad0d9e366884905b2141c001868b0d0a0d5c45b82e486af0c4417242fd9b622df216cc6850d0e1b34367812a821f1a1434386cd0d9e043c095c847109e0fcc095410f849e000c34586850d9a043c42482fd0a0e1b34172410f8a0e000c34586890d0a1a1c36686cf19b2309429a839b017a043c16c835706ce3afc16e8de886cf131c14c8af086af3fac16e8e2485b302f456d8eba821f0efc1dd850704da096c0878af105b2413c3a38885212e0d4e27b818a85b3131c16c8eb505ce221217ec311116d0b662788c051d79093e3668a4684830eeca1f423d83360522108c6850d0e43d20f3c98f036b171410085a9158d0526011824e81a3431c81c8025009a429c8038371066d03160128f1f214e401c19b8895062502fe1a98f0c814b39747488e931cd638c407f802f0d8502860d58a5b27d1012e0178460808b39e416e90c68007000c02580d1008a096434284ef01420b44166904281430344278825904d613bc17589f080071b3c00180a105ba0114062877f113623a444b88b9052a00bc02580d104b209bc34386cd0ce213bc52387471d1e38f429682cd014902860018045018a1dfc44b88b9052a02fc05a804b01a213c412c826b09de141c1758ca913d2028417e40c5817e011400180d104de1a2c36686cf029213bc062900a82930b742778e2f018b1d1c52340bf808a012c16c80d104de1b3c95480bf0092031410880b502f206d40c1804f0ca6193c1248cc30841031600180bf004a0344954804505b213c412c826b0d161b3405a865302924e3c7e9824109de405205fc0d12552011402582d909e20964135826f016a194c1b38149271e079c70f40a585fa1184050c42f0189012e00180a1004a0344278804504b209bc34286cf00963bf41a992a91dce060c05284ef1e55012e00180a1004a1b3c16e80d109e2011412c868b017e3bb477d877f2552226c77292bb00964cc205fc0030142009436782dd01a213c4022825904d61a2c366866309de0bac11e8a730af63bcc05f8f22847b01349c382411dea08f47744241809a0b3c3a380a5261a0804559423d83060842050c00301a213c4022825904de1a2c3428def1bda37e43bf8893126a13bc17f8dfa8007028406884f1008a096434586890d0a000c7788f0d1df20a541ab84ef1e1d000e050824101a2011412c868b0d121a1436686cf00063fd48168023071e0674052823c871f207435f848d219223b432992a9128208ac7d48bf70ead000e05080490482034402282590d161a24367866300060e3c011821108b205e40c1889312360f4c9968a730af6432c81586a718c50f4e7c38fa718c612bc35385791f550e3e2018ff28007028402480d1008a09643458689033a08447e884ef1fee1a9400180a48423008c108845881430344278804504b209bc34586890d0a389c71a8e631be60a5402880a109de3992120c04504d609bc34586890d0a1a1c366824108ba02d2120c24101a2011412c868b0d120e3c8188ffb052a0d5c627438f85b20906068804504b209bc34486851cc640b486a804d086e0f9c11ec4ef219d0346022826f0d161a24342823d07a63fc485f8e5f0046013422c889b257611bc2388689047a))))) (q (q (q (ReplayFast.packedGroup 6 0x5220c3d0a7131e05d60cd8191030a39e47b48d531f6905260ba8149218e28f422a820282eb18c43258a4321ce166c51e4149829243c428391fa829303dc60892dd200e3b4c87c829913b644c40a4804126f63da20a4c0f725ba401c7698c1121f20a644ed81492262193c1d889ed1b2e3664195846d22a6199c26890fd0bf235dc4c5914103ea13820a4d0e7091639e4283814c81ab035464a413d9086070a034d4d700d104be828907704de391a094d2e902e9049e0009354821f20f4960410185ca1c4404640d1816a1c4439880c58ca6001a05fc3ed074e4a6c10c8cc70ebe06c205cc0b5286604a451e8a3502a602d4a6b898f283a026ca1980f905b616a422a82e112d6223c4e180b50a1e291c05f80b929ae263c0e480c5027204f45268a13103e105c89c804f05ae27c2062c0b5017e02e42878a47283a026c58680c3149a207c20b880d169a27c438b84cf13b502fe287825110861b7408040b9816a0ca452740a58402288a03bc6150c6e083a028c4d10082150caf1404980fe01da003d0df037a42fa001c359185231ca000c6850d16000c003800119d61a140288027014a012436680070d0e1a2c0018001016a141ca9d86890d9e1994331844f2a9609b417b830b0e7e00ec4c782c1017e04c409680b9161e47a485040bf8c66507443794a507960d9205cc0bd01722a7c0cd8dea807702d401d80bd017e02e454f8ead06762d4205cc0bd01722d2c68d871b1db902e620a87db01720c2413f83e306760ccc56d8ce3077102fe12385c31aed02e685a833b2025029600380030002113c05286cd00020dc405a40a580921b3400386870006000434286650cc6113c12a82f706160844822873f09e244541698f2c8093001c000958d00920844028c001000e1b3400180508093001c000958d0d9a000c342804921f2014605a85070149012600380012b1a1a1c34280030d161b3405a850700920144052c357089d014600380010fbe000c34486850d9e087c0c34049aa76552c15d8a0506764002012c1c300430d6c2704001825e000421a8a22800304bc36786cd0452001c34586890d0a1a1c00090d5223a404c01783371126246c0108f3109e243e2010d0d521f2009c27784e7223203fc824825b18263a3416e809d22110006097800700061a2c34486850d0e1b343678663004a000483a8049018600843668007025e02d428386850d0e4ee433186cf0d121a2c00180250002014487e80c51c620cec21889f914521cc2028c04900421b34003812f016a141c34286872772198c36786890d16000c012800104b6029480380510efe224c87e891b045a49541af836121fe3ed46a28d53161e02fa052d3b91fa6413419d84310e6225244fc40498d9e001c01286630d9a1a1c34286890d16000c097800120ea0124803829521fa0cec15740498d9e001c01286630d9a1a1c34286890d16000c097800120ea1b34003812f0cc61b3c34386850d121a2c001802500021d1c02484f721f501260038f1e80431b34003812f0cc61b3c34386850d121a2c0018025218e000627884ef0002096c60980211cd6419c7fd8f1321ae008c16880b88043139c2778229009200843a38e911bb20b74885809dabd602d2010c021014a394c017889b05ba4aec84091cd013a3e5a024c22b0a0e2c3c087400184e20bac44484a10aca01240008fd320464134825833b052a1d1c56a89491695000606880010d4a03fc102822f265a0d8c79b4001a112447c80a8f33000208b48908361265a3f22068c8a11146474449b80a50efe0bfc80a40a58042573c8464049a062419c78990d70c360bfa012c12f000e000c34586890d0e1b34367826d04aa009473590d920623fec01183371126246c97890db218e13c4277932d040a435a012c6870d161a2401290fd01a239e2012c0b50a0e1a1c34586890cc613c427780a5004a0b74024910b223e405482591cd009a29bc0a4404989e21a1434380b527721a2c331823d009209047e9904d0e6205240bc8126847b3c9c77b91cd0479090607f88a725760c4a052cdfd014a390211ec241040a413477f80490479090645088a723a24aec19b83131e69081635280ff260e3baa097c6cf0d9a08a400380030d161a2434286870cc604bc84d90b5040a415c13680b51cba4ee4319850705ba429c85784f1239a3c247d181f303ca0bc2102cd5b1fde1dfc4498935040a096c72e82dd214e42bc27784e7182642dcaf587470455081681382ff216e13bc853412f8d9e1b34114800700061a2434286870cc602d49dc8157235e04bc01390b1030e09b48298885129235dc2b590a0830f009c3198247214213bc27395eb1896351440a412f8d9a001c3428687016a4ee42838204800f02d43298006817f0d646bb4007817e02d441e86870d9e1a243668187000d04ae0958a46800f02fc003825b04da090483484f109de0bbc09742418d9e1b3434386850d121a2c00180bf016a001c125825b04da141c328883d103a013c120824f21bd090631f84f109de139c250805b05de571c44285850482206a127cffd21c610c414a833b0baa1d1c12790e0855f10c42ea424f8e7a03c2125c25b04da092c8548feb21264144812877f112624d417f90ab09de4272125c83d030f061c4c781c300a613820c3c5a90b46290c5878a3c800f02d432886cf103a) (ReplayFast.packedGroup 6 0x2d432983cb228208a2056c0ad016a194c02784971b3102b605a87dd0fbe071c05a80ad0ca60f2c8a040ad816a178c8948653079617c430380ad023616d42e0898f015e05c4ab180eb816a143c11440af816a02b42e0804f0b6a290c2f191290a9e0f2c2f8811b0ca61f743ef855d08961134134831704d6081409f8bc1194e323c65940ad816a178c0ef91290072194c30392771a5a55b44c787dd0f5a08f203ec5f90a960822034c6550a160d3a021c0b50a1e02d4021823b047208dc6ac822f00d20fec14086c5039229ac1d7807d015e0b6407585ef0be20f641718cff0a4603cc29287d7015903ae05a86c5045e01f416c8069008608dc1d7823b04720fec30a80eb2a6a05fc3ea86530ffe0b420bfc0b500860fec03e82370d8a08bc11c82d901d61f4431880690c2a05fca75858c82ff02d403e8043046e1f4411782d900d20ebc5358d590b1202d40348bc503d103ae05a8069075e29ac1fd861529d602d430a81c9015a18c42c785950b7608a49ca40af816a01a402182391ab20fec14083c507a2177407540ad858a290a03ec0b507f6185489480b500fa07241fd8a5f085218d41c487df008608e4182823705022274a53877703ae47f203ec0b503920fec52f8635008608dc0568cfd294e47f2021c0b500d2263c05a806903c208bc1d780af008601f414086c5060a0abc00082710da20b5c0bf8171045637344fb81ec84572074115815685af02d4138806903c208bc1d78043055e00046ac8a6b015e01f4362849903d212940b892770c620c942c5928d161d09c605a822f00fa010c05781e100d229ac1d780eb05ae0abc000830504e2356436281c903d205c46c8944b0c6215b4192836d05d61d8c85342d7816a0abc18284df0a1e36b2146d469016909fe05a861503921d82127c4ef16b503b60ce8fb6815f02d41fd861500d2263c894807d03c208bc36281c9015e02d40b88a43075e29ac329864b049e22d46518fa30a96157427489d2815f02d403481e1045e0ebc53583fb0c2a077c05791290ca601f42da87ad026603b41468d770aba42e2127c7ad02e235dc3728f9e808702d412781e1045e01a41fd82810d8a356418282d70b7617042598a6b075e290c0b88273008609fc16cc0b500d2263a13fc0eb02662274214827e85af02d41828d5900d20a04af0808705ce016c16b42d194d60b4216bc0b500fa0784117806914d60ebc05a84290a1e452c168c157214d093e05a81e1045e01a453580b500d2356412780570a16021a127c0b5049e35640348c7d064a03aa127c0b51ab201a45e280b503c201a411783af049d0aee05a850b0b4622d47d7424f816a356403481e1060a093c28595e0849f02d452186c500d205c41ed86330c2a072424382eb073e1cd439d84e9246905b653583da81d702d41fd946880fb02d40f080690d8a093c16882bb00fa05b407594d2857702d424480690b6a16ec15d808680fb02d41fd838905a20c14318848900d201f448195e11252169c629407d816a122403e82d70fc656ba16bc0b500d2357423a812085a302d4034822f075e29ac4c783fb07121b14521817104ff1f44162424f85a2093c0a980b500d217343298a90849f02d4168827f00d20fec31885b51672194c1278d05139a1bec2ca42d1816a09fc03481e1045e0ebc535870d131e0fec1c486c50c2a0b5c16883a31ab20c1413882d905c2084c35587cf2a6a16645768c2485c302d4318806907f649dca8c82bd168e549425d42d9816a18c4090817f28b604ca16bca4302e21f441ed42d1816a092c2858250858b0d1c45a8fa08577005cab342af860a09e213fc4f109de0c141754255a3b24c0a128c0b507f611cc5e3836a849f02d432980b528ea2a44a85424b896a0c72123d1310169090673081831f4d07a60f495cc845f33d4117423d9aee5122117c0b508360c1c3818a4d140a02d48998a350c121b14a1980f908360c1c3819435103a46141c589c30c46291c034898f06520a04aa189591182284c05a836928da1ed414b8d77238e084a116c0010da5087e10f9058845710a4209421fa0d20b747224211a3d2003c9cf420f8022003c0188c94840b0fe456541fb8c6210fc2de834f0226374c0488cfa83d306743e241d98b4a02d208cc11925450746182946082bf48042bb41218a4624a2089c0b50b7a057c0e881130a364b2ca1595af0c1e335440e84e7009e16140e7801b2372156c09041d1816a16f40af83a5062a07a403f802503f62074328804f03a24f6458d9139099a04d40ec930e83a3057c1d280b5062a01fc01281fb103a013c32885bd0a1e141ca658e6f03a210cc129838503b203420fdd419089e094c19341d989ce16146338f72804b009405a41d1874a000406181d90da5030e000918e813f027c0ad8a46813f0fac51a860b0dce207c6698959227e027c57180c3146a182c1f5881f0dce2b8c05a89c3040630c2061c81f14863294061409f813e1c6c061c4c51385027e38d8717146a0fac40f8cd312b244fc44686e70e82201440587b5013e0a5c60689f0813f07ec4c7880b0f6a02d40e88a350a1616f402789f1040a04e458680c3099e276c05e8711013e009c77186510f6d081605a81fb131e16f40e88a350b2213c426789db017a1c4404f8ea303ca3a6a101c4f709e200d20d8d093033639820a4c0b50b86)) (q (ReplayFast.packedGroup 6 0x79c95187b7052d048613586af0d5616441c28a4307220f6a089c12121c101aeaf1829d00820702001c0db003e09c4001806b045e04f4270835b22aa0a5a035c26d0d5217fc3bc8dd7000601ac06d86ab048a21240e18d070255000e2ff827101b61de4331839b03ae161c11e8dd708d6000c18c826d236204ac122400384d61de406d86a90bfe09c41b6850303ae161c11e8dd704da1aac687845b0aba044c87e8261000635da090d0c105ba39ca06dc31104da036c3bc82710bfe0d1c6eb87310489044e8c6915722c9036e331826b04da18040e040d9aac6106489e401f803e1aac1368e7680d7305c06c401f81b61aac16e90c50d5e40dc02687231da20984802801f00d60674037886923a249ec04684db284a034206dc6ab21c903662f480d184d60602064c2f91361025618a8f6a810b0094042807f0bfe0da4236892103460bc440e8094816b0f4484f407b839e0b2202fd4c10c1a4332012c05f04b6009403d80b50622008205ac25b00be009403d808508a217fc05e8adb010501ee134808500f2114408d80a903860e6c5368d09027a0cec068402584a609a4042807f08a213bc012831105ee13c406481c902360e6c0a2807b14da0fc490080b4819303642ff80bd15b6032206cc5ff017a2b6c06c80db05a63abc6768eb081b73b1c6768ed681b33b6c1698eb280bf096c090805f004a021422883ad089e2c640dd881d038e364a02fc16b037a145c2ef805f0bfe0b5c22881d703d20e3c1a3881d01f20214040ca3d146a291c5278a4d08aa027c37389a90a7205146bb405f86b601fc16b81bd0be217bc0b585df08a2070c04081d70afe148c2f98451038601fc03c801b034606bc04284ef022617fc0ad847b09e2036c424805f049e0a1c176824d12ae036202fd409085a0d44110828b00bd036e00d845101b651fc6e78134837b068c0d7808500f2044c03f82d708a20d6c2c7877109ce09fc139801b039a06f2139c0850226068c22882d70b1e1dc413f84e706b606bc0e781bd869e113c2704135878e04d46c1416b810a01e422882d705e2146c1bf881d034646e402792c9039e1adc1b8412188a2048428d837f034635ca090c1bd049a098c12d8451010a0b5c090815907a60d1c1c7844f04e6444c3d68d7702d6430c67690ec824306f4126826304b61144042807f05ae06ec92981210bbe075c0ad8025068e09cc09ac0a9222604d2139c5ff01a106f60de83ad004906f612d8451010a06842b28179037a16440d1829b08620e8c18a82731fe24cbc85e43a3a1ba3ff49978f5e84e70c542978a3c837b096c1398451010a068408982d7250a1ae402483d3068e0e3c22786bb230a07a46bb87ad13b61f3c861900321c60a5468c81bc84b7056c137826704da000404282d708a20ee436981a302b21ab412d8f5921223fc41e98339068e033c502425b810a000436986ad0186084c3358451077205640d1825b04de099c13682d707a60d1c06787a9074635dc85143a3874628f21e9c1c309c10e8e22b83d302f214b42998ffd1ebe50540d183a287a73d9429790e287a34244676909c87971ab40ad822c8537424484e909f05363d421d1cc431f5d06de33d81b6862b3d646768f60836f1d3c23140d984a609346e783a301b1025618a83210a36114416b8095093e46e402781b704390ede16b83b6877f0b5c11680c31f190ee611680c30dbd0ede11e8464874702f4048913683f72a740bb846d0a920e2205ac1fb0169046608c80b48243048405a413d827a02d2087c10f01690d3e1a780b480ef01dc05a405380a602d2024c04901690e7e9dc80b4818b031405a439b8c0e02d21c7c7730169034e06980b4828f051c05a438988be02d21bfd3af01690cd619a80b486f712a405a43738bf602d21b8c56b01690db627e80b486d7135c05a436989fe02d20fcc1f90169087610e80b4853f0a7c05a436786f602d20fbc1f70169083610680b486470c8c05a4365a8b202d218dc31b0169042608480b4836706cc05a41c3838602d2194c32901690d8628880b486b321bc05a4357984202d21aacce701690d4e27180b4869b301405a434798ea02d219fcc4701690cf65d780b486772ed405a43338bb602d2192c4910169084e10980b486432c3c05a431d8d6602d218ad14501690c4ea1980b486170dcc05a4309a99e02d2183cc1b01690bfea0d80b485fb507405a42f1a85602d2177d45101690ba661d80b485cf2b9c05a42e5a87602d2171d2af01690b8696b80b485b3174c05a42d78c6202d216ac64b01690b162da80b4855f170c05a42818b7602d2138c633016908f630780b48477171c05a42398c6a02d2117c835016908ae31b80b48413211405a41ed908602d20f4c83d0169077e28980b483af195405a41c78ca202d20bfc64f016904c632680b48237185405a40fd8c2202d2075c0eb20b6323c72340eb891633b472140af8326063c73d4069816a17c42f185eb07ae17d403480ad816a02b4057811b0ca60f2c075815b2b0608a2075c0b5015a02bc08d865301fa16d40758507016a0f2c22682d50fc21f743ef956306224b5c14b810081fb02b4057813101fa1f743d6817e823702d43ee85c7096217043d6898f0262046c0c7817f9aee324208dc7dd0f5a35dc5f640af816a194c1e580af092e14348a087dd0fbe055c6cc40af82b6) (q (ReplayFast.packedGroup 6 0x766d29309001e50940dc81090d1e57243f9821d003a46c452d83a503f50076a128da52b9208f43b7804d0fe61a3c10e82b10a3a06e400e878b14e6221418c9068803b207402791d3284a4c2497c8da52b9208f4989876f009a0ba43f9868f043a0ac42f98a43003a304c35c823f02410136ae492f9284a4c4c347812f0fe60874026412fab924be4a1293131b4a06e4347930910924dbc0268127876e087477081cb079e0f04a118abf254d0426a128da5030101be8f88d06809b1b8440e8a430b46263c27093cf003e375ca10884925461f4caaa401f89c20ba48d880f1148e293c15689f0803b1a6c00e800f002606e40c0804d02f206f42e7929d06ea13dc35e801f0d7e0422026c1b9027206041c5898f074a1f4414b8f711cfe40348868dab1b5240fc0268681118601ba084c1810716263c2d185ed06f204242ce818f059e04ba084cf6f059e3d2201cc127021213ac1168dd70fe61ab454681c7080604c437080390ab20d3c00681250006540c0a24127821213ac11686ad1bae2a3409881c904a200e41a74109845a375c3fc87f303da100c35686af151a049c342918f038e04c428181d10bce17dc98881cf0ab2050c4c78147021244a49d28f05032a07cc4d8820113c906566a98194828f140c98884e1131e04249c392930846173c90881451e0a0de20a2c26d01a1050e0938a8d045a07442018003028609bc0ca4143880608b40018a8d015204c40938503097e1abc3b581e6823b037c3f98403038e509c28f85f30b321be4382866f0abe2e340f6811d0072092a08ec1c7103a013c8ed86ad08fe35f42709387252606c41e381a52372050c13c40df838e100c098881d009e2a34348871103da1fcc3fc9427064217cc06f824b023e12040f980151ade138206fc4030e221fcc2af80df023a051206fc71103da04c46a980dd83e6138206bc081080600e428f80dd0e222cfc17481ed01ad0376201803904960d3427b80810a36290c28e80dd03d207b418883ef1cde0b8406f855f1aa604d62d7813519da048614b90e481bf1a34a11821905090376040851f038e100c01c824b0bce01546be834d0a36147409880d7045e375c06e855f0d1a508c337821907ea1094a5982a5103609a48b540dd8496354c96f84e081af092c42487f30abe00cc88b84e08073020428f851b080604c4342918f024e2a341168a431bae179c0f687f30ff2157c01c805503de00cc92b4039845a080c01c80d70006048206bc5b701ae037c07840d797ae48540a3806d057e09940df403981ae037488b81f52372086c01c83c702420afa101c22d067e017427091b101ae445c8dc85cf003e0656078821e8103100c0408127151a08b43358dd70bce07b40ca852704060ee419f84e083df09b4133834d057d065600980f30a9203bcaf0826f0375020620180810e2207b40b6c24b01ea46c427081c3028b55c48cb40f5910a0c640d040818806092c5af81c7026202043358dd705d207b43fc80f509ee0d3412384e1006a035c293801301e603bcaf088ab03761f440ca40f58cd6092c2f785030d6202fc29385911aa6015c89484e125260d6ca8683c5078e021c74086d704d229ac05a40bf8032004c00b82128103100c12585f3103a013c0a281e903da39bca1080bf01ea16cc94785170bce0d3417e816d0a4e080c96d8a05135228f4082808082db004cac78caf2bc10516201824b16be071c098881d009e088427b834d048e13848d88035148607bc0b6814483df17bca108215109105b615b82a704d217cc2f786f90e0a1e2c91a878d0a4a0f646399117084607bc03f816c844317bc0988503044208cc8d892a3251d08ce2018a430496071c27081c314d20fec4c781292252005c02b8d2d0f460e7415d42218bde04c428184030496071c29085230f162124951881109c2164402b8d7c81d708b4370800d038e100c09880eb0bce140c25f81cf049607346ab80351aa6363427041cd8496073402c822104262124019807f08d24a8c03641cd839a0682110c05904ae084c009807f0a6e4e140f9806c8427021c05481e789461382070c1c7080604c40709340839f071c201813118220ac49a040eb81d608b40e78387182609d20e7c131038e207402786e1001a047c273834f01d608b420186fd29de14842bf95c90f16212424387b11036373c1dd83c704ea3a040128bc481d71b84006813123a60af410d81cf09ce0d3c07594ef0ae503ae1168403070e304c075824f01e1073e8e9822d0806092c0d0824d039b0bac07840eb81d6417483b82dd1c9106f627891d9253903b64c78183033a063c0768f6b284a092c0d8c06509e209520b5d51f131d051607881a0826b42ec6708fa4825726c44cc81fd13c9049600683052a5d045616b823d1bb904262d485a31731007e3bc826d04d61aa435586690cc6007c084811504720f3208ac11b022a290c16b821326220dac1218848822b263c2d185ac821301b4a868a43131e168c2cf909c803f09ac35786ab003e479c211806d85ea01b200fc32f0ef208a4130826d04d61abc355869b0392046c0848cd7024a04541fb95e322b6007c1af835726fa1efc18c9577051e263c3bb8245036a011c84e85ab036208cc0cd867b114234ac715401f8242042408d811519ae04948ad825d03921de4114826b003e1aa43558391213a) (ReplayFast.packedGroup 6 0x3aa07ac0a30ade2f940138366814717fc6098e3b17ca009c8e9887318c238b4704823d0a9a14ec13884fb1d1217e46fc81eb09f2224c23c8e868047009c05180f5004617fc630823d0a76042613884e70085008e011857b0bfe21cc0f840f58146008c24580271b42042427385ff053e480c07a41099b42009c13884e70bfe31842a180f5815e3db2011c48b01ea0424609903b09e217fc2778f21131e474c8818071201231bc45088a723a2008c95d91f704460a3c05e8ed48213122c07a8da1004e0b5c084823d0a360aa2084c2d7004e15b480480f71daa13c42ff81b31e4233947b6822317d2441207ac5ff01d503b668e852681d7263c157845118c1028e35f802704f6028c070898f0d7e09ec201839b1f5243540ad84f109de4e1c78684e103ca0c1c16c820481c305fc16a92ab09ce010c4c782af248d028e0bf8d6d004e05e405181c503623d6a06fd0bf21d2323c73840a39f52060c731403781c600dc87280eb21de05e420180df0cee43fc07090a504d2095c1319073206e40143aa843723423c74af0803101463b42070c1850322038206fc17921b603b484c81850322037a076c26904ae098c832902f1ff21d5421b867923423c44af080311d92028e18193fc806f03ac87780e302f200dc05180872bc2015c02c8f251f7240fc253808d01da09a41319073201a1d4414a9347059a4c8a076c0e3030a42b2051c0eb095600dc877817f0806129c9f480a302f200dcaf09387010e005c253808d01ee05348ad81df280a03b43a7847681db3df40bd8fcc8147100c16a85290a9e03d4076804f1bc2028c34b832a81eb3dec0bd8fca81d743bc07190e5051203ac2a784e481db02341cf815b06b903ae2018c11011a39dc87f818f0e9e291c7b381df10e5038e0bc85a301c603ac07690ef0b2e33b48628037010e015c2c88a4281db39dc24590ee81d7067407180f505ae04245f8816517de03b407e80ea8213038c0bc805b092a4c540c98f7719da3d7207ac5a3148503b65f88bef01da08f48ec833c81db038c0b292030326382a075c4d10bf2160430b40e38b2e17fc1e590e501c639dc0cb82dd1ece17a486240e384de42940c6819901c33ecc6a98f6681bf3eac6a98f5c81af0f241e0844b06ed02fe0c881851ebe31147d740bb8d5a08b2059c0b3017643ec3a5907481771d543a4906e816743ac835874d21e1008610f8021001a02ca03cc23d05aa14ec021402180f20082059c2450e8e044a056c6a90459025e331866b0efa17240ab408185ae08f428d804280f31d34089406fa1e2431c6478e7880cf0d045604045875e0b42021c34f0bf2075c012c3c30159008602290e6803f147c2e6401d80e20a5c9e784e080230b8c04b8c94801b100c010801f003a08240f68dd7045a508438886e109e213bc1888e6f099e00348d6801100b609d413c81b9068a10f41554011803e007410484e7026207b438883111bae13c427784cf1cde46b40e380210fd608b4008881d009e12046ca8d7d2a3e263c01280b28043007c00e820903da375c38886e1103a013c0e3811f0622003200fc01d041207b46eb81e928421c44008822d1cde1f3c00f8591026a290a00fc01d041200440f68dd7045a07a4a1087111cde1f3c3708311001a071c098824b103a013c02b802118124ef443f870b251e2b643db81a902e10076008876f00721dbc008801d003e092c02187111092091c1a682b90342121c07840438ede004400f801d0386092c8cb9571057206840338cd7008603c2033c01d0236004400f824b0ede070c3fc8129002a534c6a991972ae20ae41a6951702620724040834f18fa13a40e6401f8ede00740e1801109e213bc00f8015002e003c032805b00ce11fc0dc806f19ae037c021820b2aee03aa037c11b22b604cc05d82b91abd007e00e81c9103a013c08d81310ede139c2fc84f10022007c08d80df0a3e35f200fc01d03922074027811b0262139c2fc84f10386007c2a481bd026207cc00e81c3131e046c0e48011103a013c0da824100de323c076406f9bee385c0f289c2803f2f14974801306e5007600f84f1003e00744c7881d009e04c40e384e700da0ddc9c3834f00ca013607981bc803f00744c7876f0022092c0368377009a038400f80d7267a179a026c76f002246c407a81c70262263c1bb824b103a013c04085f909d213ac01a9387017e4e1200fc76f038e00442ac855f01ae354c9c3401d8ede0044370881d009a1fcc00e8321003e290a00ec04d0ede004400e824b00f201fc0e38131103a013c04084e102da072c01085f9097e084a026c76f0022007412580790e22212401092a309c100860e381310dc22074027812509d6035c2fc401d826213c400e8015001e079a00ec76f003a212428084e0803b0074008876f09e2047402680210901013627384f1038e04c440e804f08f613840e593870bf2053c8af401d80221dbc27784e709e2071c098881d009e009403f80790902304c95c95290cd6375c34881d10bf20ba43f987f9003a157c0b3851f034606bc92b81f3070a058200ec079004a02fc8af4011a3a61a3c97c81090ede00440f6844508820a1438840119b4a1dbca1281b90d1e4c24ae48131003a1c446eb942110921c2c9b781272612003c0088da5284a06e40848a731812013403780e2809b06e48d881e103f5)))) (q (q (ReplayFast.packedGroup 6 0x8ec0ad802104520abc0bf82d500a2055c057805c80a3014411d814880a300ec11d845102f2304c06680e0807708ec035815b00a2100c01d4051804208ec035815b0176030c03d840300a101ee0108451003901ae010845105aa018411d805d279e4b7c9c38bb703ea00743e884f107760f1c051840302fe08ec157802102b64b7460880f7058e469c18c888502ae423a030c1ab0071017601083d2807300840e184e10bfe4e1c11581f5077600e408d80a91ad500e61158bb7270e07d496f93cf0072054c256815b001a077401085650fa201740868885080613c42db405d8042056c18c825f0761013601084e0807300841cd804d04e200e2026c0850042056c02693cf25be1f4400e805182c643fa026c0210736138201dc0c3015a343a01cc4f101b9008602883ad00ba00ec157815b00420c2408787ad1aee0fbc2ff87110e6202f456d8ede804300ec035807b004201ac02883ad007608ec0ad8403089e00e412985ff0e221cc400140218bfe023401d802107aa08ec0ad80c300d601441d682af01de1cc4235800303560184062804c811b00ec035807b880616fa035c0510042056c14b87d100d617fc03d406b80d600ea03dc7110e620232035c403253101461d68051007608ec157802102b60c2c035879f0fba161c0f6820d07e6112c1e480b106160c1c346844f062201ea058d58f04e2120a03dc5870fba09c42ff870f046a1b6460480ed0bf101ae0f683ad06160c1c346803b089e0abc0ad8541062217fc387405d804201c2028c02100e2106c01d82af02b601440f69435298a17fc17340518bfe0d4c013403b804201c41d682710bfe0d1c01d83350612043c11e83ef0c0900ee13883470bfe00840388026807310641c083bd283100860ad84510076054c0288323015a0efc1dc822d0b02036c1d6806b0072033c13385ff0042291a01cc03b02b6054c1d68451077e17cc2ef83b9018602b403485ff0f6e00e41a6845a8073114401d815b02a60efc02883ad00d6177c1b285ff00720ee42c0822d01b60c8c9fc80b080a3146c1df403b810a0eb422881bf038201a419185ff00a2054c901824b007616248ec83250236009a028c451037e057403482d7047a146c03d8330809f054c2ff83ab055e455c03f82af22ae048c0dd805702b608f4177800d29f201444248131103a013c1c4851b0a3a147c00d805d0abe1e9c1a584c115ba574c68a405d8be617bc2a9844280a30abc09183ed0752455c0dd805700fe0e24657851b0a3e05dc1599138807b046c0e48051007a0a346c681db0cfe549a008c11b00ba0974008917c823b01a408d81cb1ad2057a08ac1f70066354caf09386802f08acaf0808703e6005c9c24069878601a2089c5210a3a173200fc523003d03fe3e880d9081e3eba07ec14d01eb0b1408a40efa412345c3e640df916a2d9456440d9a1ca431467690ee81a33ec46768fa4815f072c2c140a3851243ba04fc401013a05ec702409d9f6238546478fa4812f0ad4028407982ea429a021cf9903363852020c043031e064472a403d807a0104171404d889e094c026405f883a05c2026c3272ac5010e29e80431ea2066c7024043804a195c026403b8076010c6cd82dd1acd010e2458c8f1ac500ee5ef8bdb19da2f4a013ca4f004726a404f8a4c8027072c9de84eb0085000e011802700ca000c14880df05aa100c0bf803b00a23d8c2ff898f08a20abc0ad80f708d611b433380130a4e010c2748a4700be43e43a490f280bf0e6c9bd8ed880a300940bf82d510e601042a784dd09a20cac021866700be03bc2288526807705fc16a802702f2063c7b188730a9e1374268805f0085000e0ad8023000609140bf805108a2100c15780ad045a030c687866b0cc6023400e85c9075a4a6422782f722ca098487a954b0bfe00ea028c0030046091420190f902fe056c0288a47015a173411680970efa0c1c526881f149d014616280ad045a030c357808d1a1e0a5c0b183a101b1000e344807900060194300898f015e06747b6400384e201e401187230006474c2f480d10139000e03c80230e46009c07e81df09a208b402180030be201440e08265013b0a4c16189da80f31a2401382d502fe01e40bc8451055e0dec0ef84d1045a0d0c0214079804a4b8c16a8689004e0cac009800f0bfe0dec8fd81f1058201e4162817314b60dbc275929280a301442f44065804639c202fc04101de456c9e4402380460f2c229827d00be009c5f2804d1c323a0c20182d50bfe056c27384ef09e205a49c38df91726079422a8ac50a960abc0f8898e809b05fc026405f82fe009c6478db300be013603280e1021205e4026405f991e0cb422985ff09e228d44c79387055e017a011c5ff004602746d983491ad90276011802709ce03fc07a80a3053e027490191fb22023dd488885311479028e01380f523a613c42778c1318c2084408980a281ff056c01180bb2199028e8078f29221e41048888f7501fe45440f54023804e008c7318be501463a242ff80f599ca09c427385528147028c73d8be5004e03d404684ed265a38642ff91d31c5a139c08e8c610a86290c70485a316b904762ff84e7265a0a7c90181b881eb1e042ff8be5004e474c71680f50a520894704811384e2139c2a140f5a3a638b40518e7b2406146470440a3814615ec07a887303e2) (q (ReplayFast.packedGroup 6 0x122c6478fbb1f5a002c2ff824901d5002e0008497012e323c7d640098002045416d8403001215f40ab803d05b608a408d81c9272a00d4056806e80130b14a8b919729a204740fc8076800f0004174400582b600141798007000217340bf82d50806009400580090022004c11b806d03922a440f08189002e01bc10780872bc200540c580611add005e0ad80a500cd004e005800502b603c2008c00b000a056c007d1b101e100260038001131e002c0038001001e01b400892df001100460058007080605fc00085cd0a5601bc02884b7157a030432d8173296635142f28592801f002c003802508060b5400085cd02b6072466b8a91075e0114007811525be4a8c02085cf0021003e0058007000229ac1d780050806429c21b8a43028205c47cc40098fa20022005c00708060014179844f0742000401282d502fe173400582e100be1f4408982d905ca15841e088f08017001c201800505e6113c1d08001131e00dc192829680130a5c01b40079486001c004800f00160c52007c009000e3d7c005c00b131e0014125804d016a10c40ad802100e24f3c01c815100ae0d7c00382f3136e26740e980830062006c044808f0122052c56888850256109406389f901f6040c42d88cd072d002e0048007049600144c7802100e2013401c80b50862002c68a8a9d003203cc1bf85b1133a003c0e98411016e020a007c99d020a27e2005c0050496056c004898f009a02d4218803900e200841158a0b133a074c04180310092449404780932546140c51392250f720362004c0070b463d7c125817902f63ebc02b92e90106074c17189a8800f092c00282f302b600ec98a8d53000e290c2d18009022a3ebc09f8a47116a1c844db80c905f605f44d74009849600ec98a8059000e290c2d180331aa604b4004801700da25140f480fe8013092c01d93152a0608f409680071486168c0ad90e7121e00240ab823903ad0026002824b00764c5402c80071486168c6a982f30fd625141d383ed0892107c07f40078076263a002c00f0026092c5218269016a001401d825f000e168c4c74007849600ec98a80591aa609a405a90dd1f5e001c9d99032800f22848e8824b04d202d486e803b262a0054019800900e61b8c0038673049600ec98a8059006642ec6bf90331ffa06dc017875d066e085c873828f21c60cbcab892011a5a15141b04009914e092c01d931500aa052c023808b217600a442d813b131d0016009802b21ba004c0158095001e010c521859b049642f40168fff06721a0c44188931132226c43c8881119623a498d80050096002400584c30d2a020c1a6814b073207f4065402d84be092a015c0430026092c007802d062a33b4015825f1fe100ae521859b0026092c90f833900561eac449889906be21e4440810b01ca002400580e701a2015c68a81e30d2a01cc018801b011e032c0a5402d808600fc009824b001e3d7c85d80631ffa487c19c8893112e22648e8891b10ee2204465892500ca3ebc02b806b20661a8402e802d21ce01cc9748071063e001c0e381311afe0e543b4835f06c6438487286b124f2204427487d70d3219b491a402d805a056c0e98695020e1154004800b0462029c16591e280d7004c00782530495019648d824b2766094c81940638026092c12f800e80bb10d499740438026092c0078269008602d201fc0130496003c010898f04d202d401f8043833e06447af403f8026003c125802104d202d44c78d530fd6067c05f4013801e01740008311004a0b540bf801304d210ec1d383a1007e010c18793bc808700040b8804280bf1e0c17040438002027c4c7403f8002263c01282d502fe173401f854b15d607242ec80df013900fe00085cd0aa20c2c021800302b612e439840138002263c0358311004a100c16a817f0b9a056c06b8079008214fc2a8854b0616004c01f819b008601d4032404382b6134c388403fa122323c72a4013a13e263c0c28043002600fc9e1844b2ac6017a009c2770026018a03cc31104be00042e6898f0806035c03c831308ce056c0428f511d7a3fa40bd81d31f322a540508299041a01ec850408583223a7c2ff8ada80f717fc3884079804a100c16a80012ada00cc2a8854b2a96480417e812c80d7100c037826900f101762018001001e01740378269030d018617f828d09aa152a02ec0010b9a003c0ad805100ba018403380a5131d0186201958a80bb100c0bf800102b62a4403680c125462b5c16f405182b6058a007c15b034215a400085cd080601442279075001e4ba498a8b49262601b40b192df157a0df4295400f8342100c83a8051089e290c00085cd0ad2056c0078057002e3e440368a91131e04fc0334051834200044c7856900a2017402b8f9080bb01440d084030ad241d47c88001010e100c0ad852b14b60e841ba8abd02c501460d080010ad205ec02893151e9101460d0817b004a100c16a80010b9a15a40ad800f00aa005c6918f031e92152c0f28acb09d202ca026c1a9007100ee0d180388003100c2ff82d5000200ec02885870476056c010822900c20abc2288179081a01740e593cf015e038414b87d101450006228803b034e0144a698587035a018411d82af02b608b4000866b0d5e100c2e482d5182217fc11a83fd0ffe542c10c8c5b12860c7c57095ad097e449402640518806) (ReplayFast.packedGroup 5 0x20140008019131e07fc00c898f0a52001400a80091485000600283fd100a14a421785ff146a26a4103898f09c2054c000835b279e009422a8a43003a1f442cd90ca801f001400b81ff131d00260ad8005085e0ffc527816306aa50c45094005949a00244c78031000a08f41ad8a3d02b6291c2ff8a350506256489f882d0012263c01893cf148646c4014800f142e32944f1400f82b609c42ff8009131e00c48d88a43000a17845238a3505062594432896310c6256489f8609105a0f840198bbf135a27d417c8917246200b44ef838b07ea004c0aa8219001e4a4c2e583c701f20444a1e8098801f004c000800f244500a60ad85ff0012263c01891b1148e28d4141896510ca20b41f093cf000210bc21592a3259a284c4f880f122c648c4502838b001f56e403f8180800b09c40ad8009131e00c4000842f03ae003c01a8849009e17fc4b492a30052054c2788ae5000900d60ad85ff0012263c018800f009e00045238a350506258c4318609105a0f8437380330e2202f44d4912f147a257476a852f03a900b60ad8a470bfe28d4141896510ca256489f8609105a1b9c004898f0062101411382a114120e2c5df802d1485003e0ad85ff0012263c0188a47146a0a0c4b28865105a4f3c2178a13140a003c1134033823602a405540318012263c00c802f935207f44e1400983fe002451e8207005e335c4d4402f940a056c52385ff146a2934141882d0dce0e4c0188207149e26a40ad896510ca291c08c802f254612dc4ed840705f60ed44f8809b01a900c60ad8393148e17fc51a828312ca219441683e1085e102c00784388013081c4d4803103fe14a40ad8271023610bc42481d70012054c008403182b6291c526882d00620ecc20489c30636281428291928063056c2ff8a35148e20b4141896510ca07fc017c15b148e046418d89db0a0a1bda016c159002500260ad80088057056c523881f1499002e14b800a8053056c02940258b0e03a200fc0a91a09006e00083328027000400940198042070a00bc13d0735005662481f8802700e40df401180021732005c00b01be0042005c27100160c5c3e8802102e2330465f801102a617fc0718fb90b9a0c440808307097a0c2a005c02102e21f440a9815b1f2a004421780e31f72100c005844f002609bc05680bb04b23e247e383e71f15004e0718fb90806002c0ad8fbf0eaa291a004c28100110046010898e801717fc0a980111f82004c7dd8001131e3ed40bf800104e2330c66284f10212002c9ca81f3003e2f1402d915f041e547a009c0111f82330c6628ced09163eb47da80d31c3d00460ad815301763ed2005ce1f02a6))) (q (ReplayFast.packedGroup 4 0x24521815b0bfe0004010898f000a20145238027149a28f405c830d140900260028001005617fc4028a3500120b140138a3d07e202e46c384550f5a35dc18e400984e2001400085ff00120d640114009800217fc010800d0012003c00180f51479003e0ad85ff146a003c523400982b617fc0068a35148e0024007c6e7149900262ff8a3508aa0004010898f0b52000c07e90c8800b0014527400787e2558a002c271000207a490283290042263caac951e8003288c0008a3d000a2814003804f131d001e0008a3d000a281466b8484800b056c00481cb000e293c2178163000228f4002832f001e284c009898f040e2cd44d48a43022e020427583008027056c0078a13071a0f74004842f000e058c5278013084e03c446f84ac8027056c1388009001e284c217800702c6293ca8284c903e9003e0048005279e108c4c782a30909002621789c309c2003c0024007800a001c4e18009001f005c2eb4009805e001e002822f0b0e006c6458485131d00060028001149e001c0028001149e263c10389a9191607fa000c15b0002291c4138005085e17fc51a89db05f61bac004898f002e13841ad91b113e20ab4521400982b6291c000882702b600142ff8a3513b6291c10389a907fe05e4375842f001e465c8d8835513e2026c1c883de8003) (q (ReplayFast.packedGroup 2 0x56c13885ff0002000c1a383f3061607b42c380690042072418982fd0172545c54881d908424fbca85807d0022007c09b85948007056c0008021000a20142ff8a35148e00ac0048a430c56003c2948027149a0b6c18983f124c21b9c4e1800b0b42001caa183e5001a25641c18003227e27c40b78808801f) (ReplayFast.packedGroup 0 0x54c002800100060834010816a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37464 : (runProg 6 (evenMask 217) (s37464,get4 s37464 0) p37464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h35 h60 h72 h80 h84 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have good : Claims4 f s37464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3208,(R Z7534 u35 35),(R u1 Z3 1)⟩,⟨(R u16 Z783 16),(R (R Z4833 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1552,Z6048,Z1552,Z1552⟩,⟨(R u45 Z2332 45),Z6752,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z182,Z3417,Z7672,Z182⟩,⟨(R u93 Z1070 93),(R (R Z5048 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1815 u97 97),Z6208,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2531 49),Z6868,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z475,Z3719,Z7818,Z475⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5507 u60 60) u124 124),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2022 103),(R Z6414 u35 35),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2775,Z7108,Z2775,Z2775⟩⟩,⟨⟨Z569,(R (R Z4740 u8 8) u72 72),Z569,Z569⟩,⟨Z1408,Z5748,Z1408,Z1408⟩,⟨Z2230,(R Z6576 u35 35),Z2230,Z2230⟩,⟨(R u49 Z2895 49),Z7309,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3267,Z7576,(R u1 Z37 1)⟩,⟨(R u84 Z924 84),(R (R Z4855 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1590 93),Z6084,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2365 109),Z6793,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3500,(R Z7700 u35 35),(R Z268 u8 8)⟩,⟨Z1120,Z5208,Z1120,Z1120⟩,⟨Z1854,Z6248,Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z6912,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z500,Z3774,Z7851,Z500⟩,⟨(R u93 Z1281 93),Z5553,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6456,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2811 u39 39),Z7153,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z585,(R (R Z4759 u8 8) u72 72),Z585,Z585⟩,⟨(R u84 Z1444 84),(R (R Z5851 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2249,Z6636,Z2249,Z2249⟩,⟨Z2989,Z7351,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3305,Z7618,(R u65 Z70 65)⟩,⟨Z979,(R (R Z4888 u8 8) u72 72),Z979,Z979⟩,⟨Z1645,Z6124,Z1645,Z1645⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6817,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3572,(R Z7737 u35 35),(R Z299 u72 72)⟩,⟨Z1143,(R (R Z5265 u60 60) u124 124),Z1143,Z1143⟩,⟨(R u109 Z1917 109),Z6288,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6987,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z522,Z3828,Z522,Z522⟩,⟨Z1330,(R (R Z5614 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2170,Z6494,Z2170,Z2170⟩,⟨Z2840,Z7187,Z2840,Z2840⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4780 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1487 93),Z5968,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2279,Z6676,Z2279,Z2279⟩,⟨Z3038,Z7387,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3335,Z7648,(R u65 Z127 65)⟩,⟨(R u84 Z1028 84),Z4967,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1737 u33 33),Z6168,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6841,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3620,(R Z7778 u35 35),(R u103 Z346 103)⟩,⟨Z1190,Z5441,Z1190,Z1190⟩,⟨Z1968,Z6380,Z1968,Z1968⟩,⟨Z2734,Z7029,Z2734,Z2734⟩⟩,⟨⟨Z550,Z3877,Z550,Z550⟩,⟨Z1368,Z5670,Z1368,Z1368⟩,⟨Z2187,(R Z6536 u35 35),Z2187,Z2187⟩,⟨(R u104 Z2869 104),(R Z7259 u35 35),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z722,(R (R Z4813 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1504 29),Z6008,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),Z6710,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7508,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3232,Z7547,(R u1 Z9 1)⟩,⟨(R u16 Z790 16),(R (R Z4837 u8 8) u72 72),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1556 29),Z6056,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),Z6759,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z194,Z3456,Z7684,Z194⟩,⟨(R u93 Z1083 93),Z5058,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,Z6216,Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z6875,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z482,Z3733,Z7826,Z482⟩,⟨Z1231,(R (R Z5518 u60 60) u124 124),Z1231,Z1231⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6428,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2780,Z7127,Z2780,Z2780⟩⟩,⟨⟨Z573,(R (R Z4745 u8 8) u72 72),Z573,Z573⟩,⟨Z1412,(R (R Z5776 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2235,(R Z6584 u35 35),Z2235,Z2235⟩,⟨(R u113 Z2933 113),(R Z7323 u35 35),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3274,(R Z7588 u35 35),(R u1 Z42 1)⟩,⟨(R Z934 u81 81),(R (R Z4859 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1594 93),Z6094,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),(R Z6797 u35 35),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z281,Z3506,Z7713,Z281⟩,⟨Z1127,Z5217,Z1127,Z1127⟩,⟨Z1858,(R Z6258 u35 35),Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z6950 u35 35),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z504,Z3797,Z504,Z504⟩,⟨(R u93 Z1293 93),Z5572,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z6468,Z2136,Z2136⟩,⟨Z2820,Z7158,Z2820,Z2820⟩⟩,⟨⟨Z599,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),Z599,Z599⟩,⟨Z1451,(R (R Z5869 u60 60) u124 124),Z1451,Z1451⟩,⟨Z2257,Z6645,Z2257,Z2257⟩,⟨(R Z2993 u124 124),Z7357,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3312 u124 124),Z7626,(R u1 Z89 1)⟩,⟨(R u84 Z1016 84),(R (R Z4899 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1654,(R Z6134 u35 35),Z1654,Z1654⟩,⟨(R Z2456 u40 40),Z6823,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R Z321 u8 8),Z3582,Z7749,(R Z321 u8 8)⟩,⟨Z1147,(R (R Z5300 u60 60) u124 124),Z1147,Z1147⟩,⟨(R Z1946 u40 40),Z6352,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6999,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z534,Z3847,Z534,Z534⟩,⟨Z1347,(R (R Z5635 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2174,Z6506,Z2174,Z2174⟩,⟨Z2845,(R Z7229 u35 35),Z2845,Z2845⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4799 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z5980,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2289 u124 124),Z6682,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3044,Z7394,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z139,Z3352,(R Z7653 u35 35),Z139⟩,⟨(R u84 Z1032 84),Z4981,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1758,Z6180,Z1758,Z1758⟩,⟨(R u113 Z2511 113),Z6846,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z429,Z3639,(R Z7782 u35 35),Z429⟩,⟨Z1196,Z5460,Z1196,Z1196⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6386,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2749,Z7064,Z2749,Z2749⟩⟩,⟨⟨Z556,Z3881,Z556,Z556⟩,⟨Z1383,(R (R Z5702 u60 60) u124 124),Z1383,Z1383⟩,⟨(R Z2211 u35 35),Z6548,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u104 Z2876 104),(R Z7264 u35 35),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z741,(R (R Z4817 u8 8) u72 72),Z741,Z741⟩,⟨(R u29 Z1509 29),Z6016,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z6720,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3179,(R Z7513 u35 35),Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3242,Z7559,(R u65 Z20 65)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z4845 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1566 29),Z6064,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),Z6767,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3465,(R Z7688 u35 35),(R u65 Z226 65)⟩,⟨Z1101,Z5093,Z1101,Z1101⟩,⟨Z1846,Z6224,Z1846,Z1846⟩,⟨(R u113 Z2555 113),Z6880,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z488,Z3758,Z7834,Z488⟩,⟨(R u84 Z1238 84),Z5526,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 Z2067 104),Z6436,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2784,Z7135,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4749 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1419,Z5800,Z1419,Z1419⟩,⟨Z2239,(R Z6592 u35 35),Z2239,Z2239⟩,⟨Z2946,(R Z7334 u35 35),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3284,Z7596,(R u65 Z62 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z4871 u8 8) u72 72),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u16 Z1623 16),Z6102,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2409 109),Z6805,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z291,Z3533,Z7724,Z291⟩,⟨Z1133,Z5226,Z1133,Z1133⟩,⟨(R u104 Z1862 104),Z6270,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2612 113),Z6964,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z508,Z3813,Z508,Z508⟩,⟨Z1309,(R (R Z5584 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2152,Z6476,Z2152,Z2152⟩,⟨(R u103 Z2827 103),Z7166,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z606,(R (R Z4770 u8 8) u72 72),Z606,Z606⟩,⟨(R u29 Z1469 29),Z5935,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2267 u60 60),Z6654,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2997,(R Z7364 u35 35),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3316 u124 124),Z7636,(R u1 Z100 1)⟩,⟨(R u84 Z1020 84),(R (R Z4903 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1658 u80 80),Z6146,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u104 Z2475 104),Z6827,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3591,Z7760,(R (R Z325 u8 8) u39 39)⟩,⟨Z1158,Z5418,Z1158,Z1158⟩,⟨(R u104 Z1951 104),Z6360,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u84 Z2673 84),(R Z7007 u35 35),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z541,Z3857,Z541,Z541⟩,⟨Z1353,(R (R Z5651 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2178,Z6514,Z2178,Z2178⟩,⟨Z2853,(R Z7239 u35 35),Z2853,Z2853⟩⟩,⟨⟨Z671,(R (R Z4803 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1495 93),Z5988,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2294 u124 124),Z6690,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3048 u124 124),Z7491,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3359,(R Z7657 u35 35),(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1036 84),Z5005,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1762 u97 97),Z6188,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2522,(R Z6851 u35 35),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z3674,(R Z7786 u35 35),(R u65 Z446 65)⟩,⟨Z1200,(R (R Z5478 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6396,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2757,Z7085,Z2757,Z2757⟩⟩,⟨⟨Z561,Z3885,Z561,Z561⟩,⟨Z1394,(R (R Z5714 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2218,Z6556,Z2218,Z2218⟩,⟨Z2881,Z7276,Z2881,Z2881⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1529 93),Z6024,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2323 109),Z6736,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,(R Z7522 u35 35),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3261,Z7567,(R u65 Z28 65)⟩,⟨(R u84 Z920 84),(R (R Z4849 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),Z6076,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2361 109),Z6774,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z244,Z3493,Z7695,Z244⟩,⟨Z1114,(R (R Z5124 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u104 Z1850 104),Z6240,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2574,Z6895,Z2574,Z2574⟩⟩,⟨⟨Z496,Z3763,Z7845,Z496⟩,⟨(R Z1251 u72 72),Z5538,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2084 45),Z6448,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2792,(R Z7140 u35 35),Z2792,Z2792⟩⟩,⟨⟨Z581,(R (R Z4754 u8 8) u72 72),Z581,Z581⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5840 u60 60) u124 124),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2243,(R Z6600 u35 35),Z2243,Z2243⟩,⟨(R Z2970 u60 60),(R Z7344 u35 35),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3298,(R Z7604 u35 35),(R u65 Z66 65)⟩,⟨(R u84 Z968 84),(R (R Z4875 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1628,Z6116,Z1628,Z1628⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6811,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3547,Z7731,(R Z295 u72 72)⟩,⟨Z1137,Z5249,Z1137,Z1137⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6278,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2616 113),Z6975,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,⟨Z1321,(R (R Z5595 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2161,Z6484,Z2161,Z2161⟩,⟨Z2831,Z7177,Z2831,Z2831⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4774 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1483 29),Z5960,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2272,Z6664,Z2272,Z2272⟩,⟨Z3018,Z7381,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,(R Z7643 u35 35),(R u65 Z117 65)⟩,⟨(R u84 Z1024 84),Z4911,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1733 u33 33),Z6154,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2491 49),Z6834,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3613,Z7767,(R u103 Z342 103)⟩,⟨Z1177,Z5434,Z1177,Z1177⟩,⟨(R u104 Z1961 104),(R Z6368 u35 35),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2713 113),Z7022,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z545,Z3873,Z545,Z545⟩,⟨Z1357,(R (R Z5660 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2183,Z6528,Z2183,Z2183⟩,⟨(R Z2864 u40 40),(R Z7248 u35 35),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4809 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5996 u35 35),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),Z6698,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7503 u35 35),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3382,Z7668,(R u84 Z175 84)⟩,⟨(R u84 Z1040 84),(R (R Z5018 u60 60) u124 124),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1800,Z6196,Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R Z6855 u35 35),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3708,(R Z7790 u35 35),Z459⟩,⟨Z1210,(R (R Z5500 u60 60) u124 124),Z1210,Z1210⟩,⟨(R u103 Z2015 103),Z6404,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2769,Z7097,Z2769,Z2769⟩⟩,⟨⟨Z565,(R (R Z4736 u8 8) u72 72),Z565,Z565⟩,⟨Z1402,(R (R Z5735 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2223,Z6564,Z2223,Z2223⟩,⟨(R u104 Z2885 104),Z7285,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z776,(R (R Z4827 u8 8) u72 72),Z776,Z776⟩,⟨(R u93 Z1533 93),Z6034,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2328 109),Z6743,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3199,Z7529,Z3199,Z3199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3209,(R Z7536 u35 35),(R u1 Z4 1)⟩,⟨(R u16 Z784 16),(R (R Z4834 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨(R u45 Z2333 45),Z6753,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3422,Z7679,(R u84 Z183 84)⟩,⟨(R u93 Z1076 93),(R (R Z5051 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z6210,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6869,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z476,Z3722,Z7823,Z476⟩,⟨(R (R Z1227 u8 8) u20 20),Z5512,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 Z2029 103),(R Z6416 u35 35),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2777,(R Z7109 u35 35),Z2777,Z2777⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4741 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1409,(R (R Z5750 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2231,(R Z6578 u35 35),Z2231,Z2231⟩,⟨(R u113 Z2921 113),Z7313,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3268,Z7577,(R u1 Z38 1)⟩,⟨(R u84 Z925 84),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1591 93),Z6086,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2381,Z6794,Z2381,Z2381⟩⟩,⟨⟨(R Z269 u8 8),Z3501,(R Z7702 u35 35),(R Z269 u8 8)⟩,⟨Z1122,Z5209,Z1122,Z1122⟩,⟨(R u104 Z1855 104),Z6252,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2586 49),Z6927,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z501,Z3793,Z7852,Z501⟩,⟨(R u93 Z1286 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R Z6458 u35 35),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2812 u39 39),Z7154,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z593,(R (R Z4761 u8 8) u72 72),Z593,Z593⟩,⟨Z1445,(R (R Z5863 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2251,Z6638,Z2251,Z2251⟩,⟨Z2990,Z7352,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3306,Z7623,(R u65 Z71 65)⟩,⟨Z980,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z980,Z980⟩,⟨Z1647,Z6128,Z1647,Z1647⟩,⟨(R u109 Z2424 109),Z6819,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z300,Z3574,(R Z7738 u35 35),Z300⟩,⟨Z1144,(R (R Z5282 u60 60) u124 124),Z1144,Z1144⟩,⟨Z1924,Z6290,Z1924,Z1924⟩,⟨(R Z2651 u20 20),(R Z6992 u35 35),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z524,Z3829,Z524,Z524⟩,⟨Z1333,Z5621,Z1333,Z1333⟩,⟨Z2171,Z6496,Z2171,Z2171⟩,⟨Z2841,Z7203,Z2841,Z2841⟩⟩,⟨⟨Z618,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),Z618,Z618⟩,⟨(R u93 Z1488 93),Z5974,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2281,Z6678,Z2281,Z2281⟩,⟨Z3041,Z7390,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3337,Z7649,(R u65 Z128 65)⟩,⟨(R u84 Z1029 84),Z4968,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1753,Z6170,Z1753,Z1753⟩,⟨(R u113 Z2506 113),Z6843,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3632,(R Z7779 u35 35),(R Z347 u72 72)⟩,⟨Z1191,Z5443,Z1191,Z1191⟩,⟨Z1969,Z6381,Z1969,Z1969⟩,⟨Z2742,Z7030,Z2742,Z2742⟩⟩,⟨⟨Z551,Z3878,Z551,Z551⟩,⟨Z1369,Z5694,Z1369,Z1369⟩,⟨Z2188,Z6542,Z2188,Z2188⟩,⟨Z2871,(R Z7260 u35 35),Z2871,Z2871⟩⟩,⟨⟨Z724,(R (R Z4814 u8 8) u72 72),Z724,Z724⟩,⟨(R u29 Z1505 29),Z6010,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6712,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7509,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3234,Z7548,(R u1 Z12 1)⟩,⟨(R u16 Z793 16),(R (R Z4838 u8 8) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1557 29),Z6058,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2338 45),Z6762,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3458,Z7685,(R u1 Z195 1)⟩,⟨(R u93 Z1088 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1838,Z6218,Z1838,Z1838⟩,⟨(R u113 Z2552 113),Z6876,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z483,Z3739,Z7829,Z483⟩,⟨(R u84 Z1232 84),Z5521,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6430,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2781,(R Z7128 u35 35),Z2781,Z2781⟩⟩,⟨⟨Z574,(R (R Z4746 u8 8) u72 72),Z574,Z574⟩,⟨Z1413,(R (R Z5783 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2236,(R Z6586 u35 35),Z2236,Z2236⟩,⟨(R u113 Z2934 113),Z7330,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3278,Z7590,(R u1 Z43 1)⟩,⟨Z936,(R (R Z4862 u8 8) u72 72),Z936,Z936⟩,⟨(R u93 Z1595 93),Z6096,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2394 45),Z6799,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z282,Z3527,Z7714,Z282⟩,⟨Z1128,Z5218,Z1128,Z1128⟩,⟨Z1859,(R Z6260 u35 35),Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6952,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z505,Z3799,Z505,Z505⟩,⟨(R u93 Z1299 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2138,Z6470,Z2138,Z2138⟩,⟨(R u103 Z2821 103),Z7163,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z600,(R (R Z4766 u8 8) u72 72),Z600,Z600⟩,⟨(R u84 Z1453 84),(R (R Z5870 u60 60) u124 124),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2260,Z6647,Z2260,Z2260⟩,⟨(R Z2994 u124 124),Z7360,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3313 u124 124),Z7629,(R u1 Z90 1)⟩,⟨(R u84 Z1017 84),(R (R Z4900 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1655 u80 80),(R Z6136 u35 35),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u104 Z2466 104),Z6824,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3585,Z7752,(R (R Z322 u8 8) u39 39)⟩,⟨Z1148,(R (R Z5307 u60 60) u124 124),Z1148,Z1148⟩,⟨(R Z1947 u40 40),Z6354,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u84 Z2661 84),(R Z7002 u35 35),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z536,Z3850,Z536,Z536⟩,⟨Z1348,(R (R Z5647 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2175,Z6508,Z2175,Z2175⟩,⟨Z2847,Z7233,Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4800 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),Z5982,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2291 u124 124),Z6683,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3045,Z7395,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z141,Z3353,(R Z7654 u35 35),Z141⟩,⟨(R u84 Z1033 84),(R (R Z4988 u60 60) u124 124),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1759 u97 97),Z6182,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2512 113),Z6847,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,(R Z7783 u35 35),(R u65 Z434 65)⟩,⟨Z1197,Z5464,Z1197,Z1197⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6388,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2750,Z7067,Z2750,Z2750⟩⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,⟨Z1386,Z5704,Z1386,Z1386⟩,⟨Z2212,Z6550,Z2212,Z2212⟩,⟨Z2877,Z7272,Z2877,Z2877⟩⟩,⟨⟨Z742,(R (R Z4819 u8 8) u72 72),Z742,Z742⟩,⟨(R u29 Z1510 29),Z6018,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2320 109),Z6726,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3180,Z7515,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3246,Z7560,(R u65 Z21 65)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1567 29),(R Z6066 u35 35),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),Z6768,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3488,Z7690,(R u65 Z227 65)⟩,⟨Z1107,Z5097,Z1107,Z1107⟩,⟨Z1847,Z6228,Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z6882,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z489,Z3759,Z7835,Z489⟩,⟨(R u84 Z1240 84),Z5528,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u104 Z2070 104),Z6440,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2785,Z7136,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4750 u8 8) u72 72),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1425,(R (R Z5811 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2240,(R Z6594 u35 35),Z2240,Z2240⟩,⟨Z2956,Z7336,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3292,(R Z7598 u35 35),(R u65 Z63 65)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z4872 u8 8) u72 72),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1624,Z6106,Z1624,Z1624⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6806,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z292,Z3540,Z7725,Z292⟩,⟨Z1134,Z5231,Z1134,Z1134⟩,⟨Z1864,Z6272,Z1864,Z1864⟩,⟨(R u113 Z2613 113),Z6965,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z509,Z3816,Z509,Z509⟩,⟨Z1311,(R (R Z5585 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2156,Z6478,Z2156,Z2156⟩,⟨Z2828,Z7169,Z2828,Z2828⟩⟩,⟨⟨Z607,(R (R Z4771 u8 8) u72 72),Z607,Z607⟩,⟨(R u29 Z1473 29),Z5954,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2268 u60 60),Z6656,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z2998 u124 124),(R Z7368 u35 35),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3317,Z7638,(R u1 Z102 1)⟩,⟨(R u84 Z1021 84),Z4904,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨(R u104 Z2478 104),Z6828,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R Z326 u39 39),Z3594,Z7761,(R Z326 u39 39)⟩,⟨Z1167,Z5422,Z1167,Z1167⟩,⟨(R u104 Z1953 104),Z6362,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2675 u124 124),(R Z7008 u35 35),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z542,Z3861,Z542,Z542⟩,⟨Z1354,Z5653,Z1354,Z1354⟩,⟨Z2179,Z6516,Z2179,Z2179⟩,⟨Z2855,Z7241,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4804 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1496 93),Z5990,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6692,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3049 u124 124),Z7500,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3372,(R Z7658 u35 35),(R Z165 u20 20)⟩,⟨(R u84 Z1037 84),Z5006,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1763 u97 97),Z6190,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2523 49),(R Z6852 u35 35),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3675,(R Z7787 u35 35),(R u65 Z447 65)⟩,⟨Z1201,Z5479,Z1201,Z1201⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6398,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2762,Z7088,Z2762,Z2762⟩⟩,⟨⟨Z562,Z3886,Z562,Z562⟩,⟨Z1395,(R (R Z5722 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2219,Z6558,Z2219,Z2219⟩,⟨(R u104 Z2882 104),Z7277,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4824 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1530 93),Z6026,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),Z6738,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,Z7524,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3263,Z7568,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z921 84),(R (R Z4850 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),Z6078,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),Z6775,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z247,Z3495,Z7696,Z247⟩,⟨Z1116,(R (R Z5145 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u104 Z1851 104),Z6242,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2575,Z6896,Z2575,Z2575⟩⟩,⟨⟨Z497,Z3765,Z7846,Z497⟩,⟨Z1254,Z5544,Z1254,Z1254⟩,⟨(R u109 Z2110 109),Z6450,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2796,(R Z7142 u35 35),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4755 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1440,(R (R Z5844 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2244,Z6630,Z2244,Z2244⟩,⟨(R Z2972 u60 60),Z7346,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3299,Z7613,(R u65 Z67 65)⟩,⟨(R u84 Z969 84),(R (R Z4885 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1637,Z6118,Z1637,Z1637⟩,⟨(R u109 Z2420 109),Z6813,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3564,(R Z7734 u35 35),(R Z296 u72 72)⟩,⟨Z1139,Z5254,Z1139,Z1139⟩,⟨(R u109 Z1906 109),Z6280,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z6982,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z516,Z3825,Z516,Z516⟩,⟨Z1322,Z5597,Z1322,Z1322⟩,⟨Z2164,Z6486,Z2164,Z2164⟩,⟨(R u103 Z2832 103),(R Z7179 u35 35),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4775 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1484 93),Z5962,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,Z6668,Z2273,Z2273⟩,⟨(R Z3021 u60 60),Z7382,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3325,Z7645,(R u65 Z118 65)⟩,⟨(R u84 Z1025 84),Z4922,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1734 u33 33),Z6156,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2492 49),Z6835,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z343,Z3615,Z7768,Z343⟩,⟨Z1179,Z5436,Z1179,Z1179⟩,⟨(R u104 Z1962 104),Z6374,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2714 113),Z7023,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z546,Z3874,Z546,Z546⟩,⟨Z1358,Z5666,Z1358,Z1358⟩,⟨Z2184,Z6530,Z2184,Z2184⟩,⟨(R Z2866 u40 40),Z7252,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1500,Z6002,Z1500,Z1500⟩,⟨(R u45 Z2312 45),Z6700,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7505,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z176,Z3385,Z7669,Z176⟩,⟨(R u84 Z1041 84),(R (R Z5039 u60 60) u124 124),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u103 Z1808 103),(R Z6198 u35 35),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),Z6864,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z465,Z3710,(R Z7793 u35 35),Z465⟩,⟨Z1216,(R (R Z5503 u60 60) u124 124),Z1216,Z1216⟩,⟨(R u103 Z2016 103),Z6408,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2771,Z7100,Z2771,Z2771⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4737 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1404,(R (R Z5740 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2224,Z6566,Z2224,Z2224⟩,⟨(R u104 Z2886 104),Z7290,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4828 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1534 93),Z6036,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,Z6744,Z2329,Z2329⟩,⟨Z3205,Z7530,Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,(R Z7537 u35 35),(R u1 Z5 1)⟩,⟨(R u16 Z787 16),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1554 29),Z6052,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),(R Z6755 u35 35),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3427,Z7680,(R u84 Z187 84)⟩,⟨(R u93 Z1077 93),(R (R Z5054 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1832,Z6212,Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z6872,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z478,Z3726,Z7824,Z478⟩,⟨(R u84 Z1228 84),Z5514,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6424,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2778,Z7111,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4742 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1410,(R (R Z5751 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2232,(R Z6580 u35 35),Z2232,Z2232⟩,⟨(R u113 Z2927 113),Z7320,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3272,Z7581,(R u1 Z39 1)⟩,⟨Z926,(R (R Z4857 u8 8) u72 72),Z926,Z926⟩,⟨(R u93 Z1592 93),Z6088,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),Z6795,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3503,(R Z7703 u35 35),(R Z270 u8 8)⟩,⟨Z1124,Z5210,Z1124,Z1124⟩,⟨(R u104 Z1856 104),Z6254,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2588 49),Z6947,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z502,Z3794,Z502,Z502⟩,⟨(R u93 Z1287 93),Z5568,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),(R Z6460 u35 35),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2813 u39 39),Z7156,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z594,(R (R Z4763 u8 8) u72 72),Z594,Z594⟩,⟨(R u84 Z1447 84),(R (R Z5866 u60 60) u124 124),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2253,Z6640,Z2253,Z2253⟩,⟨Z2991,(R Z7353 u35 35),Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z87,Z3310,Z7624,Z87⟩,⟨Z981,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z981,Z981⟩,⟨Z1650,Z6130,Z1650,Z1650⟩,⟨Z2435,(R Z6820 u35 35),Z2435,Z2435⟩⟩,⟨⟨Z314,Z3575,(R Z7739 u35 35),Z314⟩,⟨Z1145,Z5294,Z1145,Z1145⟩,⟨Z1931,Z6292,Z1931,Z1931⟩,⟨(R (R Z2652 u20 20) u60 60),Z6996,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z531,Z3830,Z531,Z531⟩,⟨Z1341,(R (R Z5622 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2172,(R Z6498 u35 35),Z2172,Z2172⟩,⟨Z2842,Z7220,Z2842,Z2842⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4782 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z5976,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2283,Z6680,Z2283,Z2283⟩,⟨Z3042,Z7391,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3339,Z7650,(R u65 Z129 65)⟩,⟨(R u84 Z1030 84),(R (R Z4976 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1755,Z6172,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6844,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z406,Z3633,(R Z7780 u35 35),Z406⟩,⟨Z1193,Z5450,Z1193,Z1193⟩,⟨Z1975,Z6382,Z1975,Z1975⟩,⟨Z2743,Z7055,Z2743,Z2743⟩⟩,⟨⟨Z554,Z3879,Z554,Z554⟩,⟨Z1370,(R (R Z5695 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2189,Z6544,Z2189,Z2189⟩,⟨(R u104 Z2872 104),(R Z7262 u35 35),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4815 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1507 29),Z6012,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z6714,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,Z7510,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3235,Z7550,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u16 Z796 16),(R (R Z4839 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1564 29),Z6060,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),Z6763,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3460,Z7686,(R u1 Z206 1)⟩,⟨(R Z1091 u81 81),Z5088,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1839 u35 35) u40 40),Z6220,(R (R Z1839 u35 35) u40 40),(R (R Z1839 u35 35) u40 40)⟩,⟨(R u113 Z2553 113),Z6877,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z485,Z3741,Z7830,Z485⟩,⟨(R u84 Z1234 84),Z5522,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6432,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2782,Z7132,Z2782,Z2782⟩⟩,⟨⟨Z575,(R (R Z4747 u8 8) u72 72),Z575,Z575⟩,⟨Z1414,Z5798,Z1414,Z1414⟩,⟨Z2237,(R Z6588 u35 35),Z2237,Z2237⟩,⟨(R u113 Z2939 113),Z7332,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3279,Z7592,(R u1 Z44 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1604,Z6098,Z1604,Z1604⟩,⟨(R u45 Z2395 45),Z6801,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z283,Z3528,Z7716,Z283⟩,⟨Z1131,(R (R Z5219 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1860,Z6266,Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6954,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z506,Z3800,Z506,Z506⟩,⟨(R Z1304 u81 81),(R (R Z5578 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2150,Z6472,Z2150,Z2150⟩,⟨Z2822,Z7164,Z2822,Z2822⟩⟩,⟨⟨Z601,(R (R Z4767 u8 8) u72 72),Z601,Z601⟩,⟨(R u84 Z1456 84),(R (R Z5872 u60 60) u124 124),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2265 u60 60),Z6648,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z2995 u124 124),Z7361,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3314,Z7631,(R u1 Z91 1)⟩,⟨(R u84 Z1018 84),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1656 u80 80),Z6142,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u104 Z2469 104),Z6825,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3586,Z7754,(R (R Z323 u8 8) u39 39)⟩,⟨Z1154,(R (R Z5310 u60 60) u124 124),Z1154,Z1154⟩,⟨(R Z1948 u40 40),Z6356,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u84 Z2667 84),(R Z7003 u35 35),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z537,Z3854,Z537,Z537⟩,⟨Z1349,Z5648,Z1349,Z1349⟩,⟨Z2176,Z6510,Z2176,Z2176⟩,⟨Z2849,Z7235,Z2849,Z2849⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4801 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5984,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2292 u124 124),Z6684,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3046 u124 124),Z7397,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨Z150,Z3355,(R Z7655 u35 35),Z150⟩,⟨(R u84 Z1034 84),Z4996,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1760 u97 97),Z6184,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2515 113),(R Z6849 u35 35),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3654,(R Z7784 u35 35),(R u65 Z440 65)⟩,⟨Z1198,Z5466,Z1198,Z1198⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6390,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2754,Z7082,Z2754,Z2754⟩⟩,⟨⟨Z559,Z3883,Z559,Z559⟩,⟨Z1389,(R (R Z5705 u60 60) u124 124),Z1389,Z1389⟩,⟨(R Z2215 u35 35),Z6552,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u104 Z2878 104),Z7273,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z750,(R (R Z4820 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1527 93),Z6020,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6734,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3181,Z7517,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3258,Z7563,(R u65 Z24 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z4847 u8 8) u72 72),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1568 29),(R Z6068 u35 35),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2359 109),(R Z6770 u35 35),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3489,Z7692,(R u65 Z232 65)⟩,⟨Z1108,(R (R Z5099 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1848,Z6232,Z1848,Z1848⟩,⟨(R u113 Z2557 113),Z6891,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z491,Z3760,Z7843,Z491⟩,⟨Z1242,(R (R Z5529 u60 60) u124 124),Z1242,Z1242⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6444,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2786,(R Z7138 u35 35),Z2786,Z2786⟩⟩,⟨⟨Z579,(R (R Z4751 u8 8) u72 72),Z579,Z579⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5814 u60 60) u124 124),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2241,(R Z6596 u35 35),Z2241,Z2241⟩,⟨Z2965,Z7341,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3293,(R Z7600 u35 35),(R u65 Z64 65)⟩,⟨(R Z962 u17 17),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u16 Z1625 16),Z6108,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2411 109),Z6808,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z293,Z3545,Z7726,Z293⟩,⟨Z1135,(R (R Z5244 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1868,Z6274,Z1868,Z1868⟩,⟨(R u113 Z2614 113),Z6971,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z510,Z3818,Z510,Z510⟩,⟨Z1315,Z5592,Z1315,Z1315⟩,⟨Z2158,Z6480,Z2158,Z2158⟩,⟨(R u103 Z2829 103),Z7171,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z611,(R (R Z4772 u8 8) u72 72),Z611,Z611⟩,⟨(R u29 Z1474 29),Z5956,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2269,Z6658,Z2269,Z2269⟩,⟨Z2999,(R Z7369 u35 35),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,Z7641,(R u65 Z115 65)⟩,⟨(R u84 Z1022 84),Z4906,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1723,Z6150,Z1723,Z1723⟩,⟨(R Z2484 u80 80),(R Z6830 u35 35),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z340,Z3595,Z7762,Z340⟩,⟨Z1172,Z5427,Z1172,Z1172⟩,⟨(R u104 Z1954 104),Z6364,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2682 49),Z7017,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z543,Z3866,Z543,Z543⟩,⟨Z1355,Z5654,Z1355,Z1355⟩,⟨Z2180,Z6520,Z2180,Z2180⟩,⟨Z2858,Z7243,Z2858,Z2858⟩⟩,⟨⟨Z696,(R (R Z4806 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1497 93),Z5992,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2302 45),Z6694,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3050 u124 124),Z7501,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3373,(R Z7659 u35 35),(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1038 84),(R (R Z5009 u60 60) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u103 Z1796 103),Z6192,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),(R Z6853 u35 35),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3677,(R Z7788 u35 35),(R u65 Z452 65)⟩,⟨Z1203,Z5490,Z1203,Z1203⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6400,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2764,Z7091,Z2764,Z2764⟩⟩,⟨⟨Z563,(R (R Z4733 u8 8) u72 72),Z563,Z563⟩,⟨Z1396,Z5723,Z1396,Z1396⟩,⟨Z2220,Z6560,Z2220,Z2220⟩,⟨(R u104 Z2883 104),Z7278,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4825 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),Z6028,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),(R Z6739 u35 35),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3196,Z7526,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3264,(R Z7569 u35 35),Z35⟩,⟨(R u84 Z922 84),(R (R Z4852 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1582 93),Z6080,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2363 109),Z6777,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z257,Z3496,(R Z7698 u35 35),Z257⟩,⟨Z1117,Z5150,Z1117,Z1117⟩,⟨Z1852,Z6244,Z1852,Z1852⟩,⟨(R u49 Z2576 49),Z6901,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z498,Z3767,Z7847,Z498⟩,⟨(R u29 Z1255 29),Z5547,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z6452,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2802,(R Z7143 u35 35),Z2802,Z2802⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4757 u8 8) u72 72),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u84 Z1441 84),(R (R Z5847 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2246,Z6632,Z2246,Z2246⟩,⟨Z2978,Z7349,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3300,Z7614,(R u65 Z68 65)⟩,⟨(R u84 Z970 84),(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1639,Z6120,Z1639,Z1639⟩,⟨(R u109 Z2421 109),Z6814,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3566,(R Z7735 u35 35),(R Z297 u72 72)⟩,⟨Z1140,(R (R Z5255 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6284,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2626,(R Z6983 u35 35),Z2626,Z2626⟩⟩,⟨⟨Z518,Z3826,Z518,Z518⟩,⟨Z1323,(R (R Z5605 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2165,Z6488,Z2165,Z2165⟩,⟨(R u103 Z2833 103),Z7181,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z615,(R (R Z4777 u8 8) u72 72),Z615,Z615⟩,⟨(R u93 Z1485 93),Z5964,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,Z6672,Z2275,Z2275⟩,⟨(R Z3023 u60 60),Z7383,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,Z7646,(R u65 Z125 65)⟩,⟨(R u84 Z1026 84),(R (R Z4934 u60 60) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1735 u33 33),Z6160,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2495 49),Z6838,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3617,(R Z7776 u35 35),(R u103 Z344 103)⟩,⟨Z1181,Z5439,Z1181,Z1181⟩,⟨(R u104 Z1963 104),Z6376,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2720 113),Z7027,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z547,Z3875,Z547,Z547⟩,⟨Z1359,Z5668,Z1359,Z1359⟩,⟨Z2185,Z6532,Z2185,Z2185⟩,⟨Z2867,Z7255,Z2867,Z2867⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4811 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),Z6004,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6704,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7506,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3410,Z7670,(R u84 Z177 84)⟩,⟨Z1042,Z5040,Z1042,Z1042⟩,⟨(R u103 Z1809 103),(R Z6200 u35 35),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2529 49),Z6865,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z471,Z3716,(R Z7795 u35 35),Z471⟩,⟨(R (R Z1222 u8 8) u20 20),Z5504,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2019 103),Z6410,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2773,Z7102,Z2773,Z2773⟩⟩,⟨⟨Z567,(R (R Z4738 u8 8) u72 72),Z567,Z567⟩,⟨Z1406,(R (R Z5744 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2225,Z6568,Z2225,Z2225⟩,⟨Z2888,Z7292,Z2888,Z2888⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4829 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1535 93),Z6038,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),Z6747,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3206,(R Z7532 u35 35),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3216,(R Z7538 u35 35),(R u1 Z8 1)⟩,⟨(R u16 Z789 16),(R (R Z4836 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1555 29),Z6054,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),Z6757,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3428,Z7681,(R Z189 u72 72)⟩,⟨(R u93 Z1082 93),(R (R Z5055 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,Z6214,Z1833,Z1833⟩,⟨(R u113 Z2550 113),Z6874,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z480,Z3729,Z7825,Z480⟩,⟨Z1229,Z5517,Z1229,Z1229⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6426,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2779,Z7117,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4744 u8 8) u72 72),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1411,(R (R Z5771 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2233,(R Z6582 u35 35),Z2233,Z2233⟩,⟨(R u113 Z2928 113),Z7322,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3273,Z7587,(R u1 Z41 1)⟩,⟨Z927,(R (R Z4858 u8 8) u72 72),Z927,Z927⟩,⟨(R u93 Z1593 93),Z6090,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z6796,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z272,Z3505,(R Z7704 u35 35),Z272⟩,⟨Z1125,Z5213,Z1125,Z1125⟩,⟨(R u104 Z1857 104),Z6256,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2590 49),Z6948,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z503,Z3795,Z503,Z503⟩,⟨(R u93 Z1292 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2133 u97 97),Z6466,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2815,Z7157,Z2815,Z2815⟩⟩,⟨⟨Z595,(R (R Z4764 u8 8) u72 72),Z595,Z595⟩,⟨(R u84 Z1450 84),(R (R Z5867 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2255,Z6644,Z2255,Z2255⟩,⟨Z2992,Z7355,Z2992,Z2992⟩⟩⟩,⟨⟨⟨Z88,(R Z3311 u124 124),Z7625,Z88⟩,⟨(R Z988 u81 81),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1653 u80 80),Z6132,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u16 Z2442 16),Z6822,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z317,Z3581,(R Z7740 u35 35),Z317⟩,⟨Z1146,(R (R Z5295 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨(R (R Z2653 u20 20) u60 60),Z6997,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z533,Z3843,Z533,Z533⟩,⟨Z1343,Z5623,Z1343,Z1343⟩,⟨Z2173,(R Z6500 u35 35),Z2173,Z2173⟩,⟨Z2844,Z7227,Z2844,Z2844⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4783 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z5978,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2286,Z6681,Z2286,Z2286⟩,⟨Z3043,Z7393,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,Z7651,(R u65 Z130 65)⟩,⟨(R u84 Z1031 84),Z4979,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1756,Z6178,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6845,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3637,(R Z7781 u35 35),(R u1 Z408 1)⟩,⟨Z1195,(R (R Z5451 u60 60) u124 124),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6384,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2748,Z7063,Z2748,Z2748⟩⟩,⟨⟨Z555,Z3880,Z555,Z555⟩,⟨Z1380,(R (R Z5699 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2199,Z6546,Z2199,Z2199⟩,⟨(R u104 Z2874 104),(R Z7263 u35 35),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u16 Z733 16),(R (R Z4816 u8 8) u72 72),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u29 Z1508 29),Z6014,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z6715,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3169,Z7511,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,Z7552,(R u65 Z19 65)⟩,⟨Z883,(R (R Z4842 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1565 29),Z6062,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z6765,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3462,Z7687,(R u65 Z221 65)⟩,⟨Z1095,Z5089,Z1095,Z1095⟩,⟨(R u104 Z1845 104),Z6222,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2554 113),Z6878,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z486,Z3756,Z7833,Z486⟩,⟨Z1236,Z5523,Z1236,Z1236⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6434,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2783,Z7133,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1416,(R (R Z5799 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2238,(R Z6590 u35 35),Z2238,Z2238⟩,⟨Z2942,Z7333,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3280,Z7595,(R u1 Z45 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z4869 u8 8) u72 72),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1606,Z6100,Z1606,Z1606⟩,⟨(R u45 Z2398 45),Z6802,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z290,Z3531,Z7717,Z290⟩,⟨Z1132,Z5220,Z1132,Z1132⟩,⟨(R u104 Z1861 104),Z6268,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2605 113),Z6961,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z507,Z3811,Z507,Z507⟩,⟨Z1307,(R (R Z5581 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2151,Z6474,Z2151,Z2151⟩,⟨(R u103 Z2823 103),Z7165,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z605,(R (R Z4769 u8 8) u72 72),Z605,Z605⟩,⟨(R Z1462 u124 124),Z5907,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2266 u60 60),Z6652,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z2996 u124 124),(R Z7363 u35 35),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3315 u124 124),Z7633,(R u1 Z99 1)⟩,⟨(R u84 Z1019 84),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1657 u80 80),Z6144,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u104 Z2472 104),Z6826,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3589,Z7759,(R (R Z324 u8 8) u39 39)⟩,⟨Z1155,(R (R Z5311 u60 60) u124 124),Z1155,Z1155⟩,⟨(R Z1950 u40 40),Z6358,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u84 Z2670 84),(R Z7004 u35 35),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z539,Z3855,Z539,Z539⟩,⟨Z1350,(R (R Z5650 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2177,Z6512,Z2177,Z2177⟩,⟨Z2851,Z7237,Z2851,Z2851⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4802 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5986,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2293 u124 124),Z6688,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3047 u124 124),Z7489,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3357,(R Z7656 u35 35),(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1035 84),(R (R Z4999 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1761 u97 97),Z6186,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6850 u35 35),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3672,(R Z7785 u35 35),(R u65 Z441 65)⟩,⟨Z1199,Z5474,Z1199,Z1199⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6392,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2756,Z7083,Z2756,Z2756⟩⟩,⟨⟨Z560,Z3884,Z560,Z560⟩,⟨Z1392,(R (R Z5706 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2217,Z6554,Z2217,Z2217⟩,⟨(R u104 Z2880 104),Z7274,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z767,(R (R Z4822 u8 8) u72 72),Z767,Z767⟩,⟨(R u93 Z1528 93),Z6022,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),Z6735,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3182,Z7521,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3260,Z7566,(R u65 Z25 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z4848 u8 8) u72 72),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u29 Z1569 29),Z6074,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2360 109),Z6772,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3491,Z7693,(R u65 Z233 65)⟩,⟨Z1111,Z5117,Z1111,Z1111⟩,⟨(R u104 Z1849 104),Z6238,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2558 113),Z6894,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z492,Z3762,Z7844,Z492⟩,⟨(R u84 Z1245 84),Z5532,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨Z2787,(R Z7139 u35 35),Z2787,Z2787⟩⟩,⟨⟨Z580,(R (R Z4753 u8 8) u72 72),Z580,Z580⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5815 u60 60) u124 124),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2242,(R Z6598 u35 35),Z2242,Z2242⟩,⟨(R Z2969 u60 60),Z7342,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3294,(R Z7603 u35 35),(R u65 Z65 65)⟩,⟨(R u84 Z967 84),(R (R Z4874 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u16 Z1626 16),Z6114,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2412 109),(R Z6809 u35 35),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3546,Z7729,(R Z294 u72 72)⟩,⟨Z1136,Z5247,Z1136,Z1136⟩,⟨Z1871,Z6276,Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R Z6973 u35 35),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z511,Z3821,Z511,Z511⟩,⟨Z1318,Z5594,Z1318,Z1318⟩,⟨Z2159,Z6482,Z2159,Z2159⟩,⟨(R u103 Z2830 103),Z7172,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4773 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),Z5958,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2270,Z6660,Z2270,Z2270⟩,⟨Z3011,Z7377,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,Z7642,(R u65 Z116 65)⟩,⟨(R u84 Z1023 84),Z4908,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1727,Z6152,Z1727,Z1727⟩,⟨(R u49 Z2490 49),Z6832,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3596,Z7765,(R u103 Z341 103)⟩,⟨Z1175,(R (R Z5428 u60 60) u124 124),Z1175,Z1175⟩,⟨Z1957,(R Z6366 u35 35),Z1957,Z1957⟩,⟨(R u113 Z2708 113),Z7018,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z544,Z3868,Z544,Z544⟩,⟨Z1356,Z5656,Z1356,Z1356⟩,⟨Z2182,Z6524,Z2182,Z2182⟩,⟨(R Z2861 u40 40),Z7247,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z715,(R (R Z4808 u8 8) u72 72),Z715,Z715⟩,⟨(R u93 Z1498 93),(R Z5994 u35 35),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2303 45),Z6696,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3051,Z7502,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3375,Z7667,(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1039 84),Z5014,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1799,Z6194,Z1799,Z1799⟩,⟨(R u49 Z2525 49),(R Z6854 u35 35),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3679,(R Z7789 u35 35),Z455⟩,⟨Z1205,(R (R Z5491 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6402,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2768,Z7094,Z2768,Z2768⟩⟩,⟨⟨Z564,(R (R Z4734 u8 8) u72 72),Z564,Z564⟩,⟨Z1401,Z5732,Z1401,Z1401⟩,⟨Z2222,Z6562,Z2222,Z2222⟩,⟨Z2884,Z7281,Z2884,Z2884⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4826 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),Z6030,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),Z6741,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3197,Z7527,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3266,Z7571,(R u1 Z36 1)⟩,⟨(R u84 Z923 84),(R (R Z4854 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1583 93),Z6082,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2364 109),Z6778,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z267,Z3498,(R Z7699 u35 35),Z267⟩,⟨Z1119,(R (R Z5191 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1853,Z6246,Z1853,Z1853⟩,⟨(R u49 Z2577 49),(R Z6908 u35 35),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z499,Z3773,Z7850,Z499⟩,⟨(R u29 Z1260 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),Z6454,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2810 u39 39),(R Z7144 u35 35),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4758 u8 8) u72 72),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1442,(R (R Z5850 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2247,Z6634,Z2247,Z2247⟩,⟨Z2979,Z7350,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3304,Z7616,(R u65 Z69 65)⟩,⟨(R u84 Z971 84),(R (R Z4887 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1641,Z6122,Z1641,Z1641⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6815,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z298,Z3568,(R Z7736 u35 35),Z298⟩,⟨Z1142,Z5256,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6286,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,Z6985,Z2628,Z2628⟩⟩,⟨⟨Z519,Z3827,Z519,Z519⟩,⟨Z1327,Z5610,Z1327,Z1327⟩,⟨Z2166,Z6492,Z2166,Z2166⟩,⟨Z2835,Z7183,Z2835,Z2835⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4779 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1486 93),Z5966,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2277,Z6674,Z2277,Z2277⟩,⟨Z3037,Z7386,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3333,Z7647,(R u65 Z126 65)⟩,⟨(R u84 Z1027 84),Z4961,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1736 u33 33),Z6164,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2496 49),(R Z6839 u35 35),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3619,(R Z7777 u35 35),(R u103 Z345 103)⟩,⟨Z1184,(R (R Z5440 u60 60) u124 124),Z1184,Z1184⟩,⟨(R u104 Z1966 104),Z6378,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2731,Z7028,Z2731,Z2731⟩⟩,⟨⟨Z548,Z3876,Z548,Z548⟩,⟨Z1360,(R (R Z5669 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2186,(R Z6534 u35 35),Z2186,Z2186⟩,⟨Z2868,(R Z7258 u35 35),Z2868,Z2868⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4812 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),Z6006,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6708,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7507,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3413,Z7671,(R u84 Z181 84)⟩,⟨(R u29 Z1044 29),(R (R Z5044 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1810 103),Z6206,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2530 49),Z6867,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z472,Z3718,(R Z7796 u35 35),Z472⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5506 u60 60) u124 124),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2021 103),Z6412,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2774,Z7106,Z2774,Z2774⟩⟩,⟨⟨Z568,(R (R Z4739 u8 8) u72 72),Z568,Z568⟩,⟨Z1407,(R (R Z5747 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2229,(R Z6574 u35 35),Z2229,Z2229⟩,⟨Z2893,Z7308,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4831 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1536 93),Z6046,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2331 45),Z6748,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3207,(R Z7533 u35 35),Z3207,Z3207⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37464 ok37464)
