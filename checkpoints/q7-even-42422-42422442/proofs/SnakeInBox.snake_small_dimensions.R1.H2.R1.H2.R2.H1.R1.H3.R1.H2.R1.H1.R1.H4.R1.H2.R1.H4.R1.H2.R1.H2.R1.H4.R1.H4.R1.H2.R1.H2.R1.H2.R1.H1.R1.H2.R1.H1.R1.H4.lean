import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s40256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 128108541542600) (lf 1130538761970434152) (lf 57349)) (node (lf 31337759301653) (lf 3342691) (lf 107763145932836) (lf 31337759301653)) (node (lf 106114751766697) (lf 7379400274593406222360) (lf 106114751766697) (lf 106114751766697)) (node (lf 13758931085) (lf 747682759421771784) (lf 13758931085) (lf 13758931085))) (node (node (lf 11208351879) (lf 134706416615604) (lf 7305658325498614562824) (lf 11208351879)) (node (lf 352291) (lf 13087473688) (lf 8560036937906308562980) (lf 352291)) (node (lf 135802102669479) (lf 123155772080156) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 882790748645785614) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 112710479093893) (lf 3178761) (lf 135249326424076) (lf 112710479093893)) (node (lf 31339370061833) (lf 900818886352986164) (lf 9002893914660080746552) (lf 31339370061833)) (node (lf 8389107765) (lf 7527055302971760164908) (lf 8389107765) (lf 8389107765)) (node (lf 1007699) (lf 11141341222) (lf 1007699) (lf 1007699))) (node (node (lf 29139004465171) (lf 3408183) (lf 9002893891570336563214) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 139648916504700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12027736550504451858498) (lf 109963377180726) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892581) (lf 972874286937866288) (lf 1892581) (lf 1892581)))) (node (node (node (lf 1138823) (lf 8389500973) (lf 78074452492296) (lf 1138823)) (node (lf 101715094462601) (lf 3309941) (lf 134151559610406) (lf 101715094462601)) (node (lf 1482805) (lf 8264925054926368129048) (lf 1482805) (lf 1482805)) (node (lf 16040681615) (lf 1062934733338279944) (lf 16040681615) (lf 16040681615))) (node (node (lf 79791760605864921497911300) (lf 1144050111280234678) (lf 8707691939896383438856) (lf 79791760605864921497911300)) (node (lf 95119098552453) (lf 10940022812) (lf 9002902910864219226148) (lf 95119098552453)) (node (lf 35737953558553) (lf 105563719991326) (lf 35737953558553) (lf 35737953558553)) (node (lf 122610110881943) (lf 16845537300) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 9961376916589078724614) (lf 3522833) (lf 9002803818478277361676) (lf 9961376916589078724614)) (node (lf 128104984289445) (lf 12886237248) (lf 9003074065242245660740) (lf 128104984289445)) (node (lf 8523341871) (lf 112161729380396) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956932425629850) (lf 16846258284) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 117110136283283) (lf 3547567) (lf 101165002326036) (lf 117110136283283)) (node (lf 91277957943850287122169870) (lf 6198817656675055681552) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57730333745223) (lf 9371909865326282195008) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 1044936279022436408) (lf 7315726437) (lf 7315726437)))) (node (node (node (lf 2483134469) (lf 16040911023) (lf 7305577260705321746440) (lf 2483134469)) (node (lf 221203) (lf 3539327) (lf 130854232637496) (lf 221203)) (node (lf 101716973740181) (lf 1008889887736987672) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 792718755963994124) (lf 16309199059) (lf 16309199059))) (node (node (lf 6198790635083801870468) (lf 8523800687) (lf 8781623031379431981064) (lf 6198790635083801870468)) (node (lf 88858040197222780681601030) (lf 1144001175226966046) (lf 8707908129171172032550) (lf 88858040197222780681601030)) (node (lf 101716973658265) (lf 8264916056523206393896) (lf 101716973658265) (lf 101716973658265)) (node (lf 48934106603593) (lf 1130533258775068692) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1187857) (lf 3473693) (lf 8781695091172493295628) (lf 1187857)) (node (lf 11745468587) (lf 954875276826345507) (lf 9003083094431732973676) (lf 11745468587)) (node (lf 106115557171377) (lf 7379562416274619760686) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832803997) (lf 1044925283906158628) (lf 14832803997) (lf 14832803997))) (node (node (lf 7822230220957885309060) (lf 3457353) (lf 7305739396888977145876) (lf 7822230220957885309060)) (node (lf 7010555477762724118670) (lf 7379472327789397770256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13490512009) (lf 116561923440716) (lf 13490512009) (lf 13490512009)) (node (lf 15906676901) (lf 1130534361507938372) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 1105927) (lf 7852679219) (lf 118756383326216) (lf 1105927)) (node (lf 990895282651873420) (lf 9664225296) (lf 127557845188696) (lf 990895282651873420)) (node (lf 31339772698647) (lf 7527082315773431414812) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 1130537656284774412) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 24740957921293) (lf 8389402689) (lf 7231790286609372577804) (lf 24740957921293)) (node (lf 26940786663461) (lf 810742501865848876) (lf 9002893910262034235440) (lf 26940786663461)) (node (lf 1564851) (lf 105564391079976) (lf 1564851) (lf 1564851)) (node (lf 123709622509769) (lf 1130511268676403222) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 97316510998665) (lf 3211559) (lf 127552879132686) (lf 97316510998665)) (node (lf 90673421238059478307651596) (lf 117656066375747) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 46734412161093) (lf 7896026217641687826484) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 1044926383417786406) (lf 14967038111) (lf 14967038111))) (node (node (lf 118208171548823) (lf 3178841) (lf 127553416003606) (lf 118208171548823)) (node (lf 3288719377) (lf 7379562399781945344016) (lf 3288719377) (lf 3288719377)) (node (lf 13758980235) (lf 139653010145376) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 1130538759688732742) (lf 16040927463) (lf 16040927463))))) (node (node (node (node (lf 155655) (lf 128108541313192) (lf 1130537662727225452) (lf 155655)) (node (lf 48932092846103) (lf 3309929) (lf 129753378816036) (lf 48932092846103)) (node (lf 864788446912544936) (lf 6198817661073102192664) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8707854107422429315212) (lf 792708309462679560) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 13356032135) (lf 134705476960436) (lf 9002758780282980319240) (lf 13356032135)) (node (lf 1400995) (lf 756694358065217564) (lf 7305703376888051138596) (lf 1400995)) (node (lf 105015642742935) (lf 6346436652957855711262) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 972862741193359374) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 7526974222789667537028) (lf 3293449) (lf 8707601870102859120652) (lf 7526974222789667537028)) (node (lf 97318121824421) (lf 12080144436) (lf 8707836081472738623544) (lf 97318121824421)) (node (lf 12953559221) (lf 7822230229749414133804) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 12349300792) (lf 1810635) (lf 1810635))) (node (node (lf 46732801155093) (lf 3178809) (lf 8781623034677966864398) (lf 46732801155093)) (node (lf 8707709976289488437388) (lf 6198790635077291409424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12027736550504384708614) (lf 117659958689846) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876131) (lf 1062946279485440048) (lf 1876131) (lf 1876131)))) (node (node (node (lf 1204363) (lf 130307497500845) (lf 7305550239107557474312) (lf 1204363)) (node (lf 119307280490633) (lf 3449251) (lf 108863462883376) (lf 119307280490633)) (node (lf 64324987412517) (lf 98966247473176) (lf 64324987412517) (lf 64324987412517)) (node (lf 1679561) (lf 1098963530357309448) (lf 1679561) (lf 1679561))) (node (node (lf 84122371432583) (lf 1024123) (lf 8560172030501967134728) (lf 84122371432583)) (node (lf 99517413499013) (lf 1144000075715338268) (lf 6789194543922755797030) (lf 99517413499013)) (node (lf 31339638497305) (lf 7896161313535881281566) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164807) (lf 792718756500865044) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 96216999387271) (lf 3277077) (lf 7305793435686459179020) (lf 96216999387271)) (node (lf 101716705222793) (lf 918844280247222339) (lf 8781623065464292442182) (lf 101716705222793)) (node (lf 12953575583) (lf 963864886579478572) (lf 12953575583) (lf 12953575583)) (node (lf 8389402717) (lf 16846323828) (lf 8389402717) (lf 8389402717))) (node (node (lf 99516071190661) (lf 3260741) (lf 127553281785876) (lf 99516071190661)) (node (lf 131403519221931) (lf 6346436645261274316816) (lf 131403519221931) (lf 131403519221931)) (node (lf 48933166948361) (lf 12885917760) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 1130534360702631992) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 4630814725) (lf 909421) (lf 82472499068936) (lf 4630814725)) (node (lf 1269899) (lf 878287698908119056) (lf 118760409858116) (lf 1269899)) (node (lf 101716973625493) (lf 1143997876692549656) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 1130511268005314572) (lf 16309182611) (lf 16309182611))) (node (node (lf 7379454317793767399558) (lf 1148555360443678910) (lf 8781695088973470040072) (lf 7379454317793767399558)) (node (lf 88859811120685952352403462) (lf 819747494782369827) (lf 7231952435987167510576) (lf 88859811120685952352403462)) (node (lf 864792845495894168) (lf 7084333443002902364200) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 48934106505241) (lf 1130537656821645332) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 26939175837705) (lf 3408159) (lf 81373390077966) (lf 26939175837705)) (node (lf 8633859947400709554314) (lf 112161125793868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115624304816) (lf 7896125293534955274286) (lf 106115624304816) (lf 106115624304816)) (node (lf 6510338135) (lf 1098968479434702884) (lf 6510338135) (lf 6510338135))) (node (node (lf 47832447000599) (lf 3457357) (lf 8707754996888236507156) (lf 47832447000599)) (node (lf 8781505959783715618958) (lf 774698309066784784) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564270277) (lf 13691224140) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041038983332) (lf 1130538759554515012) (lf 9003074085041038983332) (lf 9003074085041038983332)))) (node (node (node (lf 4764803079) (lf 16577880275) (lf 134149546344456) (lf 4764803079)) (node (lf 10551960982613777399830) (lf 702645109250031640) (lf 135254426697816) (lf 10551960982613777399830)) (node (lf 65424633159703) (lf 105563585773596) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237781) (lf 1130484879860072462) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 80999653353768227677749252) (lf 3195139) (lf 82472767504396) (lf 80999653353768227677749252)) (node (lf 31339370061863) (lf 918841537910636588) (lf 8707755012281399296048) (lf 31339370061863)) (node (lf 1466539) (lf 900812292772921384) (lf 1466539) (lf 1466539)) (node (lf 123709622493337) (lf 1130522263792844822) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 792713258540826760) (lf 3326247) (lf 135249460641806) (lf 792713258540826760)) (node (lf 97318390292621) (lf 15033172035) (lf 97318390292621) (lf 97318390292621)) (node (lf 97926681115941660810297348) (lf 7896107282434980642868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 1071947981182058534) (lf 1843297) (lf 1843297))) (node (node (lf 118208171532435) (lf 3359067) (lf 6494001593950499291158) (lf 118208171532435)) (node (lf 35737416605713) (lf 109960827043856) (lf 35737416605713) (lf 35737416605713)) (node (lf 59929625468997) (lf 698134917183275016) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577847527) (lf 1071975468972752984) (lf 16577847527) (lf 16577847527))))) (node (node (node (node (lf 548875) (lf 16040960235) (lf 1130538762373087342) (lf 548875)) (node (lf 48932092846089) (lf 3408241) (lf 96768163708966) (lf 48932092846089)) (node (lf 864788446778294416) (lf 7379454317788934766616) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1827015) (lf 882790748243132424) (lf 1827015) (lf 1827015))) (node (node (lf 22541129293831) (lf 140204310421719) (lf 7969786148149640167432) (lf 22541129293831)) (node (lf 29140078338053) (lf 878297595318222876) (lf 7231952429390097743908) (lf 29140078338053)) (node (lf 9076653869361651925142) (lf 92369580261406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 1062934733740933134) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 7527046286980976582788) (lf 3293453) (lf 7969741114352389636108) (lf 7527046286980976582788)) (node (lf 101716705222823) (lf 900819985864613942) (lf 7969885260326791331908) (lf 101716705222823)) (node (lf 12685058205) (lf 7527136367765052981292) (lf 12685058205) (lf 12685058205)) (node (lf 1827019) (lf 13288824902) (lf 1827019) (lf 1827019))) (node (node (lf 83418980840616371656237074) (lf 3391803) (lf 8781713106670514438158) (lf 83418980840616371656237074)) (node (lf 61026184060943) (lf 7379382255796850196496) (lf 61026184060943) (lf 61026184060943)) (node (lf 15503909063) (lf 1008906380411404342) (lf 15503909063) (lf 15503909063)) (node (lf 1892515) (lf 1130537658700693552) (lf 1892515) (lf 1892515)))) (node (node (node (lf 1597587) (lf 130307833036972) (lf 8781289765007005958152) (lf 1597587)) (node (lf 972861642219094152) (lf 3391869) (lf 130853695766576) (lf 972861642219094152)) (node (lf 64325255864357) (lf 7822320290746845429784) (lf 64325255864357) (lf 64325255864357)) (node (lf 1646737) (lf 698136016963354636) (lf 1646737) (lf 1646737))) (node (node (lf 110511187370119) (lf 2089211) (lf 7969885227341442498568) (lf 110511187370119)) (node (lf 6641602578041397330052) (lf 900806791725080606) (lf 8707655927592038826022) (lf 6641602578041397330052)) (node (lf 106115288719541) (lf 1008893186271871006) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 1130511268542185492) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 96217938911371) (lf 3277079) (lf 8781532961585907662860) (lf 96217938911371)) (node (lf 6789194545579406164104) (lf 963880277192015939) (lf 9003074066341757288518) (lf 6789194545579406164104)) (node (lf 17114325175) (lf 11543740460) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 16846340214) (lf 6241820701) (lf 6241820701))) (node (node (lf 117108525670533) (lf 3211591) (lf 135249863294996) (lf 117108525670533)) (node (lf 105015240155279) (lf 7379454313390888255504) (lf 105015240155279) (lf 105015240155279)) (node (lf 12101460469257547055112) (lf 7896161336625625464904) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7852564517) (lf 1130512371275055172) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 13221568645) (lf 909361) (lf 8707538817509052563464) (lf 13221568645)) (node (lf 10478164998020038606868) (lf 878296495001272336) (lf 134153572876356) (lf 10478164998020038606868)) (node (lf 6936804533563976614036) (lf 6641584557038233780252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 1130522263121756172) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 2885804043) (lf 1040509) (lf 9003074032256896827400) (lf 2885804043)) (node (lf 127004935774343) (lf 918826693899681832) (lf 8707691961886615994416) (lf 127004935774343)) (node (lf 516139) (lf 7379508369780556333096) (lf 516139) (lf 516139)) (node (lf 53332287234073) (lf 16845553686) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 1225005488064806920) (lf 3522847) (lf 7305586271203111387150) (lf 1225005488064806920)) (node (lf 26941055082509) (lf 963886874261880867) (lf 26941055082509) (lf 26941055082509)) (node (lf 581699) (lf 8265105211006091182126) (lf 581699) (lf 581699)) (node (lf 6376054815) (lf 828753601303609382) (lf 6376054815) (lf 6376054815))) (node (node (lf 47832447049751) (lf 3391829) (lf 9003056024455457079316) (lf 47832447049751)) (node (lf 35737416622125) (lf 7822203192758487072784) (lf 35737416622125) (lf 35737416622125)) (node (lf 119310502109321) (lf 9371909876321398472788) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 1130531063107223622) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 2617434119) (lf 2007157) (lf 7305649318299359805448) (lf 2617434119)) (node (lf 122606218043535) (lf 819738699561877528) (lf 135255500439656) (lf 122606218043535)) (node (lf 93696104703966975552176150) (lf 109961632350236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134705007206597) (lf 9530466318) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 112709673787531) (lf 3285391) (lf 101164465455116) (lf 112709673787531)) (node (lf 57728185999399) (lf 13087637548) (lf 8781623053369664536624) (lf 57728185999399)) (node (lf 2056363) (lf 116559507521576) (lf 2056363) (lf 2056363)) (node (lf 1008925627905638552) (lf 1071941933532561430) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 10134659219) (lf 3506477) (lf 7231916388498450808846) (lf 10134659219)) (node (lf 97318390243469) (lf 1144037461594194016) (lf 97318390243469) (lf 97318390243469)) (node (lf 117111747289221) (lf 918833288352202804) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305049) (lf 1107976778201088038) (lf 15101305049) (lf 15101305049))) (node (node (lf 6715326495144419672198) (lf 3375457) (lf 7231916392896497319958) (lf 6715326495144419672198)) (node (lf 4362477609) (lf 116557896908816) (lf 4362477609) (lf 4362477609)) (node (lf 12249124496039062568972) (lf 698139315229851656) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577781927) (lf 1130538760896692312) (lf 16577781927) (lf 16577781927))))) (node (node (node (node (lf 1138821) (lf 1941613) (lf 6789032397843495747592) (lf 1138821)) (node (lf 10330573028832560971784) (lf 3178869) (lf 118758396592166) (lf 10330573028832560971784)) (node (lf 16308936883) (lf 94568200896536) (lf 16308936883) (lf 16308936883)) (node (lf 1826959) (lf 972862740790706184) (lf 1826959) (lf 1826959))) (node (node (lf 40134926016521) (lf 140204310192311) (lf 9002803816279254106120) (lf 40134926016521)) (node (lf 88255274378863047984037892) (lf 918841536836894748) (lf 8707691955289546227748) (lf 88255274378863047984037892)) (node (lf 1515577) (lf 783713204902936606) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1130537656418992142) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 17043571204103) (lf 3375377) (lf 7305703363693911605260) (lf 17043571204103)) (node (lf 128105521160359) (lf 13087719478) (lf 8560262135479863541828) (lf 128105521160359)) (node (lf 4362592287) (lf 7822320301741961707564) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 15570526312) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 3522875) (lf 82473304375316) (lf 99516071190675)) (node (lf 61026049777679) (lf 6641530507245635469328) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 891813891691561016) (lf 1990851) (lf 1990851)))) (node (node (node (lf 1409359877) (lf 8523735087) (lf 6051198663690790535176) (lf 1409359877)) (node (lf 972878684850651272) (lf 3506557) (lf 108863999754296) (lf 972878684850651272)) (node (lf 64324987297813) (lf 7896161310237346398232) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101141137) (lf 10403020812) (lf 15101141137) (lf 15101141137))) (node (node (lf 110512261111941) (lf 8389566557) (lf 9002902895471056437256) (lf 110512261111941)) (node (lf 8412526040113556504708) (lf 10940039198) (lf 8707691956389057855526) (lf 8412526040113556504708)) (node (lf 106115288719513) (lf 6420241649148895789096) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076770979996205891734) (lf 1130522263658627092) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 10671480967) (lf 3473689) (lf 8560262104693537964044) (lf 10671480967)) (node (lf 8560118009301034123400) (lf 13423370312) (lf 9003074076237361938520) (lf 8560118009301034123400)) (node (lf 1581121) (lf 810743598760230958) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 882795697320525860) (lf 15101305045) (lf 15101305045))) (node (node (lf 7822122132367603810436) (lf 3342663) (lf 8707601874500905631764) (lf 7822122132367603810436)) (node (lf 131403384971407) (lf 756683910557270032) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595147973) (lf 117661166649416) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 1130531062973005892) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 11074183301) (lf 860209) (lf 96766150443016) (lf 11074183301)) (node (lf 121506572181645) (lf 900827137522073616) (lf 129755660517446) (lf 121506572181645)) (node (lf 9002857884217955877012) (lf 8264916049926136627228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 1130533258238197772) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 11476787339) (lf 1040449) (lf 7231763265011608305676) (lf 11476787339)) (node (lf 8486285992611741450374) (lf 13087604776) (lf 7969876242132420296752) (lf 8486285992611741450374)) (node (lf 1548467) (lf 7896026211044618059816) (lf 1548467) (lf 1548467)) (node (lf 12691792317210304249880) (lf 792718756635082774) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 9731956877) (lf 3260709) (lf 101164599672846) (lf 9731956877)) (node (lf 59926403915789) (lf 116556554731587) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630403) (lf 1008901982364893230) (lf 1630403) (lf 1630403)) (node (lf 17114603743) (lf 891803996086911014) (lf 17114603743) (lf 17114603743))) (node (node (lf 100615582834835) (lf 3359063) (lf 101165136543766) (lf 100615582834835)) (node (lf 26941189333009) (lf 7822230214356251344912) (lf 26941189333009) (lf 26941189333009)) (node (lf 15638012041) (lf 123159664394326) (lf 15638012041) (lf 15638012041)) (node (lf 7449927719) (lf 1130534361642156102) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 10134560903) (lf 13724904574675183108148) (lf 8781388844198808289288) (lf 10134560903)) (node (lf 999903581552459918) (lf 954846689523949592) (lf 135255903092846) (lf 999903581552459918)) (node (lf 135802102669491) (lf 116558702215196) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 1130494775464869902) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 95117487743109) (lf 3350935) (lf 127552744914956) (lf 95117487743109)) (node (lf 57727649128485) (lf 900827139535339566) (lf 8781695110963702595632) (lf 57727649128485)) (node (lf 4362575925) (lf 11275305000) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 1107970730551590934) (lf 778333) (lf 778333))) (node (node (lf 14161207443) (lf 3457327) (lf 9002803819577788989454) (lf 14161207443)) (node (lf 103915460010125) (lf 1597564) (lf 103915460010125) (lf 103915460010125)) (node (lf 8412670170696942895236) (lf 12080611380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 882802294390292528) (lf 942183) (lf 942183))) (node (node (lf 7896026205551489900678) (lf 3514795) (lf 9076590800270807924758) (lf 7896026205551489900678)) (node (lf 106114751783085) (lf 9664692240) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758980237) (lf 10402988040) (lf 13758980237) (lf 13758980237)) (node (lf 7047028777) (lf 1130534363923857512) (lf 7047028777) (lf 7047028777)))))) (node (node (node (node (node (lf 90117) (lf 128108541542568) (lf 1071986464089030764) (lf 90117)) (node (lf 48929945346069) (lf 3178857) (lf 108862657576996) (lf 48929945346069)) (node (lf 106114751766673) (lf 8264843990133075312664) (lf 106114751766673) (lf 106114751766673)) (node (lf 15906480269) (lf 1130494775062216712) (lf 15906480269) (lf 15906480269))) (node (node (lf 13355835527) (lf 134706416484532) (lf 7969741112153366380552) (lf 13355835527)) (node (lf 417827) (lf 83571205759000) (lf 8707610890496253411364) (lf 417827)) (node (lf 135802102669463) (lf 1008892086760243228) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1130511268139532302) (lf 1761367) (lf 1761367))) (node (node (lf 112711552835717) (lf 3211529) (lf 6493992581253686394892) (lf 112711552835717)) (node (lf 57728186064937) (lf 900827139937992756) (lf 7969885253729721565240) (lf 57728186064937)) (node (lf 4094009373) (lf 8264925065921484406828) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608356753915930) (lf 16845684774) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 46731190509587) (lf 3424567) (lf 8707754993589701623822) (lf 46731190509587)) (node (lf 8707655931444491223180) (lf 139646433460291) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12027664485213765386246) (lf 112162400469046) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925349) (lf 1130522265537675312) (lf 1925349) (lf 1925349)))) (node (node (node (lf 1204359) (lf 7315497005) (lf 6051171642093026263048) (lf 1204359)) (node (lf 119307280507017) (lf 3342709) (lf 135251071254566) (lf 119307280507017)) (node (lf 31339638579237) (lf 95667712540696) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966907023) (lf 1130533257969762312) (lf 14966907023) (lf 14966907023))) (node (node (lf 79791760605869319544422404) (lf 1112522164304265398) (lf 9002839845076273135624) (lf 79791760605869319544422404)) (node (lf 125905692598437) (lf 10469531676) (lf 8707836070477622345764) (lf 125905692598437)) (node (lf 31339772715033) (lf 109961766567966) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804250415303) (lf 738675560972320788) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 9961448974183116652550) (lf 3358995) (lf 7231952416195958210572) (lf 9961448974183116652550)) (node (lf 101716168319113) (lf 12885450816) (lf 9003083072441500418116) (lf 101716168319113)) (node (lf 8523341855) (lf 918828890305691692) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 15973179502) (lf 1810525) (lf 1810525))) (node (node (lf 86321931657349) (lf 3178821) (lf 107762072190996) (lf 86321931657349)) (node (lf 91277957943850287122137102) (lf 6420178585559972954128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933166964745) (lf 123158187999296) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 1130531062167699512) (lf 7852597349) (lf 7852597349)))) (node (node (node (lf 4630618117) (lf 17114718383) (lf 7969660047360073564168) (lf 4630618117)) (node (lf 1286299) (lf 107214463729699) (lf 134152767569976) (lf 1286299)) (node (lf 99517816152213) (lf 9371954879332323426328) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1130500272888872972) (lf 14295916691) (lf 14295916691))) (node (node (lf 7379382255801213173892) (lf 115457101795695841518534718) (lf 9002983960264349253640) (lf 7379382255801213173892)) (node (lf 88859811120685952419553314) (lf 774711505823563816) (lf 9003056034351061729318) (lf 88859811120685952419553314)) (node (lf 106115288604825) (lf 94569274638376) (lf 106115288604825) (lf 106115288604825)) (node (lf 48934106603545) (lf 1071941933398343700) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9346855575561) (lf 3490077) (lf 8781713105571002810380) (lf 9346855575561)) (node (lf 11611234443) (lf 963882476215304259) (lf 11611234443) (lf 11611234443)) (node (lf 869299194305118384) (lf 8265006131814288850990) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832738461) (lf 1062939679260966939) (lf 14832738461) (lf 14832738461))) (node (node (lf 1237015) (lf 3375437) (lf 7969822183543728963604) (lf 1237015)) (node (lf 8781505959783715651750) (lf 7527046280379342618640) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107668906183) (lf 954875279510765644) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547845) (lf 1098986071620747332) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 1006706695) (lf 111830139851395719213236274) (lf 127552476479496) (lf 1006706695)) (node (lf 8117414155484147122316) (lf 13087408144) (lf 129756868477016) (lf 8117414155484147122316)) (node (lf 65424767508519) (lf 98966515908636) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 1107970729880502284) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 42333143965709) (lf 794689) (lf 7305577262904345001996) (lf 42333143965709)) (node (lf 31338833174565) (lf 864785697394393132) (lf 9076680886557006659632) (lf 31338833174565)) (node (lf 1564843) (lf 7822320299542938452008) (lf 1564843) (lf 1564843)) (node (lf 123709622509721) (lf 891797948437413910) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9731940489) (lf 3227943) (lf 129751902421006) (lf 9731940489)) (node (lf 90673421238057828838834188) (lf 1144031961552699427) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 97926681115943860034904130) (lf 100067638165556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 2089183) (lf 1130531060959739942) (lf 2089183) (lf 2089183))) (node (node (lf 118207768879239) (lf 3211609) (lf 129752439291926) (lf 118207768879239)) (node (lf 35737416605737) (lf 105562780467216) (lf 35737416605737) (lf 35737416605737)) (node (lf 1663115) (lf 1144037459111149664) (lf 1663115) (lf 1663115)) (node (lf 16577798375) (lf 1044953871208480856) (lf 16577798375) (lf 16577798375))))) (node (node (node (node (lf 286727) (lf 128108407095464) (lf 1099009161364930670) (lf 286727)) (node (lf 31337759285257) (lf 3342697) (lf 130852890460196) (lf 31337759285257)) (node (lf 797232803100295312) (lf 86871619387416) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1663175) (lf 1130500272620437512) (lf 1663175) (lf 1663175))) (node (node (lf 7305658333200028598407) (lf 2023543) (lf 6789194527430081380360) (lf 7305658333200028598407)) (node (lf 1466531) (lf 878294296783290396) (lf 7969786163542802956324) (lf 1466531)) (node (lf 135801968320663) (lf 6715371534432717832222) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 1130522263255973902) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 7527046280383705464964) (lf 3326217) (lf 9002749775282748817420) (lf 7527046280383705464964)) (node (lf 101716168335525) (lf 98966986260532) (lf 9002983986652628320312) (lf 101716168335525)) (node (lf 12953559213) (lf 98967589650476) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 16845832248) (lf 2056413) (lf 2056413))) (node (node (lf 29139004465157) (lf 3211577) (lf 9002983963562884136974) (lf 29139004465157)) (node (lf 1433647) (lf 6346364587667236257808) (lf 1433647) (lf 1433647)) (node (lf 14430052551) (lf 963870384137617462) (lf 14430052551) (lf 14430052551)) (node (lf 1925351) (lf 1130533260654116912) (lf 1925351) (lf 1925351)))) (node (node (node (lf 1335435) (lf 130307833233612) (lf 7969633025762309292040) (lf 1335435)) (node (lf 119309428007061) (lf 3187075) (lf 118759067680816) (lf 119309428007061)) (node (lf 64324987412501) (lf 8264961083723387158552) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843405) (lf 1130537656016338952) (lf 1843405) (lf 1843405))) (node (node (lf 92918464454791) (lf 1040507) (lf 8707745983091911983112) (lf 92918464454791)) (node (lf 125906229502117) (lf 774708756708950046) (lf 7231916401692590342182) (lf 125906229502117)) (node (lf 35737953443865) (lf 116558836432926) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 828747553519894548) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 96217938927759) (lf 3326229) (lf 7969876222341210996748) (lf 96217938927759)) (node (lf 128105521225897) (lf 918844288233209928) (lf 9002983994349209714758) (lf 128105521225897)) (node (lf 17114341567) (lf 123156845821996) (lf 17114341567) (lf 17114341567)) (node (lf 6510321693) (lf 16509747227) (lf 6510321693) (lf 6510321693))) (node (node (lf 117108257235077) (lf 3293509) (lf 129752305074196) (lf 117108257235077)) (node (lf 105015240155303) (lf 6420223621556246741008) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259970569) (lf 139650862661696) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 1130537659237564472) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 9463472261) (lf 7449976881) (lf 6124994647185017716744) (lf 9463472261)) (node (lf 1286173) (lf 756694357259911184) (lf 127556503011396) (lf 1286173)) (node (lf 134702591025317) (lf 8264852999531353325596) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 891797947766325260) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 7379454317793767399556) (lf 1148555360443547838) (lf 9003056017858387312648) (lf 7379454317793767399556)) (node (lf 100617059377319) (lf 878307491728326696) (lf 7305739412282139934768) (lf 100617059377319)) (node (lf 864792845361676440) (lf 7379481348182792060968) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332287332425) (lf 1107970730417373204) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 10035244958226898321416) (lf 3440927) (lf 82472901722126) (lf 10035244958226898321416)) (node (lf 1417261) (lf 112158508154947) (lf 1417261) (lf 1417261)) (node (lf 106115624272048) (lf 8265060175009817395246) (lf 106115624272048) (lf 106115624272048)) (node (lf 8523620447) (lf 1107975678689460260) (lf 8523620447) (lf 8523620447))) (node (node (lf 30238650327059) (lf 3490125) (lf 8560262109091584475156) (lf 30238650327059)) (node (lf 8781505959233624260750) (lf 7084333429808762830864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638012101) (lf 139651667968076) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 972886381565771846) (lf 1892455) (lf 1892455)))) (node (node (node (lf 1543626759) (lf 16577880243) (lf 135249057988616) (lf 1543626759)) (node (lf 10551960982613777399822) (lf 711652308504789016) (lf 129757942218856) (lf 10551960982613777399822)) (node (lf 93694038668630720082395158) (lf 864776898684125212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 698140415144149006) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 90169349013516) (lf 81000834017446539126980612)) (node (lf 26940786663433) (lf 963864884028997667) (lf 9002902917461288992816) (lf 26940786663433)) (node (lf 1466523) (lf 9371846801737359360040) (lf 1466523) (lf 1466523)) (node (lf 119311307448473) (lf 1044920335768289302) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1204243) (lf 3375405) (lf 6494001589552452780046) (lf 1204243)) (node (lf 130304007577771) (lf 15033983072) (lf 130304007577771) (lf 130304007577771)) (node (lf 97926681115943859833552900) (lf 109963242962996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510338137) (lf 1130534359494672422) (lf 6510338137) (lf 6510338137))) (node (node (lf 100615985488007) (lf 3391835) (lf 7305658333195195957270) (lf 100615985488007)) (node (lf 4362477613) (lf 8265060158517142978576) (lf 4362477613) (lf 4362477613)) (node (lf 59928551661581) (lf 1130480481410842632) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 1130534362850115672) (lf 16040911047) (lf 16040911047))))) (node (node (node (node (lf 548883) (lf 15906726091) (lf 1130538762775740532) (lf 548883)) (node (lf 10330573011789929414664) (lf 3457393) (lf 101166210285606) (lf 10330573011789929414664)) (node (lf 3691421747) (lf 8264898033328603856920) (lf 3691421747) (lf 3691421747)) (node (lf 1958087) (lf 1130511267736879112) (lf 1958087) (lf 1958087))) (node (node (lf 40133315338247) (lf 140204310421687) (lf 8560081958509419560968) (lf 40133315338247)) (node (lf 55528894341157) (lf 810733699330375708) (lf 7305739405685070168100) (lf 55528894341157)) (node (lf 9076626847213796245654) (lf 7527046288075924013086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 1071941932995690510) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1171471) (lf 3162383) (lf 8560036924712169029644) (lf 1171471)) (node (lf 97318121824393) (lf 900827140072210486) (lf 8560181070686570725444) (lf 97318121824393)) (node (lf 12684992669) (lf 8265006130714777223212) (lf 12684992669) (lf 12684992669)) (node (lf 2056415) (lf 16845946950) (lf 2056415) (lf 2056415))) (node (node (lf 83418980840614172431630340) (lf 3440955) (lf 9003074035555431710734) (lf 83418980840614172431630340)) (node (lf 25841409253391) (lf 7822104113566684741648) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430036103) (lf 9371954895824997842998) (lf 14430036103) (lf 14430036103)) (node (lf 1990891) (lf 1130538758212337712) (lf 1990891) (lf 1990891)))) (node (node (node (lf 7158066364012550996100) (lf 1067481769849749676) (lf 9002650693891923230728) (lf 7158066364012550996100)) (node (lf 972878684850667668) (lf 3416479) (lf 134152230699056) (lf 972878684850667668)) (node (lf 64325255864341) (lf 8265042148516679974936) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843345) (lf 698139315498287116) (lf 1843345) (lf 1843345))) (node (node (lf 110512261111943) (lf 2056435) (lf 8560181037701221892104) (lf 110512261111943)) (node (lf 8412526040113757855906) (lf 918821190502998046) (lf 9002803832771928522790) (lf 8412526040113757855906)) (node (lf 101717107974313) (lf 9371954882630858309662) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571270) (lf 891797948303196180) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 10671480971) (lf 3326231) (lf 7969885229540465754124) (lf 10671480971)) (node (lf 8560118009301034123428) (lf 963880284506996808) (lf 8707908156658962727000) (lf 8560118009301034123428)) (node (lf 12819226783) (lf 139649520484396) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 747687708499165220) (lf 8389369933) (lf 8389369933))) (node (node (lf 117110136348821) (lf 3227975) (lf 7231862348601457147924) (lf 117110136348821)) (node (lf 131404458762415) (lf 7895963147455695224848) (lf 131404458762415) (lf 131404458762415)) (node (lf 12101532535098123517960) (lf 116561655005256) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 6778560549) (lf 972885282054144068) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 10000375941) (lf 893033) (lf 8781325793804024987656) (lf 10000375941)) (node (lf 10478164998020038606860) (lf 864780748316999696) (lf 135253084520516) (lf 10478164998020038606860)) (node (lf 9002857885867424759972) (lf 7527028272577902870556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 1044920335097200652) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 9597722763) (lf 8523849825) (lf 9003083039456151584776) (lf 9597722763)) (node (lf 100617059360903) (lf 918841537642201128) (lf 9002839867066505691184) (lf 100617059360903)) (node (lf 1007679) (lf 7822230227550390878248) (lf 1007679) (lf 1007679)) (node (lf 12691792317210438565960) (lf 738675561106538518) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 1225005488064790536) (lf 3178789) (lf 90169483231246) (lf 1225005488064790536)) (node (lf 59926672416805) (lf 14228414548) (lf 59926672416805) (lf 59926672416805)) (node (lf 614467) (lf 117659421818926) (lf 614467) (lf 614467)) (node (lf 8523603999) (lf 1130504672680280102) (lf 8523603999) (lf 8523603999))) (node (node (lf 84023517438318590189256710) (lf 3424597) (lf 90170020102166) (lf 84023517438318590189256710)) (node (lf 26941189365777) (lf 7895990169053459496976) (lf 26941189365777) (lf 26941189365777)) (node (lf 128106595131529) (lf 123159530176596) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 1062958374113345606) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 4764917767) (lf 68727329415221) (lf 7969732104954111623176) (lf 4764917767)) (node (lf 855771350710796430) (lf 900803493190197272) (lf 134156257230956) (lf 855771350710796430)) (node (lf 93696104730989123407757334) (lf 7822338307344378200092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330671253) (lf 16845488142) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 95118293049483) (lf 3293443) (lf 107761535320076) (lf 95118293049483)) (node (lf 57727112241161) (lf 94568939749420) (lf 9002983982254581809200) (lf 57727112241161)) (node (lf 2056347) (lf 117659019165736) (lf 2056347) (lf 2056347)) (node (lf 977398781112287384) (lf 1130534358420930582) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 12013707411) (lf 3359023) (lf 7969786151448175050766) (lf 12013707411)) (node (lf 130304007577765) (lf 1144037463741677664) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670172896167502018) (lf 116560312827956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709958095064) (lf 1130538757541249062) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7895918115861830975622) (lf 3408225) (lf 7969786155846221561878) (lf 7895918115861830975622)) (node (lf 3288670225) (lf 117657408552976) (lf 3288670225) (lf 3288670225)) (node (lf 12249124504285601153036) (lf 1130484879457419272) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15503777959) (lf 1062977065811017832) (lf 15503777959) (lf 15503777959))))) (node (node (node (node (lf 1204357) (lf 68726792478797) (lf 8707493781512778776584) (lf 1204357)) (node (lf 84122774184073) (lf 3195253) (lf 127554489745446) (lf 84122774184073)) (node (lf 12282388627) (lf 9371720692151699734552) (lf 12282388627) (lf 12282388627)) (node (lf 1958031) (lf 1130522262853320712) (lf 1958031) (lf 1958031))) (node (node (lf 40134926082057) (lf 135805189939383) (lf 9076590792574226530312) (lf 40134926082057)) (node (lf 88255274414891845003001860) (lf 954848888547205148) (lf 8707745998485074772004) (lf 88255274414891845003001860)) (node (lf 35737953558581) (lf 98966650126366) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415315) (lf 698140415546802196) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 25839664226311) (lf 3408145) (lf 7969786150348663422988) (lf 25839664226311)) (node (lf 128104447402121) (lf 1144014369366499382) (lf 8781623064364780814404) (lf 128104447402121)) (node (lf 4228309039) (lf 7896107278036934131756) (lf 4228309039) (lf 4228309039)) (node (lf 1728667) (lf 16846225512) (lf 1728667) (lf 1728667))) (node (node (lf 117108257235091) (lf 3350935) (lf 90169885884436) (lf 117108257235091)) (node (lf 91276186993368266130636814) (lf 7379400270195359711248) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933166964805) (lf 112163071557696) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 1130512370469748792) (lf 1990819) (lf 1990819)))) (node (node (node (lf 2483101701) (lf 13503584176538450182190) (lf 6124985639985762959368) (lf 2483101701)) (node (lf 1269787) (lf 3539325) (lf 118759604551736) (lf 1269787)) (node (lf 93089501971846011145191444) (lf 116558433779736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123158994157712) (lf 738675560435449868) (lf 123158994157712) (lf 123158994157712))) (node (node (lf 92919001391241) (lf 8389566525) (lf 9076689871766028861448) (lf 92919001391241)) (node (lf 1368103) (lf 10603749406) (lf 7969885243834116915238) (lf 1368103)) (node (lf 101717107875993) (lf 7084324435803647606824) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002144061472918) (lf 1044920335634071572) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 11745222791) (lf 3375389) (lf 8707836057283482812428) (lf 11745222791)) (node (lf 8560118009301034107016) (lf 109964250021960) (lf 8781713156148537688168) (lf 8560118009301034107016)) (node (lf 4362543153) (lf 7896026214343152943150) (lf 4362543153) (lf 4362543153)) (node (lf 15101305037) (lf 891802896575283236) (lf 15101305037) (lf 15101305037))) (node (node (lf 7822230220957885309074) (lf 3375433) (lf 6789194534027151147028) (lf 7822230220957885309074)) (node (lf 105015105872015) (lf 6420241635954756255760) (lf 105015105872015) (lf 105015105872015)) (node (lf 110514274869385) (lf 123158724870216) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 1062957274601717828) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 13221666949) (lf 1657385143260479536) (lf 101164197019656) (lf 13221666949)) (node (lf 846763051944411276) (lf 918841536031588368) (lf 130855172161606) (lf 846763051944411276)) (node (lf 9002857885867424645268) (lf 94568469331996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 1071941932861472780) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 13624270987) (lf 8523620417) (lf 7969633027961332547596) (lf 13624270987)) (node (lf 8486322021408760414342) (lf 107213659013160) (lf 8560172052492199690288) (lf 8486322021408760414342)) (node (lf 1548459) (lf 8264961092519480180776) (lf 1548459) (lf 1548459)) (node (lf 123709622509781) (lf 1130500273559961622) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 97316511015049) (lf 3309861) (lf 107761669537806) (lf 97316511015049)) (node (lf 90671650296583557193433100) (lf 14362001443) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663171) (lf 9371954891426951331886) (lf 1663171) (lf 1663171)) (node (lf 15101321375) (lf 1130512369261789222) (lf 15101321375) (lf 15101321375))) (node (node (lf 118207768879251) (lf 3408215) (lf 107762206408726) (lf 118207768879251)) (node (lf 3288719401) (lf 98965710602256) (lf 3288719401) (lf 3288719401)) (node (lf 128107668906121) (lf 14362312790) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 1098987171132375110) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 11208302727) (lf 112434676543674628493180980) (lf 9002749773083725561864) (lf 11208302727)) (node (lf 8191210140077751713934) (lf 963853888912908312) (lf 135256305746036) (lf 8191210140077751713934)) (node (lf 105015777091751) (lf 954848891231698972) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 792718756098211854) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 112709673787525) (lf 3449251) (lf 129751768203276) (lf 112709673787525)) (node (lf 31338833158153) (lf 918841538044854318) (lf 8781713125362212110384) (lf 31338833158153)) (node (lf 4362575901) (lf 139649252048936) (lf 4362575901) (lf 4362575901)) (node (lf 761931) (lf 1130538756467507222) (lf 761931) (lf 761931))) (node (node (lf 7748434236364146507923) (lf 3506479) (lf 7231952417295469838350) (lf 7748434236364146507923)) (node (lf 130304812884133) (lf 17046986878) (lf 130304812884133) (lf 130304812884133)) (node (lf 8412670172895966150788) (lf 139650057355316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843843) (lf 1130511270421233712) (lf 843843) (lf 843843))) (node (node (lf 7896026205551422750854) (lf 3162467) (lf 91270471270436) (lf 7896026205551422750854)) (node (lf 97318524526737) (lf 139647641436176) (lf 97318524526737) (lf 97318524526737)) (node (lf 112713566560397) (lf 16845438984) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282128667113555558440) (lf 1099005862830047336) (lf 13282128667113555558440) (lf 13282128667113555558440)))))) (node (node (node (node (node (lf 155653) (lf 1049465172316979368) (lf 1130534364192292972) (lf 155653)) (node (lf 31337759301641) (lf 3211625) (lf 118758262374436) (lf 31337759301641)) (node (lf 106114751733905) (lf 85772107743256) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306960629957) (lf 792708304429342728) (lf 130306960629957) (lf 130306960629957))) (node (node (lf 11208417415) (lf 1103514964915290292) (lf 8560036922513145774088) (lf 11208417415)) (node (lf 1351843) (lf 1143997876692082712) (lf 9002758795676143108132) (lf 1351843)) (node (lf 100617327796375) (lf 10469998620) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587207) (lf 891797947900542990) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 112711552966797) (lf 3227913) (lf 7305649320498383061004) (lf 112711552966797)) (node (lf 57727649128457) (lf 963869282075697204) (lf 8707755016679445807160) (lf 57727649128457)) (node (lf 8389107757) (lf 95669054717996) (lf 8389107757) (lf 8389107757)) (node (lf 1827037) (lf 11812429872) (lf 1827037) (lf 1827037))) (node (node (lf 29139004497941) (lf 3473719) (lf 9002902898769591320590) (lf 29139004497941)) (node (lf 8707709976289488486540) (lf 139651063988348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12027736542807803314182) (lf 918834387863830582) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990885) (lf 1044931880975925296) (lf 1990885) (lf 1990885)))) (node (node (node (lf 1335431) (lf 68726792233005) (lf 6124958618387998687240) (lf 1335431)) (node (lf 119309428007063) (lf 3252619) (lf 101166881374256) (lf 119309428007063)) (node (lf 64325255864371) (lf 9371729699350954491928) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040648847) (lf 1071941932593037320) (lf 16040648847) (lf 16040648847))) (node (node (lf 79791760605869320014209030) (lf 1144050110474928310) (lf 7305793433487435923464) (lf 79791760605869320014209030)) (node (lf 99517145063557) (lf 89620667662364) (lf 8707908128071660404772) (lf 99517145063557)) (node (lf 35737953542185) (lf 112160789856286) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441649815) (lf 747682760227078164) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 96216999387275) (lf 3178773) (lf 7305739392490930634764) (lf 96216999387275)) (node (lf 128105521160357) (lf 13087801408) (lf 8560262136579375169606) (lf 128105521160357)) (node (lf 12953575607) (lf 9371864818334892130348) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 16846274670) (lf 6510321749) (lf 6510321749))) (node (node (lf 99516339658901) (lf 3195205) (lf 108861583835156) (lf 99516339658901)) (node (lf 97318524510375) (lf 7379409277394614468624) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259986953) (lf 1008911877969543232) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1130533261190987832) (lf 7047258181) (lf 7047258181)))) (node (node (node (lf 2483200005) (lf 1144045712696983726) (lf 8707529810309797806088) (lf 2483200005)) (node (lf 1302683) (lf 878285499884830736) (lf 135252279214136) (lf 1302683)) (node (lf 103916265447589) (lf 10201563160) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 828747552983023628) (lf 16309215443) (lf 16309215443))) (node (node (lf 7379454313395251101828) (lf 140204310388927) (lf 9076770936559321677832) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 878296496611885096) (lf 8781713119864653971494) (lf 88859811084653856798556166)) (node (lf 864792845495992488) (lf 774711503206318120) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287348809) (lf 1130534358286712852) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 26939175854093) (lf 3522845) (lf 9003083041655174840332) (lf 26939175854093)) (node (lf 15772000427) (lf 13690830915) (lf 15772000427) (lf 15772000427)) (node (lf 869299194305118384) (lf 105564793733166) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1008927826794610844) (lf 1062939682415673380) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 30238650343447) (lf 3391821) (lf 8560117993903508357140) (lf 30238650343447)) (node (lf 8781442908838841073806) (lf 8264916043329066860560) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119310502125705) (lf 117661435084876) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547813) (lf 1130537660042870852) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 1543577607) (lf 16577896691) (lf 129751499767816) (lf 1543577607)) (node (lf 34636696838159) (lf 79173159247888) (lf 130856380121176) (lf 34636696838159)) (node (lf 65424767508503) (lf 8264961085922410414108) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319253) (lf 1130538755796418572) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 42334217707533) (lf 3162371) (lf 7969660049559096819724) (lf 42334217707533)) (node (lf 22542605918217) (lf 900827139401121836) (lf 7969885249331675054128) (lf 22542605918217)) (node (lf 1564827) (lf 7896107275837910876200) (lf 1564827) (lf 1564827)) (node (lf 119311441666201) (lf 1130512368188047382) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 11879456909) (lf 3260711) (lf 130851414065166) (lf 11879456909)) (node (lf 90673421238059478307602444) (lf 1144031961552699459) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 97926090784102505085681668) (lf 105565196386356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826975) (lf 1062940781927301158) (lf 1826975) (lf 1826975))) (node (node (lf 118209782161559) (lf 3277145) (lf 134150485868566) (lf 118209782161559)) (node (lf 26941055115281) (lf 7527172381168909221904) (lf 26941055115281) (lf 26941055115281)) (node (lf 1679437) (lf 17046683772) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 1130531064315183192) (lf 15638257863) (lf 15638257863))))) (node (node (node (node (lf 548871) (lf 1925227) (lf 1130537662861443182) (lf 548871)) (node (lf 48929945329673) (lf 3244399) (lf 134151425392676) (lf 48929945329673)) (node (lf 864788446912544912) (lf 9371657641756916432920) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1958091) (lf 828747552714588168) (lf 1958091) (lf 1958091))) (node (node (lf 1122313) (lf 69826975031351) (lf 7231916385199915925512) (lf 1122313)) (node (lf 1351717) (lf 774708756574732316) (lf 8560081973902582349860) (lf 1351717)) (node (lf 7010591510958326464662) (lf 7379454321087469649950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1044920335231418382) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 7527046286980976582794) (lf 3195149) (lf 6494001588452941152268) (lf 7527046286980976582794)) (node (lf 92919941079177) (lf 98964368547892) (lf 8707908139066776682552) (lf 92919941079177)) (node (lf 12953559197) (lf 810742499248603180) (lf 12953559197) (lf 12953559197)) (node (lf 1810587) (lf 13154607172) (lf 1810587) (lf 1810587))) (node (node (lf 46732801187861) (lf 3277113) (lf 8707908115977032499214) (lf 46732801187861)) (node (lf 26941189316623) (lf 6420151563962208682000) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512007) (lf 9371909859828724056118) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 1071953478740197424) (lf 1990887) (lf 1990887)))) (node (node (node (lf 1597579) (lf 130307833233580) (lf 8559928836122088685576) (lf 1597579)) (node (lf 119309428007049) (lf 3219847) (lf 127555160834096) (lf 119309428007049)) (node (lf 33538930286629) (lf 100065759117336) (lf 33538930286629) (lf 33538930286629)) (node (lf 1679505) (lf 1107970729612066824) (lf 1679505) (lf 1679505))) (node (node (lf 110510650499207) (lf 1007731) (lf 8781532959386884407304) (lf 110510650499207)) (node (lf 125905692565637) (lf 810734798842003486) (lf 7969786164642314584102) (lf 125905692565637)) (node (lf 11511025036863824265240) (lf 117658348077086) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116164759) (lf 1130504671472320532) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 10671497359) (lf 3162391) (lf 8560172032700990390284) (lf 10671497359)) (node (lf 128104984289417) (lf 954873077803057219) (lf 9076770970644182138950) (lf 128104984289417)) (node (lf 12819292335) (lf 1008900882853265452) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 16510050422) (lf 6241820749) (lf 6241820749))) (node (node (lf 117110136316053) (lf 3342661) (lf 130851816718356) (lf 117110136316053)) (node (lf 97318524477583) (lf 6715371526736136437776) (lf 97318524477583) (lf 97318524477583)) (node (lf 57730333745161) (lf 7822338331533634011208) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 1130538758749208632) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 10000343173) (lf 909417) (lf 6493929528659879837704) (lf 10000343173)) (node (lf 10478020865789331144716) (lf 878294295977984016) (lf 129755526299716) (lf 10478020865789331144716)) (node (lf 134702591025301) (lf 86871887822876) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981))) (node (node (lf 1138699) (lf 1148555359906676926) (lf 9076842994153359736840) (lf 1138699)) (node (lf 96218610196615) (lf 900812289283219496) (lf 7969822198936891752496) (lf 96218610196615)) (node (lf 499755) (lf 8264925063722461151272) (lf 499755) (lf 499755)) (node (lf 53332287332377) (lf 1130538756333289492) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1224988445433233416) (lf 3473695) (lf 6493929531958414721038) (lf 1224988445433233416)) (node (lf 26941055131685) (lf 112163273277516) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115490054320) (lf 7896161322331974303790) (lf 106115490054320) (lf 106115490054320)) (node (lf 6510338079) (lf 792724804284579878) (lf 6510338079) (lf 6510338079))) (node (node (lf 47830836371475) (lf 3539277) (lf 8707836061681529323540) (lf 47830836371475)) (node (lf 1450033) (lf 7379481334988652527632) (lf 1450033) (lf 1450033)) (node (lf 13490495625) (lf 1144026463994871884) (lf 13490495625) (lf 13490495625)) (node (lf 7449944167) (lf 1130522267014070342) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 2617368583) (lf 16309182643) (lf 6125057697579801018376) (lf 2617368583)) (node (lf 86441664369572064459407374) (lf 774708756306296856) (lf 130857453863016) (lf 86441664369572064459407374)) (node (lf 93696104730989123407855654) (lf 7527172387765978988572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 1130485979371716622) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 86321394720907) (lf 3227907) (lf 91268860657676) (lf 86321394720907)) (node (lf 57727649128487) (lf 1008900885470511148) (lf 8560262124484747264048) (lf 57727649128487)) (node (lf 2056371) (lf 112161460944936) (lf 2056371) (lf 2056371)) (node (lf 123709622395033) (lf 1130531059885998102) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1543675923) (lf 3391789) (lf 7969741115451901263886) (lf 1543675923)) (node (lf 130303739125925) (lf 123156242071648) (lf 130303739125925) (lf 130303739125925)) (node (lf 117111747322053) (lf 7822338320538517733428) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348696) (lf 1098969578946330662) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 118208171532423) (lf 3473755) (lf 8707610882799672016918) (lf 118208171532423)) (node (lf 3288702993) (lf 112159850332176) (lf 3288702993) (lf 3288702993)) (node (lf 12249124504285601153092) (lf 698136016694919176) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911015) (lf 1098997066737025112) (lf 16040911015) (lf 16040911015))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15906726059) (lf 76974940848136) (lf 77978150488493595035746308)) (node (lf 10330573028832560988180) (lf 3482023) (lf 107763280150566) (lf 10330573028832560988180)) (node (lf 12282405043) (lf 92369177608216) (lf 12282405043) (lf 12282405043)) (node (lf 1630351) (lf 891797947497889800) (lf 1630351) (lf 1630351))) (node (node (lf 22541666230281) (lf 140204310323415) (lf 8707655911099364409352) (lf 22541666230281)) (node (lf 88253503491431971867082756) (lf 900805692213452828) (lf 7969822192339821985828) (lf 88253503491431971867082756)) (node (lf 9076653869361651826838) (lf 774706005648179230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511405016791359471638) (lf 1130534357884059662) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 17043571204107) (lf 3211535) (lf 8707610877302113878028) (lf 17043571204107)) (node (lf 128104984289447) (lf 963877534855512118) (lf 8781541999571487998020) (lf 128104984289447)) (node (lf 1564735) (lf 105564659515436) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 14496784472) (lf 1826971) (lf 1826971))) (node (node (lf 83418980840616371656237060) (lf 3473723) (lf 9003083042754686468110) (lf 83418980840616371656237060)) (node (lf 34637770711055) (lf 83572547584016) (lf 34637770711055) (lf 34637770711055)) (node (lf 15503777927) (lf 12214829110) (lf 15503777927) (lf 15503777927)) (node (lf 1925315) (lf 882806692436803640) (lf 1925315) (lf 1925315)))) (node (node (node (lf 1089541) (lf 130307430383788) (lf 9076437670186895654920) (lf 1089541)) (node (lf 7969822186296669536392) (lf 3441021) (lf 135251742343216) (lf 7969822186296669536392)) (node (lf 33538661720085) (lf 109961363914776) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101173961) (lf 1130484879725854732) (lf 15101173961) (lf 15101173961))) (node (node (lf 92919001325701) (lf 2056427) (lf 8707754990291166740488) (lf 92919001325701)) (node (lf 8412490009117514285188) (lf 963857187447529502) (lf 9076590809066900946982) (lf 8412490009117514285188)) (node (lf 101717107974297) (lf 10604216350) (lf 101717107974297) (lf 101717107974297)) (node (lf 8191327264458147414166) (lf 1130512368053829652) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 11745222795) (lf 3408153) (lf 8560181039900245147660) (lf 11745222795)) (node (lf 8560081976655523119240) (lf 13423108168) (lf 9076843038133824847960) (lf 8560081976655523119240)) (node (lf 17114325167) (lf 1144008871808827436) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 792723704772952100) (lf 6241755165) (lf 6241755165))) (node (node (lf 117110136283269) (lf 3260743) (lf 7969732111551181389844) (lf 117110136283269)) (node (lf 131403519221903) (lf 8264898028930557345808) (lf 131403519221903) (lf 131403519221903)) (node (lf 13490512069) (lf 954873080487510088) (lf 13490512069) (lf 13490512069)) (node (lf 15906709733) (lf 1130522266879852612) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 11074117765) (lf 7315726385) (lf 90169080578056) (lf 11074117765)) (node (lf 85837127663780156267462668) (lf 878307490117713936) (lf 118760544075846) (lf 85837127663780156267462668)) (node (lf 9002857885867424759956) (lf 7822176177757792567324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 1130531059214909452) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 11476770955) (lf 8523849793) (lf 9076870015751124008968) (lf 11476770955)) (node (lf 6715398561535624495238) (lf 963862685005930536) (lf 9076626843361478115376) (lf 6715398561535624495238)) (node (lf 94905178124558540946620442) (lf 98967321215016) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12691792317210438565912) (lf 747682760361295894) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 79724190736521) (lf 3195173) (lf 91268994875406) (lf 79724190736521)) (node (lf 59926672416781) (lf 14227767363) (lf 59926672416781) (lf 59926672416781)) (node (lf 680003) (lf 963865986091106350) (lf 680003) (lf 680003)) (node (lf 15101321431) (lf 882796796832153638) (lf 15101321431) (lf 15101321431))) (node (node (lf 84023517546404981246148614) (lf 3473749) (lf 91269531746326) (lf 84023517546404981246148614)) (node (lf 3288719405) (lf 95667175669776) (lf 3288719405) (lf 3288719405)) (node (lf 15638143177) (lf 14228095060) (lf 15638143177) (lf 15638143177)) (node (lf 7986864231) (lf 1130533262130511942) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 4765048839) (lf 64329148440629) (lf 8560027915313891016712) (lf 4765048839)) (node (lf 999886538786652302) (lf 900827138058944536) (lf 135255768875116) (lf 999886538786652302)) (node (lf 101717107957927) (lf 112160655638556) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 738675560569667598) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 112710479093899) (lf 3318163) (lf 108861046964236) (lf 112710479093899)) (node (lf 31339370061861) (lf 107213927448620) (lf 9076770958549554233392) (lf 31339370061861)) (node (lf 9224227824150015983770) (lf 123156577386536) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1008925627905540248) (lf 1098963531296833558) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 14161191059) (lf 3408175) (lf 8560081961807954444302) (lf 14161191059)) (node (lf 103915728511117) (lf 1335420) (lf 103915728511117) (lf 103915728511117)) (node (lf 7822338331541218279556) (lf 117659824472116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 828759098861748272) (lf 843877) (lf 843877))) (node (node (lf 7896026205551489900690) (lf 3440993) (lf 8707655918795945803798) (lf 7896026205551489900690)) (node (lf 4362477585) (lf 123154966773776) (lf 4362477585) (lf 4362477585)) (node (lf 12249124504285601103884) (lf 698140414741495816) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9076870068535266164902) (lf 1130533264412213352) (lf 9076870068535266164902) (lf 9076870068535266164902))))) (node (node (node (node (lf 1335429) (lf 59930564993069) (lf 5460875831733246869512) (lf 1335429)) (node (lf 101715094462613) (lf 3228021) (lf 129753513033766) (lf 101715094462613)) (node (lf 16308953267) (lf 7379481339386699038744) (lf 16308953267) (lf 16308953267)) (node (lf 16040681671) (lf 1044920334828765192) (lf 16040681671) (lf 16040681671))) (node (node (lf 79790579942186610048679940) (lf 1144050111280365782) (lf 7231952413996934955016) (lf 79790579942186610048679940)) (node (lf 88255274414894044026257412) (lf 963856087935901724) (lf 7969885242734605287460) (lf 88255274414894044026257412)) (node (lf 31339772813353) (lf 8264961087021922041886) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748119) (lf 1130485979774369812) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 25840603766799) (lf 3440913) (lf 8560081960708442816524) (lf 25840603766799)) (node (lf 101716705222821) (lf 900827140743299136) (lf 9002983993249698086980) (lf 101716705222821)) (node (lf 4228309023) (lf 109962706092076) (lf 4228309023) (lf 4228309023)) (node (lf 2056395) (lf 15838576667) (lf 2056395) (lf 2056395))) (node (node (lf 99516339626131) (lf 3375425) (lf 91269397528596) (lf 99516339626131)) (node (lf 91277957943850287122169894) (lf 7822122127965194256400) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259987013) (lf 116561118134336) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 972878684984377400) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 4630585349) (lf 17114718443) (lf 6493920521460625080328) (lf 4630585349)) (node (lf 237595) (lf 3383707) (lf 127555697705016) (lf 237595)) (node (lf 93091568025198314593337380) (lf 117657945423896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 747682759690207244) (lf 5839167571) (lf 5839167571))) (node (node (lf 110512261177481) (lf 114852565098911132447113276) (lf 8560262102494514708488) (lf 110512261177481)) (node (lf 30239724216359) (lf 13087522846) (lf 8707836071577133973542) (lf 30239724216359)) (node (lf 106115288703145) (lf 7379472340983537303592) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798001593970114710) (lf 1130531059751780372) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 11745353871) (lf 3391773) (lf 8781623033578455236620) (lf 11745353871)) (node (lf 1400875) (lf 1144024264971190339) (lf 9003074085033454960744) (lf 1400875)) (node (lf 11806208975238779568176) (lf 8264961095818015064110) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101304989) (lf 1130512369127571492) (lf 15101304989) (lf 15101304989))) (node (node (lf 7822230218758660702340) (lf 3408201) (lf 9002803822876323872788) (lf 7822230218758660702340)) (node (lf 131404458746023) (lf 6641602564839673528336) (lf 131404458746023) (lf 131404458746023)) (node (lf 14564270279) (lf 13422788680) (lf 14564270279) (lf 14564270279)) (node (lf 16443613413) (lf 1130533261996294212) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 13221798021) (lf 1990771) (lf 107761266884616) (lf 13221798021)) (node (lf 990878240020267148) (lf 954842291477438480) (lf 134153707094086) (lf 990878240020267148)) (node (lf 1499191) (lf 95667980976156) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 1130534357749841932) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 7453250302387237781643) (lf 1024097) (lf 8559928838321111941132) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 783720904101576748) (lf 8707746005082144538672) (lf 8486322024707295297670)) (node (lf 1548443) (lf 100066832859176) (lf 1548443) (lf 1548443)) (node (lf 119311441764553) (lf 1130504671606538262) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 9731956873) (lf 3326245) (lf 108861181181966) (lf 9731956873)) (node (lf 90673421238059478307651620) (lf 14362001475) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728707) (lf 11677958190) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 972868789379727398) (lf 1827031) (lf 1827031))) (node (node (lf 87421443301511) (lf 3424599) (lf 108861718052886) (lf 87421443301511)) (node (lf 35737416622097) (lf 7379517363785671557136) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560262138234951729288) (lf 139652339056726) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798631) (lf 1130537660177088582) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 13355786375) (lf 134705544077493) (lf 6494001586253917896712) (lf 13355786375)) (node (lf 303139) (lf 10939990040) (lf 6494001601647080685604) (lf 303139)) (node (lf 105015777091735) (lf 117658213859356) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 1130500273023090702) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 112710479126669) (lf 3482023) (lf 130851279847436) (lf 112710479126669)) (node (lf 57728185999397) (lf 11678277678) (lf 9003074054247129382960) (lf 57728185999397)) (node (lf 4094074925) (lf 7084333445201925619756) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 11007123492) (lf 778315) (lf 778315))) (node (node (lf 1220629) (lf 3424565) (lf 8707691943194918322190) (lf 1220629)) (node (lf 130303739076749) (lf 17046683715) (lf 130303739076749) (lf 130303739076749)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 843811) (lf 891809493645049904) (lf 843811) (lf 843811))) (node (node (lf 1253401) (lf 3195235) (lf 96768029491236) (lf 1253401)) (node (lf 106114751783081) (lf 1143993478646038544) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832738501) (lf 738675560167014408) (lf 14832738501) (lf 14832738501)) (node (lf 128108608430249) (lf 1130537662458789992) (lf 128108608430249) (lf 128108608430249)))))) (node (node (node (node (node (lf 90119) (lf 1049465172316979368) (lf 1099008061853302892) (lf 90119)) (node (lf 48929945346057) (lf 3260777) (lf 127554355527716) (lf 48929945346057)) (node (lf 7084346957107568115856) (lf 9371648634557661675544) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130305886822541) (lf 792718755695558664) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 13355901063) (lf 1103514964915290292) (lf 8707610875103090622472) (lf 13355901063)) (node (lf 1368227) (lf 711654507528044572) (lf 6789194542823244169252) (lf 1368227)) (node (lf 135801968418967) (lf 139648446742556) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 1130512367651176462) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 6346382602072256233604) (lf 3260681) (lf 7969732107153134878732) (lf 6346382602072256233604)) (node (lf 57728185999369) (lf 12080930868) (lf 9002902921859335503928) (lf 57728185999369)) (node (lf 8389107741) (lf 7527082324569524437036) (lf 8389107741) (lf 8389107741)) (node (lf 1810643) (lf 16845766704) (lf 1810643) (lf 1810643))) (node (node (lf 46731190542357) (lf 3506487) (lf 8707836058382994440206) (lf 46731190542357)) (node (lf 8707709974640019669132) (lf 5756068777307456864272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 98531217821732469624815622) (lf 116560447045686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 1130531061630828592) (lf 1876163) (lf 1876163)))) (node (node (node (lf 1597575) (lf 130307900154029) (lf 6493893499862860808200) (lf 1597575)) (node (lf 101715094446217) (lf 3277175) (lf 107763951239216) (lf 101715094446217)) (node (lf 29140480991253) (lf 7379508360984463310872) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071978770662473870) (lf 1130534357481406472) (lf 1071978770662473870) (lf 1071978770662473870))) (node (node (lf 79791760605869320014209028) (lf 9372058511608756486326) (lf 7969876220142187741192) (lf 79791760605869320014209028)) (node (lf 125906229469349) (lf 85770229014556) (lf 9003056033251550101540) (lf 125906229469349)) (node (lf 35737953542169) (lf 918821193724297246) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415255) (lf 1130494775867523092) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 9731956875) (lf 3195157) (lf 8707691942095406694412) (lf 9731956875)) (node (lf 128104447385737) (lf 107215269625920) (lf 8707836089169320017990) (lf 128104447385737)) (node (lf 12953575599) (lf 117659287601196) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 16375832692) (lf 6510321741) (lf 6510321741))) (node (node (lf 117108525703317) (lf 3227973) (lf 118757188632596) (lf 117108525703317)) (node (lf 97318524510351) (lf 86871082516496) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745221) (lf 9371954901322555981888) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 1071957876786708536) (lf 7047258149) (lf 7047258149)))) (node (node (node (lf 4630683653) (lf 7449976937) (lf 8781316786604770230280) (lf 4630683653)) (node (lf 1269907) (lf 702640711203520528) (lf 108864805060676) (lf 1269907)) (node (lf 103916265447573) (lf 139648178307096) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 882790748511567884) (lf 14430134419) (lf 14430134419))) (node (node (lf 7379454317793297612932) (lf 1148555360443678942) (lf 8707908112678497615880) (lf 7379454317793297612932)) (node (lf 88859811120682653817520134) (lf 783718705078321192) (lf 9003074048749571244070) (lf 88859811120682653817520134)) (node (lf 833265998702641304) (lf 6715398561528040243240) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287348761) (lf 1098963531162615828) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 26939175854089) (lf 3359007) (lf 9076897039547911536652) (lf 26939175854089)) (node (lf 11745452171) (lf 13691805772) (lf 11745452171) (lf 11745452171)) (node (lf 106115624304824) (lf 109962840309806) (lf 106115624304824) (lf 106115624304824)) (node (lf 1826911) (lf 1071946881670430756) (lf 1826911) (lf 1826911))) (node (node (lf 47830836387863) (lf 3440973) (lf 7969885233938512265236) (lf 47830836387863)) (node (lf 8781505959783715651726) (lf 94567664025616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595147913) (lf 123158993305676) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 1107993270875504708) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 2617319431) (lf 16443662547) (lf 130851011411976) (lf 2617319431)) (node (lf 10551816850382935736334) (lf 1143993478645571600) (lf 134154915053656) (lf 10551816850382935736334)) (node (lf 30239992635415) (lf 100066027552796) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237829) (lf 698139315632504846) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 42334217805837) (lf 3187075) (lf 8707529812508821061644) (lf 42334217805837)) (node (lf 57727112241189) (lf 918828892922937388) (lf 8560181059691454447664) (lf 57727112241189)) (node (lf 2056383) (lf 109962437656616) (lf 2056383) (lf 2056383)) (node (lf 123709622493385) (lf 972862741730230294) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 11879456905) (lf 3309863) (lf 134149948997646) (lf 11879456905)) (node (lf 97318390292645) (lf 15033720928) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681079912863791333380) (lf 7822320306140008218676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587295) (lf 1130533259983028262) (lf 17114587295) (lf 17114587295))) (node (node (lf 100615985488019) (lf 3342681) (lf 135249997512726) (lf 100615985488019)) (node (lf 3288703017) (lf 7896107262643771342864) (lf 3288703017) (lf 3288703017)) (node (lf 42336231399437) (lf 107762542403652) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 1130533263338471512) (lf 15638257831) (lf 15638257831))))) (node (node (node (node (lf 155659) (lf 7449976939) (lf 1108016360619688046) (lf 155659)) (node (lf 48932092846101) (lf 3285391) (lf 135250937036836) (lf 48932092846101)) (node (lf 864788446912512144) (lf 6641584554839210524696) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1663119) (lf 1130504670667014152) (lf 1663119) (lf 1663119))) (node (node (lf 13745036271623) (lf 13798700558169410289718) (lf 7305703361494888349704) (lf 13745036271623)) (node (lf 29140078370853) (lf 878296495806578716) (lf 9002803831672416895012) (lf 29140078370853)) (node (lf 9076653869361651925158) (lf 8264898036627138740254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1130531059349127182) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 7527046286980775231620) (lf 3244301) (lf 7231871351402665394188) (lf 7527046286980775231620)) (node (lf 128104447402149) (lf 1144013269854871604) (lf 9003074058645175894072) (lf 128104447402149)) (node (lf 12685058221) (lf 819749698503360556) (lf 12685058221) (lf 12685058221)) (node (lf 1827027) (lf 16845930564) (lf 1827027) (lf 1827027))) (node (node (lf 83418980732527781374738436) (lf 3359035) (lf 8781695092272004923406) (lf 83418980732527781374738436)) (node (lf 61026184060967) (lf 6641512492847125954576) (lf 61026184060967) (lf 61026184060967)) (node (lf 127008023060679) (lf 123157516910646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 1130534360165761072) (lf 1892547) (lf 1892547)))) (node (node (node (lf 1335443) (lf 1067481769849749676) (lf 8707502788712033533960) (lf 1335443)) (node (lf 828746454143238280) (lf 3375485) (lf 129754184122416) (lf 828746454143238280)) (node (lf 31339638464533) (lf 105563317338136) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843401) (lf 1130538755527983112) (lf 1843401) (lf 1843401))) (node (node (lf 92919001325703) (lf 1007723) (lf 9002893888271801679880) (lf 92919001325703)) (node (lf 125906229436549) (lf 819741998096760862) (lf 8560081975002093977638) (lf 125906229436549)) (node (lf 11511056563710617518104) (lf 123155906297886) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 135804653068487) (lf 882790749048438804) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 11745239183) (lf 3211543) (lf 8707745985290935238668) (lf 11745239183)) (node (lf 128105521160329) (lf 954873085252239432) (lf 9076843028238220197958) (lf 128105521160329)) (node (lf 12819292319) (lf 9371954890327439704108) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 16509788278) (lf 8389369941) (lf 8389369941))) (node (node (lf 99516339626117) (lf 3162439) (lf 134150351650836) (lf 99516339626117)) (node (lf 131403519221927) (lf 7084306408210998558736) (lf 131403519221927) (lf 131403519221927)) (node (lf 12101532535098123534404) (lf 112163608428616) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7852564549) (lf 891820488761327684) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 11074084997) (lf 7449944113) (lf 7305586267904576503816) (lf 11074084997)) (node (lf 10478164980977407000588) (lf 774708755769425936) (lf 130855037943876) (lf 10478164980977407000588)) (node (lf 134702322458773) (lf 6346436651858344083484) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 972862741059141644) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 1006739467) (lf 9408965512754617893054) (lf 8781713103371979554824) (lf 1006739467)) (node (lf 100616656707719) (lf 900827139132686376) (lf 8560118009296671146032) (lf 100616656707719)) (node (lf 516147) (lf 95668786282536) (lf 516147) (lf 516147)) (node (lf 48933972287513) (lf 10403102742) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 1225005488064806924) (lf 3490079) (lf 7231799294908138962958) (lf 1225005488064806924)) (node (lf 59926403964965) (lf 1144026463994478659) (lf 59926403964965) (lf 59926403964965)) (node (lf 565315) (lf 116559910174766) (lf 565315) (lf 565315)) (node (lf 8523604055) (lf 1130500274633703462) (lf 8523604055) (lf 8523604055))) (node (node (lf 47830836371463) (lf 3375445) (lf 8707908119275567382548) (lf 47830836371463)) (node (lf 26941189365801) (lf 7527055287578597376016) (lf 26941189365801) (lf 26941189365801)) (node (lf 128107668906181) (lf 117661971955796) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986815079) (lf 1044943975603830854) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 4764852231) (lf 9224480056519836713138) (lf 6789140484234552836104) (lf 4764852231)) (node (lf 105014031999119) (lf 810731500307120152) (lf 134155988795496) (lf 105014031999119)) (node (lf 93696104730989123407855638) (lf 7822320292945868685340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 10403037198) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 95117487743115) (lf 3260675) (lf 96766418878476) (lf 95117487743115)) (node (lf 31338833174537) (lf 11544059948) (lf 8707836077074692112432) (lf 31338833174537)) (node (lf 1400987) (lf 918826691282436136) (lf 1400987) (lf 1400987)) (node (lf 8265118743802991411352) (lf 1130533258909286422) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 82814444134824463330082835) (lf 3457325) (lf 8560036925811680657422) (lf 82814444134824463330082835)) (node (lf 103915728511141) (lf 123158389555296) (lf 103915728511141) (lf 103915728511141)) (node (lf 125907840344261) (lf 112162266251316) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321433) (lf 1130537658029604902) (lf 15101321433) (lf 15101321433))) (node (node (lf 118209782210711) (lf 3318163) (lf 6789194535126662774806) (lf 118209782210711)) (node (lf 35737416572945) (lf 918813497142902800) (lf 35737416572945) (lf 35737416572945)) (node (lf 12249052438445024641036) (lf 1130481580922486792) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577781959) (lf 1130537661385048152) (lf 16577781959) (lf 16577781959))))) (node (node (node (node (lf 1106053) (lf 16040943787) (lf 6493884492663606050824) (lf 1106053)) (node (lf 10330573028832560988168) (lf 3539315) (lf 108862791794726) (lf 10330573028832560988168)) (node (lf 12148170899) (lf 7822194189957278826520) (lf 12148170899) (lf 12148170899)) (node (lf 1958111) (lf 1130512367248523272) (lf 1958111) (lf 1958111))) (node (node (lf 40133852274697) (lf 140204310323383) (lf 8781442887394336833544) (lf 40133852274697)) (node (lf 88255274414894044227608610) (lf 918820090991370268) (lf 8560118002699601379364) (lf 88255274414894044227608610)) (node (lf 9076653868811560468630) (lf 8264925058224903012382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 1098963530759962638) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 25839664226315) (lf 3244303) (lf 6789194529629104635916) (lf 25839664226315)) (node (lf 101716168335497) (lf 12215148598) (lf 9002902928456405270596) (lf 101716168335497)) (node (lf 4362592303) (lf 7527172396562072010796) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 16846094424) (lf 1728715) (lf 1728715))) (node (node (lf 86321931657363) (lf 3506491) (lf 9076897040647423164430) (lf 86321931657363)) (node (lf 61027123585063) (lf 9371630615761105649680) (lf 61027123585063) (lf 61027123585063)) (node (lf 8486466154191170060422) (lf 139650191573046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 1130511270958104632) (lf 1925283) (lf 1925283)))) (node (node (node (lf 872488965) (lf 1957999) (lf 81372987424776) (lf 872488965)) (node (lf 972878684850667656) (lf 3473789) (lf 107764488110136) (lf 972878684850667656)) (node (lf 64325524299813) (lf 112160387203096) (lf 64325524299813) (lf 64325524299813)) (node (lf 13758963857) (lf 698140415009931276) (lf 13758963857) (lf 13758963857))) (node (node (lf 110511187370117) (lf 8389566573) (lf 8781541966586139164680) (lf 110511187370117)) (node (lf 8412526037914533249156) (lf 963857187447791646) (lf 8560118003799113007142) (lf 8412526037914533249156)) (node (lf 106115288719529) (lf 139648580960286) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061571222) (lf 972862741596012564) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 96217938911367) (lf 3424537) (lf 8707754992490189996044) (lf 96217938911367)) (node (lf 8560118005452542083208) (lf 13422362691) (lf 8781713147352444665944) (lf 8560118005452542083208)) (node (lf 17114325151) (lf 98967723868206) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 828752501791981604) (lf 8389369885) (lf 8389369885))) (node (node (lf 6641530511650192507012) (lf 3293511) (lf 8560027921910960783380) (lf 6641530511650192507012)) (node (lf 131403384971431) (lf 92368640737296) (lf 131403384971431) (lf 131403384971431)) (node (lf 119310502125765) (lf 9371900862525073948744) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443580645) (lf 1044942876092203076) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 13221601413) (lf 892977) (lf 91268592222216) (lf 13221601413)) (node (lf 103914386137229) (lf 900809545336029200) (lf 127556637229126) (lf 103914386137229)) (node (lf 9002839869819446395028) (lf 7527046286976412385308) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 1062934733606715404) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 13624254603) (lf 1040481) (lf 78074720927756) (lf 13624254603)) (node (lf 8486322024707362447522) (lf 11275624488) (lf 7305793455477668479024) (lf 8486322024707362447522)) (node (lf 1564861) (lf 7379517376979811090472) (lf 1564861) (lf 1564861)) (node (lf 12691760790363645214744) (lf 1130494776001740822) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 97316511015053) (lf 3227941) (lf 96766553096206) (lf 97316511015053)) (node (lf 59927477723173) (lf 14228676692) (lf 59927477723173) (lf 59927477723173)) (node (lf 1614019) (lf 123156980039726) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 1130511269750145062) (lf 1843423) (lf 1843423))) (node (node (lf 87421443301523) (lf 3539285) (lf 96767089967126) (lf 87421443301523)) (node (lf 35737416622121) (lf 7527082309176361648144) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564270217) (lf 139652204838996) (lf 14564270217) (lf 14564270217)) (node (lf 7449927751) (lf 1071965573368102982) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 9597689991) (lf 68727329169461) (lf 8707601867903835865096) (lf 9597689991)) (node (lf 999903581552459926) (lf 918817891968114712) (lf 134156391448686) (lf 999903581552459926)) (node (lf 101717107957911) (lf 918820094212669468) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 747682759824424974) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 112711552835723) (lf 3326211) (lf 118756651761676) (lf 112711552835723)) (node (lf 26940786647049) (lf 810743601377476654) (lf 8707908134668730171440) (lf 26940786647049)) (node (lf 1548349) (lf 1008898683830009896) (lf 1548349) (lf 1548349)) (node (lf 1008925627771322520) (lf 1130537656955863062) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 12013723795) (lf 3440943) (lf 8707655914397899292686) (lf 12013723795)) (node (lf 130304007577741) (lf 1015875) (lf 130304007577741) (lf 130304007577741)) (node (lf 8412634141899923931268) (lf 123157382692916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827427) (lf 1130504673351368752) (lf 827427) (lf 827427))) (node (node (lf 7896026202252887867526) (lf 3473761) (lf 9002803823975835500566) (lf 7896026202252887867526)) (node (lf 97318524526761) (lf 1008885489690476560) (lf 97318524526761) (lf 97318524526761)) (node (lf 13758980293) (lf 1130485978969063432) (lf 13758980293) (lf 13758980293)) (node (lf 1908841) (lf 1071984265065775208) (lf 1908841) (lf 1908841))))) (node (node (node (node (lf 1597573) (lf 8389501005) (lf 5534662808028219293704) (lf 1597573)) (node (lf 119307280507029) (lf 3277173) (lf 130853024677926) (lf 119307280507029)) (node (lf 8929043885775664726162) (lf 7822203197156533583896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 13624729743) (lf 1130531058946473992) (lf 13624729743) (lf 13624729743))) (node (node (lf 79791760533807327459983364) (lf 1144050111280365750) (lf 8560117987306438590472) (lf 79791760533807327459983364)) (node (lf 99517413531813) (lf 963856087936163868) (lf 8707755005684329529380) (lf 99517413531813)) (node (lf 31339772813337) (lf 100066161770526) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881991) (lf 10403086356) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 81604190059559036492267526) (lf 3457297) (lf 8707655913298387664908) (lf 81604190059559036492267526)) (node (lf 97318121808009) (lf 1008911880586788928) (lf 8707908145663846449220) (lf 97318121808009)) (node (lf 4228243487) (lf 7822338316140471222316) (lf 4228243487) (lf 4228243487)) (node (lf 1663131) (lf 15838961772) (lf 1663131) (lf 1663131))) (node (node (lf 117108525670547) (lf 3408193) (lf 96766955749396) (lf 117108525670547)) (node (lf 91277957880799342247591950) (lf 85771570872336) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 40136939708425) (lf 117660629778496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 1130522266074546232) (lf 1876069) (lf 1876069)))) (node (node (node (lf 1409392645) (lf 17114718439) (lf 6789068426640514777096) (lf 1409392645)) (node (lf 253979) (lf 3506559) (lf 129754720993336) (lf 253979)) (node (lf 101716973740197) (lf 123155503644696) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1130494775330652172) (lf 14430150867) (lf 14430150867))) (node (node (lf 110512261243017) (lf 2089087) (lf 8707836055084459556872) (lf 110512261243017)) (node (lf 56628540203047) (lf 86869740642334) (lf 8781623047872106397734) (lf 56628540203047)) (node (lf 106115288703129) (lf 7527046293573482151976) (lf 106115288703129) (lf 106115288703129)) (node (lf 1777753) (lf 1062934734143586324) (lf 1777753) (lf 1777753))) (node (node (lf 6420178585566483398790) (lf 3440925) (lf 8707908114877520871436) (lf 6420178585566483398790)) (node (lf 3154485291) (lf 1144024269602144328) (lf 9003083092232709718120) (lf 3154485291)) (node (lf 106115691389105) (lf 100067235512366) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832804045) (lf 972867689868099620) (lf 14832804045) (lf 14832804045))) (node (node (lf 7822230220957683957892) (lf 3424585) (lf 7231952420594004721684) (lf 7822230220957683957892)) (node (lf 131403384938639) (lf 7084324422609508073488) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638012103) (lf 139651399532616) (lf 15638012103) (lf 15638012103)) (node (lf 15906676933) (lf 1071964473856475204) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 7231862348606289805445) (lf 7986913395) (lf 108860778528776) (lf 7231862348606289805445)) (node (lf 990895282651873428) (lf 10939924496) (lf 135253218738246) (lf 990895282651873428)) (node (lf 31339772796967) (lf 7379508363183486566428) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530389) (lf 1098963530625744908) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 1155085) (lf 1024065) (lf 81373255860236) (lf 1155085)) (node (lf 1384489) (lf 878297596391964716) (lf 8781532981377116962864) (lf 1384489)) (node (lf 2056381) (lf 7379562412976084877352) (lf 2056381) (lf 2056381)) (node (lf 119311441764505) (lf 882790749182656534) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 11879456911) (lf 3162407) (lf 118756785979406) (lf 11879456911)) (node (lf 90673421184014633310388236) (lf 14362894422) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1613893) (lf 139649654702126) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 1130522264866586662) (lf 17114587351) (lf 17114587351))) (node (node (lf 100615985504407) (lf 3539287) (lf 118757322850326) (lf 100615985504407)) (node (lf 4362477615) (lf 100065222246416) (lf 4362477615) (lf 4362477615)) (node (lf 1679563) (lf 15033401440) (lf 1679563) (lf 1679563)) (node (lf 6912794663) (lf 1107994370387132486) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 10134610055) (lf 134706416615636) (lf 6789149491433807593480) (lf 10134610055)) (node (lf 319523) (lf 10201096216) (lf 6789149506826970382372) (lf 319523)) (node (lf 101717107859607) (lf 963856090486456348) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 828747553117241358) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 95118293049477) (lf 3514795) (lf 134149814779916) (lf 95118293049477)) (node (lf 57727112224777) (lf 13087653934) (lf 8707746009480191049784) (lf 57727112224777)) (node (lf 4094074909) (lf 7379481350381815316524) (lf 4094074909) (lf 4094074909)) (node (lf 1007711) (lf 16845668388) (lf 1007711) (lf 1007711))) (node (node (lf 15944596496403) (lf 3359031) (lf 8707745986390446866446) (lf 15944596496403)) (node (lf 6936768500368374268044) (lf 17047249022) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 47833655336967) (lf 7896107283534492270646) (lf 47833655336967) (lf 47833655336967)) (node (lf 106994141370981130044981282) (lf 1130512369932877872) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13745439023113) (lf 3309923) (lf 101166076067876) (lf 13745439023113)) (node (lf 106114751783057) (lf 6346382606463792283672) (lf 106114751783057) (lf 106114751783057)) (node (lf 15906480325) (lf 1130493675550572552) (lf 15906480325) (lf 15906480325)) (node (lf 128108474212521) (lf 1108013062084804712) (lf 128108474212521) (lf 128108474212521)))))))
set_option maxRecDepth 524288 in
private def p40256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x503ea07941124360b84903541185f20bb48fd540fa3fa48b41739210a80b118c66b53f784fa0a629fac07901854fbe3f08800a773243c4ab538d885e1e9c022829a9bc31e942d387fa9b4f09fc0388461058a3696256895f14562622621c34101b204fa4c6c171037104463b385371199043608680190221077e29781de92bb22c43af889911951bee11f851d038a09a213bc24504ed17d63ac88fa8be317c437d85f491f722c429588cc8d271a4c47d894a926f23446f0454d9882234462141c18382369c4688da48383236446f8de2837706ec00d81c08a970a1402787c508960c8c15b40cb8a9a135c2a540c98196005c064490780f20322475c05b0ae923a600a88eb11d117e606b85f9021523c61fc938c895f28a449b44898f7215ca242c7bb061e2012049c28708fe0c6416d409193ca241a005c06500ce01a403181410126023c0488149277225748ae91dd2452485c03083ad2816495c143898d0f9623c416a847f0912121491c8f131e22002c000840f081614e41a5850b095e13d44c5836711d6480c4aa93db8f4e0a62478c0612816495c005800106120c4490192390f4e23c24c6c0612816495c143800b00024f6c16c82dd24720c24245920324be1e9c3e788f18ff6281450388eb11e225544c68299095e0d2c29c840c92bb0194031895d0c2a452a9edc28727dd4f4e2ac93da92bb257403186152733184c8b2495d8122023c049806700c601849fa895d27ee4e64a05861522c14e6614387f3075a45842df831527a650124aed3f50122023c049806700c64e649fb855900c21fcc9d9861512ba165c0f28c34a7334fd49dc8091011e024c033806327324fda9f7c31108fe0b6a9ccc3ad0fe60a1c2ac806112ba165c9cc93d3a7de0b6a9ccc2cb1b01257614385bd0b6a457c8ad895d27324f4c8a985eb22920c248b1805906e61f0415a540d8cde1bc2338c5bf1011198633086710e41502e14387e7062a0b62a04c48b27b9501e3db8802a7ab219424188a2801b003400093d4a80b15642df87e50b2d500e20a848ea803016c0de53ffa7c2262a9feca2b14054fee9a28c7501ca316a9fcc17103ed4fbe0f28c10919f22c446753cb941e26329dcc14900ca019c031806108ba4f2c9dc914b23aa475c1d693b2a79711740a480910126019c034806300c2002c000915d2452485c1d6828705ba0b543c0878b0f961fb43f3830924b6495c90187a712ba1fec9e58a0511d6255414c834b06b24fbc92c53b980ce018c9dc93f78c2a45529e8c5fd0e414ee6030845d27660a1c3f982db0ab20524033806900c64fdc9e885b50b2e1d7435593b90c161854309831507ee39cc737916522c21c842fe884722c61efc41a53f788ba018414387f305b64ecc048809300c64fd41d783ad062a0c248b2916112ba454a9fac14900d2018c9dc53ed8aae4fb29f9c557050a017401953f18c7e1c829f7c5ff105d4fb62bd86290af14f9e32686d68c0b1efc3028572a73b1cfc3904a21a7ce1fea004c00900024e72493ca2d124d23d647a8a20a7d7182c30886ab0e414fa674a8e930e414f9e9f08a04a7cb1f1c02e8576a7c727bc4d5539d83264e7436b53e1945a25529efc6830dad4f7643288a2a7b71a942de8596a7b3194461853d782e2016422781bc92bb1f343d2800b00024e643fd80e514160a6447cc8f912b924ae47c892a81bb092406e53d38ca24f4a1d2c3ab074a13d29e9c00d00021e943e693d2a7ab1e949e9c7fb272e15a24f2ca0f13c94f0e30a8613078d251e9e18946a7a3456c91383ad24294f3e45882dd0fda1fc446753cd8fe20b6a9e5d247276648529e4c28705b94f1e0b881f0a69b1cf49a653c58a26097a9e1ca3d13e14f060d8819f00654efe0cd81ab00654ef630a8f7c84bf1d0412f53bb8e7e19e29dcd1570c2a48a29dbc765048a04f413c53a584864e929dac8b10ec6210c46653b3850e1fcc16e53b18a1a15224d3c9a7121f289448753998f9a4e629d7cc47098633ea9d1c24327454eb64d48929941e24a29d5c86510fd4e769ce8926a75328b44d253a78fe60b6a4ecca3d13b1277649e89f292db28cc4b648fb91f627729d2c7432747143413053a1935627bc4ad539f8dae26949ceca2d13c54d3e3a1934ea737078411b48c9916223229ccc00d00021e942b387fb272f26945168a04a72b0d041e153938fc620029c8c7b711021e34400480b8f02227a404c8090f02202a51cc8ff14714e3e3f4889e9427025482c48fd91fa284a9c6c50b0a854e2e2618542a71312fc9a95387820209829c2c289051613d29c1c34107094e06173920ea6ff267c49eca3312794df614f850f06fd4dee0bc8276a6f3156c2ae872094af296452b8032a6ef20841b05375882a4dce1a0850f09e94dc611e873704a14dbe28881a526854db6130825d0a2206f29b5c4bb046d4da60d6823883bf09140ef8276a6cf0cac20753658f8615e29b1c95326c328ac4af49fb91ce27ec3bf4979942a25e24b9ca3d12e54d7e0b88032a6bb091413c535b8c7e19ea9acc2a5066d28c65198a30933b26749abca3d128d28fe51f894f93f2253a9aac4bd26a714242a153518a1e0e029a7c243020a4d36289826091ff23fc4a1534b847a03841299349829e4d1e49e8a3312354d169a28d2101c62f1a9a2c0e101ce2fb212fc243034e097a9a1c24304bd) (q (ReplayFast.packedGroup 6 0x8340515589826a00caac3c6890b0d532e13f94caa74f11fc9d355858fa653baac1c149014156063d19488aa071fc4a81557f902220aa505ca0b121555f6a1580a2aaf705b410181d4aad3089cab4551ba86a0272357c6af2a35528e04394a28cbf197c39046238c461c82abcc559010e1ac42cb549b80e2526aabbc73f0cf555d61968804801f003c0915573841610cc51255718bbe1c82ab7c7af0caa21e2512c2ef08c63694a2549139456244a506ca251419526603481ff02da5262a97c2252a5d5266234868d293253caab6c3991a7d55ae1149569809a031aab3c66b0de553c63dc94f0aacb512c42f956392d221e44cd8a22a9e319b4a78498f947a263c26a55058fca5412ab0c16d040619440238192aabf083432986d6a9df09fc17594eeaabb5504a8b555baab2027aaa2c6892a895566485899b1372160e2a88582aa8b15441779544aaaf22dc6de55458fbe5514aaac46129e5554e1149551809a030aaa7c9af1456278436b54e980ea53a4a79554d850e4e9a340c21b018d19f633e87070d0154b603a952caa9701d4a2594e9a9d225a2aa4c8f510f1551e285837e926705b432881d50dae24cc4cd89e68af3155c2bc5545a9a6161aaa1c5852a83048c48b89b2aa7f1d0412e553d8f6e54263f18802934b269451680752a1154ee3ef8075284154e63f3831b2a6f174ca865535808e19440b6856903aa268c496ca2b12591dde3bb87752a67118416355318e2e1acaa8ec55700ae5472a97c6a7090607d2a96d4e729a6512aa95c06929d753ac051544b84fe512aa94c44d0375549e43584f4aa4b1a0c450552382da0752a51c7e50ab2170ca51540b875a502aa90c78f0f2200caa8fc55108d252d4a7994d3a9a626daa8ec6070aed54163dc9504aa371aa439055198d4e07daa6dd4db135d545e3eb8584874f0e9c1b580d90691545610e84c6aa2701a42c2551180d2539aa87c5b9100927f651689fd0efd26ae14382da91eb23d44d5550d8f72201aa85d42b013d54264d89444aa0f09fc033944b8fba512a053c811105d02960528001014d54162dc8800aa07120416d55018a9e00f42b453f9843a4fe2a78c55729e153fe3ef9426a98f531c41554fd927a2522a15d42b134953ee12b81bea9f300f4a6254f784fe1f7423482c6a9e3016ca7854f5862a200aa79c27f0fbe0b1a049c7e7012553c62e78578a9df0e3416254ed936e534c16254eb921653a64cd89b92889539e2a887db0d0e161aa72c22d06520322a71c5370ece09daa70ca090ff5537e23084331b4a5272a6ec017004e1f0c3358578a9b728ac48080a2a9b319b40dc437586ea0da427a54d7a75226c2a10d42112d1535645088a30fd217d2a69c9ef12cd239e47389a2a9a31e4c42254cf8f421fea350c6a10d3b1a7439054cd8ff6504450154cb871e0b12a64c82d298f1e4c43f54c58a9e1ebc3278568a843266c4dc85848d7715642dd94208d731ae438786baa9871b7ca60c63f0d6d52fe43287c30f3952f63288568a9771f0c3359422a6cb155c9b254b980ca075400280a2a96f11a4a4e54b58fb61a342c354b3a91201a4a58ca09295f028c484c9ef121152b61118079018d12563f7807d0b2d124e24984e1092952ae0258155114952a63db8806a71b09f49c6549d84fe5272a53c963122f289448b54a58f321e34a51c6a50b2d528600d801703e1527e00b81f2a93b1f4c03882c6a93709fc0b6820108c20b1ca4cc1d512ca24c6507893088b70cbc2ed80c888af116c26c8456a92f1d742c586b2a74f02249d353b58a6a4ed2a4ac5cb29271ee440041f983f24684106923a83f3082c10891a683eb07e401181f4a9231294255548fa91e524490382fb2479524617f830723fd523e831905b05fa4152a46c28500aa0ac2255cc2909563592444c171036d220e4448785110520d601480f526d920c641a87831061522e2eb877292df28544b754898fa21feaa43c33f074152163e382b8a907122c2418332a903198c390547f90222112a3ec0d3020d51ee4328880a8f321943e1888084f3137426b875b04f151de099803285bb14bc29982dca8eb14b424654738f3600caa38c78128df1e0c4224a0b9336282aa36c7d300ea1feca35c8e714050a6613e804106b20a62a34c1710379519e069813ea8cb1d7439048a581a6042a450c8a10f1a22929bdc24526f61c82a31c28728c31fc416e545f89b6138ca2ec4010a912906520899989aa26844cc49839452260aa2dc38107120d0c08453b78a664edaa2cc89f113a122c35a545789061ad2130c24304c151560698108a8a709241218108a8a326c450dca2d143518863108720a89f0a241a18032a84f01a4a13544da6aa130c0db544b88c60b1aa24c90111cf239c4d78584a88f00943ce54458fbe16162a88584a887154403a8586a883019c03a90b890f71ec414e887b287f256450fca0f143d50f620a84f4a8771374277837ea873016c0dc5437850e1fb43ce5435a6c22402a19c1790d3a192aa18c3170fda01ec16c542f80ee310aa16c0a112ab2554a15ca2d120550a69b08a02a84f15442c280a1284b26bc515890093a728a44e954238aae1744a10c0510af1507e3ce88b310d21c82a0ec5cf1001506e3f08802a83300544a98a2b11c9505e13e93a10539159e2a78566a82b010402490e0a827254ca08ca2b135d) (ReplayFast.packedGroup 6 0x12e42a1436386c625bc491562580de545c1c89540ac4710542285621a9ae545ab0fc6750af558763c5882aac37205c06a8348ac330ba44fc56178a561522b0ac5290a91269e3d580cf00860d5407589a70acd584e29494f4ac231f84b07c7b51005583629884f4ac170ddc205447788ee07da40ac071102958262268676ac0f1ce433c56059406580ea089444a99b1f442c287a5299958063b3935cabff1e943fd4a0f9022283aafec7af0ad1534ea9994d30b0d57ee0e48586abf319b42bc4c8d982233940e38c8cabef0e3416248ed91da048aafac0512be71ee42bb55f1882a114aab9c38d2ae557be3f18806abdb14349a155eb8a5209caaf4c52f04e553a623094e897bb2f740e88be6abcf105c0bd5287863601ec062527da4fa4a5c93f82ed250d23b648b88ecabcb535c2c348e78fa2239aaf1c31300f65552af0d203240a1a248e955df8cea4d92aeec07d29d9576e3b3827aabb3178406e4f3d9e763cf439055d78eca09d2aeac8f312cd574e03c951eaba301b41c687d30589573e3f58596ab9b534ca7955cb80de5682946d28d288956e63df8576ab5705c4a8f40ed81da00caad0d4450fbe0e3494655998eb64d72ac2c45d114d560639e825caae7048ca5382c4a51b26e44b482c4a4fb49f494682e9250149f6178830324f955561d795458fda0b62a9ac7650a6e4d7200ac9290029547e0f981f70a5e53d63b2935ca9df1fcc2cb54ed8fca165aa5fc7bd105552d610195349267080c49954598fe25162a59c3112b4152462d294b290f709f443d536d84864db29a5c503269550763e995aaa7fb1fa4acc53db8fae53b2512c06714494f3e03a9544a70f0a1c9e753778a0a4dda51ec5572b9528ce03b95b8945b1684ac04a2b80c65612514c7e12ae9289e0339572942f019ca77477780e21dda50ac7b529e9283e2ab94be940301d4a8f49ff8aa252d24fcc0752aa927be29c949093db09f49ed49eb8f725072128c23d04a1099e11f826684d708fc13549cb8e864e1a45ec8a911790a5e13e8296853b09f414e429584fa0a5214dc27d0535094e11e825284ab08f412a424d847a0932127c23d049d158e2a785628acb153c2b2456b8a9e15aa136c23f04d909a611f8268859309fc16442c184fe0b022c3c5510b0d0b1613f82c4858709fc16148c39156230a2c4c5510b1126862d393fc92a326844a8494593422512490c9a11241266e4fc89ca91ef266c47b490b9336242a479c9ef11e526de4f789b6922327bc48849c9942a27224e0ca151381247e50a891e937f28a44df497d945225f24c9ca33132523be51988ee938b28cc4e24995947a26520b7ca3d02dd25fe51e897e93d3283c513490d945a2432472ca2b11c9218e50b88628eff28043bf499793fe1dfa381c9ed0e0526564f48702932727ac38144d5932e13524c8c99309a9248e4ca84d491df264426a416f924605ba00ac8ef002923b6476801491cb239400a48f391e6005247bc8f7002953263de94c8aa7f090ca9f551780de545aa52c0872949116e116845aa9e701d4a7944958ab21252a88c5a32a210b7614382dca90b0a14a4242998f5a0a62a19c55d2865511603a9444a82b0114a0a538d85fa4e32475c55711d523c629388f08c0b155c30244898aae12229e9c08727a512163f38484a69b090c9a6417b848e05ea437c8b310dd0d261448348918f22c446348cb9162232a466c8b111990b6614382d885af0a1c16b425b8486096a12ec24304b9098e121826285730a1415c42b7850a0ada159c28505650ad614282b485ab0a1c16a45758aae15d22bdc5570af5165e2ac8596883f0a2c20f464b8aba192a158c285056109d6122827484f7091413d4273848a09ca2bbc5570aed15ce2ab85728917021424555798fde55e2049c08501250e9e14483a6a8170204a05495d8a622572088c8b102214ece04493b2a7cb155c9f255cb8c0215daae4c4e909c6123aae3c0330f1e0b622c0c7d10aa253342c055c58c7e1aca483c31302b6241aae1c1d7006556b62d395acab8308841948906ab7f1d040de55bd862e4e9a163c7d304fe4f3416355bb80f60a1c18983ad05b10e262f1872087070e0c26d8388ab730ca40ad80c0a97b169ca5e55b782b65392a8ec0cf02454ff602394bc8b8b17142ac86a30929257e3e8895f27fa5222a18c7bf2a394dd620793730821250e2078411077b14b49ba43b7928613544fc899685b70c5c03d828728621fb41db83bd05b556d621081bcab6701ec18b950292d3266c4b4481585e220524d7c7070d65257e13f855112be26bc163858708ba1a0c0fb42db85b611d623a84f4ab6301442e894aca8431f44a1055af8fa251aaad6c0471bc24e5ca5e54df85e2537aad5c2f128964f36a1487fa89170a1c24593ccab5323a44d855a78e2e1af2ad2c38b0245568e14384810fe20b5aad0c28705b60b6423a83a4906b1d0c41a5503850e540a4e8ca3313a1567e2108192a97b153c3d294bcab3b0c449d34a0b80ce1fec505958aa6ff4dfc29e55878aa2561aacdc1750e415666a68889ca90319cca40559784fe0e6416245698a9e15a2acac7a30ff554ce13f82c6902b09fc3e99532874f20541d35593875e5182a76c27f2a2e0e64a7655918fa25122ac7c143014151860428287091651829d5c7bd275556363e88584a74f0a1c9d3558b8072))) (q (ReplayFast.packedGroup 6 0xad251dc5032ec621dc4a28a3b2f5d53463c694d0af8705d4be0c8690c955efe23f8085278d28fe4358172918714242a3426d83a2230c51f826c92d7263c4b5835caf775eec1d057bd8ec623eabddc94f12f55ee6284974caeb71ce4bad57b785960f0abdac50d0a8d5ece4b983a081fb03f49d257b1867e0f541b057af904a1ccc45e57ad93a6196a093c5e3024d5eae1699474ac4f1494b1357a9896e150a077c0f901dd5e9e1a083fb025e210c29a83c6af4b1f9c40040ef81de00ca093c12701b95e8e3df8578af431cf4bc2579d8e7a5e72bcfc81f0bd95e769a6934300a603cc0cb8032af3708ac3b957999306252abcbc7c30aed5e563f682d6af271cf49a149d7928a275abc8c38506fe1f0415b578f834a1152bc6c29f08a55dbe28583f92edd5e2e31f86b488db0af423657898eaa1b8c3b95787835a1152bc2c7570ee55e0e4bc8984af031134441577f8eb6077a491c413057a248c4bc839c948322ac446841314815d7e299975eaefb0614128577b88b25de62748380aeef150cbbac4e307015dce37e85f2836706cc9a14a419482230abb8c3ff2edf149c2a4576d8e7a57b2bb5c413131d5d6e3aa975aaed35d642f857678e0617b2bb2d7590bdd5d8e27e872d01ce5d860c68254aebf04acacc575d89861014065575b8db61dcabacc9c912815d5e3e282b2926b24f449a53538a4a12c49a9575580b20ac2ba9c4b710115d4639e93a2ae9f1cf4130574d8a4a12e42a3574b81ca04741e9974984d65d1e0a791eb923e2532827d1eb209e01d4039904aa09f47ac8408071209d47ae032806700d247aaba2c0670b461f7c05194250b0d5d0e3d99688ae831eecb9fc04f056957762e395dcaa1f1ee4a87573dad7e10c49ff573b8f6e1ee4990573980c6051c04e573784165a1c4aa80a4a6bf01fc9af57358fbe0b12b99d689029250b2b98c909014905ce0b9841eae5f205c27a572d810258aab95c03b029250b4b7a57298ec209dab93c2110017028c00580a4ae4b0e844bc8922ae471d644655721807a0844abed57d29895c7e3dd8802ae3b00e4ac5942b297957f632a95fca9a71a0c22e94d2ae371f1c2e48a3caa8b0204aa2571992122824b8bc7d30ff55c56210829aa9f71f4c6f040ed80a653ec0df938501d95c4e62288d1188d0e4e3d3803b0fa6018c481890127c24d844f6829b145658cca99841309fa0e4c1ca898f12d60d82b88c0390b525992b87c42f05295b8e3e396e2ae1b0bdc3d88439013a5c2e4aa829aad930164b6455b58f6656d2b84c76126b95c1e2cc8800a9f7014ca7d57058f8e0174b2d5703810a11fc4d5570180b21f1422782b6adff276c34756fd80ae15d2afcc5b72bf15bee0a39426adf31e8cb7bc03904165242b7ac7a72d115bce3e3805d0af55bc601b9426902f205c1a456ef807a028ab76c7cd0ff55ae61d696b8ab1f00dc031958eadd705c422481bcadd30c2c9d356e78d4a16dca7756e5863a112c15b56e380ba15e2b70c6110e415b7e2fb85fd0d3d5b76305869f8d3e1a64390563dac7a0a6aa70c90929c15b6e1cc9632adb316d451e56d783fe028ab6ac66d11d55b4e333865d0c1e186439056d18f72172c51e56cf80ba5972aefc05b2bbd28f602b8a3cad9b00f4a13470393921c0ab65c7b12d115976187965c8c471ee4b4c461f8c3e188aa65c7d929955b2619287bb2d8f112415b56c58fb2285ab5fc4312d7d5b0e3db8800ad831ecc2b356ab8fb200dc0a196aaad7f1ec414d56bd8b962012b5dc41509215ae60af840aad6f166440453ffa7fe12b2b5ad449014558f6b1e8192ad671944b2f56b18fb20b12b57d60312015ab64948964900f1ee42e78806ad570e6405096a9a86a0b12b53c16508215a962ea88088b871f942e18806ad47033c1cc8122ad431f9c403569f810a5972b4ed69b29661e0415b82b5087e0d9c1d284f508f60b52b4dc36f088a0ac2b4cc5b90aed5a5e3f982d8ad2b0d9c27a5367876214fc9b35693806e050cb48c0632a2e509404f4379888a0de2b47c07b018d5a3611193f4ad1701b4b40568980820d449fb5687808e10bc14d56858d061622b41c07108c254cab40c0cf028a55cab3fc59d00e65332b3ec7c5056d5906b208a04acf710542968490acf31c1435b56778fca201ab3ac1db02f559ce176838d199559c603c8221018d59be193804f00f65972b36c7bb0569519631f9464acd701243d99665085e59a64d688f90535599e03a87df299559963288568acc70a6cb30d60312a50de61bc82b0acbf1ecc9fb93a10ad159763f387bb2cb726ac16c82b7077a0ad25d2c7c7056d2e465f38b91038e2e92b2cc50b0a86595e2718384acab01442e680c4aca71f1c15a565186e20ad2b27c2032c9b561c344954eab5305b4067803f2b51592e03c8221018156a62a895a92b0d592602782b094434e343d38a20ac8f011c2a7816d002a5582b22c8f713721622b21c07b06260302b20d3e1053558fe3b28276ac7b24a44ac563b80a2174c0624cd98932124c2308cd8ac7306942888743268558de3d387faac6b1f4caff55b5809215a414d864d2b6958ce3e982f3058958c6477898108dd58be03382f32b1558b63ef8075071e4a32b15c3bf0fda4f22aa2c3bf2a891926324886b02f519a6334865eab0f01ccac354098fe25022b14c85f298a223c4f489a8ac4f) (q (ReplayFast.packedGroup 6 0x137427783850e2a1c6c79b80932a063b4c7a596a51e7e1adc3458d269fa7195421c8d089f13013c77e4f659eca01740288dfc9ecb38440278f389e8b11fca504e91848e09140fe820b03fe3cdc769847f03e1395e1058211040a3a8c79f8ed300b6528c79c859f1e75388603394ca95f71a0c22e806503fe548a578c249048a401a56fc84b1e452b763f382d895231a8c2484a8f89ba13bc1c2824704922a3c56e828527e6603c710803315be2a441aa980a95231c3438f860909de090c2728e5720062bc41e18f65071e2bec0738a9095e30c3c4278ff295bf3c7c26e84ef070a1c3438f8249048e2b749f98609050a00cc710828d151e139456f83c31fa6605a56eca8f09ba13bc1c2824709ca09247c4981130122b741e1828715e200ca56ed809048e09241228add302e3f4c8018f45071e0e440208f651d220a1c09f803302821e3cc0982d91fe60b7cc064fd395ba3f4c2f598190e3e091c38a82492b420a1c01985590c4d60661238249048a04fc318981b00661e242bb9818b037155cc0cc84b1f7d605e72b980b9096396ac04d80b3012395ac08cf89151e137427783850e3e091c272870d049218242ab8033050e0f0c55595a115ba602cc0c8e56b0170d441aa8f44ab4356841c8838d1ed1568638f87150e1a1c6c73b838f27d12aae124824515553e2654784dd09de0e1438f824709ca1c3412482451f1239047c68f352b420d64304855700660a1c1e18f4d15ba0e6473d8aab8c5a04fa547c4dd09de0e1438f82470e1a09245478f891c82388479a83592b4218242ab8033050e3d34c0582df0c260a647be89530fbe01d49b082c5048a2aac30d862d1cf60474527580b850e3d343c8878915860b9cb5e8f84ab433cd41ac824704923f4c2f58f790aae00cc14387891e9a15dc2e685cb1c0e0cd41728ac29c4339047c484dd09de0e1438f824704861c34124828527e6603c01986091ef20b7c2ac85eb0f56010c7be8ae91532038452d8e211656159c05e89ad1c0e242cc084e218b3a167c7c283271c0d2a3e26e84ef070a1c7c12384e50e1a09245478e210c360f04c0b980b050a4fccc0780330c121564c0d8e3d1c62391c725806d2b4216742cf8e53064e37a2c0dc35530362b72c05c4e509ba13bc1c28a8f0c360f04710871f048e1c34124981906aa602c56e80330aae1824c0dcfd30bd63d541c68e80b03338f47188e3b071a0d4c56e580b89ca13742778385151e186c1e08e2106aa2b74c0c980b0c5a0f84527580b84860d5454687891fa617ac0718a4f0c6215dcc05581986aa2b743c8878907c2293c3188800b02f2a3cc0b835507b62b72c07c2470492603ac0bc2df1c7a0b841768e3b2cda394ac07c2b5050a1e1c0194fd3848e09245738ae900653eee7dd82e105ee38027ddcf3305d637f275fcebf05f20bb47994ebf9e820b847b04e2189ba13bc1c28a8f048e09247b28ebf00660a147a282e1301e3eec3098fd30fbe395c1428f4506a22b0c1218a8d00821e24c0b8ae70aee038c2cc8a4f284e02f471058179cae0a147a283510c5a186c52781451d21603e7b282851e8a0b8472b974312a64d84c0786131fa5603e3ef8075301d3afe26e84ef070a2a3c7b28e570aae15647dd8fd300861f7c03a8ebf1e8a0d443d982e127ee254c9b0980fabee186c7484ebf9eca15647e987df0aae3eec0218787056a0ae416f8ebf1fe60c9c71081490b3e509a75fc2df1eca15647e980750fbe155c7dd859d1d7e603c4db8584b01f01d43ef8249048a259cae882c51d220e2c803c15d027d3afe2ab8fbb0ab23f4c2ce87f705be3d9403a80431c420ce40a484490896028475f900712064ea4afe4a8f8e3e091c3868249050e00cc2ab85590f0e1824c078e571f763f4c0218a8f1e8a0ad416f830d061e38847f981490b5660563e89426951f155c7dd80430f0e1fb4121835115d22a3c07198131fe6603416f82f7100a1764710580d8aae3eec3d98351008615647e98ac5063638842cf980cb02729442ac8fd30aae3eec2ce82f913da2b94562895b017a2424710981180d20282c07c70d0e3e155c3048adf0e1a1c7c2ab860906a62ba440f8af4b01b01a4b994adf8f0e155c56f835515d217ac79c82b5061e602e42a8fb695bf38ec15a830f10aa394a56ec24704922b7c56e8032b0130d4c71d580781465ce40348e310c2a392aaa7c6872a9e539ab82c7f301125c12c02c44b0565600e0738252b0030b2c25d8338afff0a2414383c0affb1d0406d80d30e42137c13057fb8e565df2bfcc1e903da00cabfbc44f2fc15fd6297876103de09dabf9c78d0f022212bf8c72b2fd95fbe3b081e104e90d963b081e104ed0d7e1b284cd06bd5f7636f97dcab4f1d74ad38626afdb140c0708252afd71a6c39057e98c7a1b0c32d57e78a625f963b188caafc741dc95282f325055f863e282b8afbf12ec167833087931d742c98626878b0f2427183c4834f069ca9f57af8a225ebabe6c8992f995f760d38678afb70b2cae483c2a6df1cf49b757d98a565f3abebc7f105ad5f56323817aafa7149c20557d1809a0312136c7530a462234136579b8e7a14349a1852b0eb25e6c2a357cf8a1212fc2a357ad81020b5251ad7ad14695f360f28490af971d643b9443d92fa10f2be4c75f11f55f1e2f180dcaf8b149c1ff8542af5f069412d57638f82) (ReplayFast.packedGroup 6 0x3f5a0c1cdf91e0a550c56f8149006e092412393f302fe1f04142830504862044b1288890a9e1e9430d86131d0a033c031958f120624049d4890d26c2244c2b485671456048c32685e51eb20e2c41787ed05b20d2c150829f01d200cc0df8eb30306063452188e8ac4b37e4782954315be0524b124adf8492091c9f98f051c8e58ac56f8e5aac57213c7824adf807a2b7aaa1cf051bf2213cb158e3b1cb600ec56fc6131c96550c56f572d9c8e4eae3df93aaaa87186caa1562b9e0a213c6fc8305006e0524b1586131e455c9e2e485ff2deb19ac2b9562bb02a0c143fb871f0e2a1c3438d8f3d2e56213c033806300ca3f5c7ac8e851dc65514b15847f0675589601b8adeaa87051c0a48e30aa53033c0a296249edb01bcaa14e3785f25bd2003cf05048e09247b680071bd238449f98dfd05f25bd442793e11c4a2814124824727e637f417c87a729126072003c0071e1922263098fae800f3c14182817f09de091c26e824304924fcc1bf80071c761e9c01d9529140a28249f089090536601c21081fd040e083471b8e3300b62222a94c249048e4fcc71d87a7109e522472d86131c95001e3df80070492091c9f987bf109e3d1c9d5c5ff014d001e0a48037060a0d44b7a972b109e255c4ad800700d2243c48480eb0bca20bcc1188111fad3db67828f6d02fd3f7e03485869edb60841828f6d120624249d48a09275637827b6d821060a5c9c3d28f6d275228144278de1302652243e995293046392c7eb8fdf1eb2563c240972d1d09608e30986151cb6563c74955299f4e184c7cc4f6d860a00f43d2855f134215a4a62864d1e1260ac0a4800b014207f4c11806704863db4a948ea4b04760ac0a480a100d2002c10381fd048e09241439827061660a4759805f304560a61218245305160ae1218e331cbe11340dd81fd043a028c0328e36b04f090c1228149001602840fe820700d2609cc14d7bf0376113477a58279d664e9c74d5821ae4e37a4706804330420b7c17c82ed1bfa3804c1389a1298a37c4b808e28b04f540c71687cf134650444278e250fda5c0c6fa958730396086c1087cf0fa638b47009503061637f4b7a895b27c64eaac10c0430f4a091c12187fb2b5a28146f893a927c215a4a6297430c9a38a46fe844d00b206fab93c7a5048e090c18197270ff656b45028a0927524f8448498211bd237c402197430ad253146fe864d1c520164c12c44f037d5c9e18187cd0fa26094481972730426072c12d3a92755608e2ac8032b04300f4108800b300d5c9e7128e5b007a5c9a9d5c7d10f9e1f343d293ab1c4a60763098e14a75700f4a7c85670ad21794326981d2756184c80553ab8f7a4eacabf900eb03f2044a1b581d9fbe4eac7ed581b85ce3cd2b04c24704861c3438d81b92c1206dac0cc7bf2d41605e12382450d4a07cac09c7cf0ff56046034806700ca3df47a693a71db1603616f830705fe3dd4b638f34a8e7091c124879928e5602e3df85c92d4317fc2bb552180d20beca90552385de548610880a2aa1b091c1249520a00f1e2c4194ff38f6a17544004fd3848e1394275824503e607ec112848e9caf1ee42e796a09a4f255404e4cc399860a620bfc17f1e092b7e182981482ff05fc78f4a8f80ca07fc04e49eb819e0514075417f89ba13bc1c28a8f15be05fc6fc89eb00a23c34386871f00a218241aa8d269a3f3c442ce8f1893d737a4028804f009a602442a8e5313d61f842ec96c293d738cc71d8e4709ba1c34275871b1cbe116433f8fd282ff38e456f8a8f13d6347c0bf88550c363a320bfc0690aa205241aa8035019e215472b8fb700ba016c7a08ebb04fa0bdc14c895312ae256c472890f121203a40bf809c9caf05242cf89a69a3f184c42a8fce9a1317ac2d585669987256c484800a93d7330c17b87ad2d12256c4848adf151e00d430989eb2e66563c034861b1d0927ae26e8d1f05ee1eb4b44895326c21f841aa84ef070a34242cf85a313d652547d949eb8fc2395c4f58fc29caf01a417b87e11cae5a9418c89eb1eaa1f7cafb861b1d01395e38684dd051a1c7c27584531cae10c47f98d0713d6182272bc9eb1f29342626e835509de0e14684871f0e1a27ac3048faf1a4f17ac6904d099fb60a3426e870d09d61c6c7e585a91f5e016c22c8eb30cf610e43298d089a3f0bdc3d6968912ae243c3f0814906aa00d43db8d1f01d6001cb8397329a3f00d468f8d238fc2525268fc5eb0f6e1eb43f0880105ee16642df973300d23eba661cadf0fc205241aa8a8f006a137427783850e3e091c386871b0492330c69382df1cae4fcc02c87bb054a0c943048d1f1a4217ac7ca8f551d5e082c033809d12024d84a258fc710ca221440085d50cf1347e386871f0c12090c38d867f200e341c62b8d231a3e21dc0c68ec6a00f17ac7ca8fc31d5e10cc7f9c81f1a19395e1aa84dd09de0e1472b87e10e3e1c3469094950c11395e3f08ff29a4f330c0a48355011a2b7c26e84ef070a349c7dd8e571751400e3db941a9caf1f8438f870d198a207c65f86090c6e5432693cadf0f76506a661c4dd09de0e146938e5706020d546614e579a4e2b7c3f0814906aa2a3c01a830f0c3639d40678e57120624340758ff38bd6525479c4e5780c60c0401a80a11cae5ce2693cd27061e0c6479b4d2795be1f841aa971f1a4d269e2f589a69a4f)))) (q (q (ReplayFast.packedGroup 6 0xdfc15182a1053e209c142832706465434a39879d0ab22b942a19869048e092452b8b03163a3c2405d84a714e92b960bf8007149a292c26e84ef12ae0dfc150950d05460a14a398a8b104e1e742ac8323064e3c14272854330d20fd458e495782fe001c5268a4b1e0a091c272824912ae0a143e0804f061a0c9c15c80330ab22bc49aa9869163a0fa45724af18ab22934123824915e261a452b4af189de13940ae8e6f07824d54c348f01071a33fa4abc17f000e29347868f05000e05fc5268a4b05be2a2c71c8d1f0bca13bc27280431dfa0d44ba18957121e27ac5784d1f8bca32f677e8f0d00921eccc2f974295e339bc578861b0c2a0f0c18d8d1e95f3150cc1b4adf95be3c62545c17f09ba13bc0038a8b009e0dfc4184acb95f22b2c2ce85a71f952be67d78fb70b423eca565d8671f9d2a2e123824915162b0e3c3878900652a2e0bf8007149a292c277824709ba092454580330f2a2b0c193984a958709241238a8b00661e540bf882f1c7209241238a8b006615640bf8007149a292c16f8f050e3e13bc26e871509ca0dfc186832315962b0c7d78f550fa201d4c308a4d1eaa186cb408e80959715647b08fcf0fbe01d4565861b2d023a32565c5590e3e13bc38a84e530c12b0e2ac84ef09ca2b0c1e18af12b422be42ce8a429587156427784e50c360f04561859d1eb23a143e9968a958b01b4ab94ac389ba139457c83df0a862c72545c17f09de13741428797309529363df80510b9a5a82525d863000e3c1427784dd09ca2934142828706fe3afc5618a4b06a22a2c578861b07852a2e1438e3d09ca5ffc718838d158d292e1218a89050a38ec07380e115a218b45254a4d951613742778007149a013c1bf804d006a6194c318f051f1238e47868e9f06a238dc4ad93e3297a3c542eb8cbd1a3e184c56f4a8b800e293402798651e0a0be477e4a4db0ca001c7828247049200cc526830305f20bb456280c10f0e2a2a562d8651e0a09241238033149a0c0c3c3800702fe13bc26e8ac50bae61ac1bf82b71e1a3c24386871b0a96112433b8acb1e2a19445ab4acb9d6e3b1c3278b56958b0bb417c8303018e2a2ea868efd1e023c2415b84b5135529363c3855930c605fc54582b7158a29345658acf30d3347c7864acb8f2a1e1c31b882a958b001c78284e5028203041fa8aca9517090c545855930ca3c1427784dd06fe2b14c2798590b3a2b3cc348e38b0d71e543c38637105d61a607380e115a618dc52658678b363f8ac32cf1930c7001c0bf871f09de1c5427287b50bb220143f087e70fca61861e18af10c4d617e9d08566b01f013cc07585d9ca60d447a0584fb09e391ac2dcefd05ea3c22c28d8511c71616638f87150e1a1c6c72583511e79615e746838d1ec16156799838d1ce9614e7998ebf2ba23d025f2c2470492155c028803297372f945cd80e7178161461a88efcb09f0d4479c584d89de13941248245027e18941e14acba7122b2a562c24704922b0c5628032b0970dfc4174d279a4e5c3aa7fc2eb29fd6126123824930564fccc2058458f6a4fbac1dc7e7100560a67df981d1f4e57f4c02900ab03b3d1c7d396c91d855c1e05094352995546e033951b29955bd60b48baaaa27091c1218059089208ac0db4aab86023e82003c00715563c626a6c5c92de92aaec0e8f0502fe13bc12384dd09ca09243da8aab06fe0a14a898de91c4a3534c228e1510060a8418780331c020f0c1c797072a522be4c148dec9a9b3894124824727e613bc27287e70fca1f8ca868e0107860a8402c838f2d4a37c47168e151c221c54386871b1c321acc33c86510d0e3532a89d513303a1c7c38a983b0fca189ac1dd51309de607426e8aab06fe05fc3da98453075611e71e8f691eb254a473b5845850a091c12485590b7e00cc1508804aa2713742778aab06fe05fc3da95130b3220241509843aa1a2002c20c037007a391aa89c6150492091c26e84ef15560dfc9f9817f0f6a60747828f0d1e2238e401e80690292544c4dc890b01420bac1808f011e1260be3f3982eaa273c8c30a8f110fae544ac19c6512a9d2aaec0e817f306618a43da84ef09ca2aacbd283c2b07f3c342cf8f10b07b13742728542955760740bf98330c521ed4555983b0fca2002c1dc71f0e2a189ac1cc3252d4960dec1b83df07aa2efac1bcbbb07d62f2a67fccff07d63502c1ad5fd29f23adac19c83102fd60c63eb9426b05f0c64401582984920914318813eb0471e2c40053b9a77203aac0ec17f303a60a4c11582db05a168c2cf8fb2b05b3ebc2d48fcab05700ec01b8e3ab0531ed405387e10c522002c13c2f72e85608e0038f18afef0164bfb581d800e607478c58218d063f7ac0ec17f09ba13bc1bf87e10f82204440096258c5220aa9e9c30f1005001e0bf84ef048e1374124800727a622249f9837f2755222630995430b56169444455439c2a167470853d39e0a2b7e4278f228307213c7df40079e0a37e4182954315be00dc0a48183000e60545214007830637e478280072a862b7c1248247050a1564019805902920c1427784e50c2a4f0cb12890126c224b4c0b85bd109e3a4c0318a2b1ed21fcca7793d30d063bc67498ec31de228ac0b681ff1ed2075422e93c8b02f213c7f4580780c6019474493d31cd5589601b800b2b1e02840fe8e8900ca605c7354a43909e) (q (ReplayFast.packedGroup 6 0x295e0408f94801f24cc75f8e45001e005c040987f187205040a18a571ca530e616f8c3b1c1a24cc75f8f9d30fa39147f1800f01123f3c34485a31e8200ec10380652ab5003e16f8c3b1c1a24cc75f8f9d30fa39147a0803b1fc6081c03287150e36540c7ff86b71872003c480809f0b32168ca778fce801f1a2c103806505be5044489892d2a223f3c572954d07160eb422e987f001e075261cc9331d7e39141218141187261fc0a18e5306ee180c0864f9d848e1c5438d8245010a122c23f93a70d6607ea7cac15f18713aae3df85571e7e16b4143871f048e1c54386871b0492016cab980331e7a02143e88ed3040e1a24ac389b513ca4f9c2ff857a9c8b0bfc77e4e0d92663914706980f30e9383670698331c393916499985b18760b7cbb1837300b2015400b803500ba5554b5c8df91266616c16f984930de018c7228fe31f42394c7db85a90422033c0a1809f2d2224047e789132b4a2b92722c06315e20c1c7558e451f2a3e7410689a10286542ac2dd85b1c3a38041788e0cb0df3e9c1838ff6b0933a341838e7e9ea33d446fe8e0105c6383252bc2430492295a9f9cf6905ca3d1a52ac05b14a93afec39986f1c3930ee61d863130f261ec61d816505be3afc3e0976306e60164b5282df05661084124824727e661247868f191d3e0bcc18385ab1e023c24a8198051e5a3c9c42f95fd11eb23d4ab74ebfb0f661dcc3d82df1d7d61e6c3d82df002e5d8cc3c4ebfad2e3afac3fce8d05fe39d2c3eceeb05fe3b4ac3dc9331bf161c61b9882c987724cc6fc82df048e1c3438d824530f61f04bb1837300b2005c02e82b3082261c4c0284b1097e19fc7868f271d3e07c432a8ecf03fe30eac38c2df2d4a3c241838f18b0b7616cc38587b85be61e6c3b96970baa3afe75f8f519ea20bec1778f329ea33d441728f36b0ef3bf417f8f18b0eb3e8417f8f36b01f0c1cc075873b0e63d841728f40b0e70bcc17f8f32b0e33e841798f50b0df38041738dfcb0d73f3c2cf8fb6b0b70c1c1778f60b0670bf41838dfcb01f387417d8f40aa1b07941194ebf8fce255a61cc249048a0eb409f4be58436030252bc377020d28563e0837d056924ce5f28a571e021f9c50a8a571e0201ec49982df1e0a001cc07985a94af24cc78482df05d20b8c52b4be592660b7c7848f1905fa0c0c52bcefd30d63c12499c2df0e2a1c6c61c81fd044e08b41108ebf14ae0a1ca818be50d6e619c49994ef15963b3c7888f151d3e3c347968073306524ce1438be5044208b411382470492166405b950d006626ac2ac845d1d9e3c4474f80731e1a3c543448932b0db180ca2958678f6a60ea52bca5705be61962ec8808b03705540ad80069d7f0b7c03b807b00fa3afc52bc2df14ae606cc358efc9d7f1c5438f986c98730b7c38f87151872619c75f807700f601f403c8ed51db20bb4c374ebfb0ce30e416f8247048a001c02580c72a1a603c75f8ecf03e607c424198649d7f0b7c75f97031da63b6417c8eeab01f0df4c07586f9dd661b6b088626b0cf0b7cc358c39048e0914767807903e607c4241847f1dfa619cc0d586b809e5d8ac33c80930cb1c5438d85c70bb61acab3bc7b5105d3a963da96769873619416f80c91d4a013402885d70b821c5438d81c30d6a1c3433c8f1118723c52c32cea5002e012c0b380069587091c1248ac2b0373c041738f189d7f3afc7c2981b1e993a96752816302ce001c056807b05be202452b4c399d3e30e47864ea5949a070c16f87150e1a1c6c06480c10b32175c2ec85c100c201dc03d86b52c1219e475298650f825d8c15a837d30ce3edc75d8fcf18723f8ac33c27f0fa60bb473d8e411f023df4ad48ea8b0cb1c6c38686790e2a070c35a986530ce61ac61c8f3f05ce3f8ac35cfcf05ce3ceac33cf3905ce3edac32cebb05ce3a8abb1c3732ec53a9638d870d0cf21c540e186b51eba3d647aa8ea518731a2432882031871618ea15958aadcb1f14b7258258cea6092b1ec7b1087258f22e1c3250b856186175838d040a1184b9c94350581617e3dd832110096146514862697af25549c64bbd977a039c5eb4d4d8f863532c25d36327ed5ffe27784dd04860924084810d00aa0e02b50c59f0b095a5e19596a4ad03058c02580c4aae7091c1248287011200caa6cc7b3009250b6a1693f6a97b1eec2e153cf8fca200a7e5c2e501413e2623f82d49a3f112433d477b84fe244c9b082c50582047c3bd81cb11c933fe3a9826a998f3c041798f18997b2fd45fd88db17c52c7600380171e3216ac2d685a51f5e602c7e54b039f0a16947be4af18b5616b47d94ae581125a5a56fd345173d2a2e36481c71dcd295e7828f1905da3c0252ac24704865362528ca511e9a0c147b04a5185d60bcc7c24a4b8bd63402524c48d05d211846634015802a064a522d5431c39255e3da880482ff168c9e740bd840e1a24ba240b9800e3c1471c8145029239bc03b8df8800f02e400389570bb23c1471c8adf028a186c73740b982fe001c5268a4b12ae02f405c8f0509de091c26e8249148a00cc142837f30a2293a522c00712ae17040bf8a4d149602fc05e85d90b320b7c78284ef09ba090c5228a491c723c3478c8f110f4a29541bf8cbd01ce294252ac2df09ba139418683231e02150c784807514aa1284163495782fe001c5268a4b09de13742728a8b12ae) (ReplayFast.packedGroup 6 0x2844809361059a3bac0428f6105a71f7c50b42cd9e3e3e147468e53000e005c55595291fee204405c8061001e00dc050890112265044067811f0f820994013808d038627fc0458fff0fda50dc166838b05a32044422882b0c52224c448862d17ba0482166cf1f002e2aac030800f006e028448089132a39047e132800700c202e40078f1f09de1394122943b30562ad4050890312024f84a08886f0aa20b441c583c105a60f1c04282cd023e3e147a08e531d1a3bac13e973306a2033c4748775191207342c3411f8aa202e40038061001e60ac050890112265044a1d87d10b0e283c73a8e3b1da6033c08f81cd03a22b244724a0f8172001c030800f01422404a0887d10b0e1544489890304fa283c73d8e411db2033c47481cd023d283e00787d11e3e5cacb66972c90df3f3c7be985913da3cea168c86f0172003cc158f1f04ca2ad4c0a8007011a0cd4168808501720184007982b1e3e099455a80a11202504448193e1004a3e147a08e531d1a3bacba197332a5227fc7db87b11fee3ffc5078ffa956b50ec003801716062aac7e785ab1f5e4eac5214aab8b4a168c2cf8fe330163eda54ece752a2e3d1a50acb031efa3e147c687cd284d21be132982b0172003c4378b031efa60547c2486f811a02e400796f5287602e4046816907aa2ea2132c08d000e0224132833509ca020c27783c100c2005c0078f1f0c26295c4378f611e663d3471e8a151ea9295e2da981890df001c030886f1f1a3fdc7a38e5b1f7e28562d5972a90df60aca1d800700c202e450a8967121202844378399197228acc2785ab30b928ae7c285ab1ef128563ec94cb058a1dee1cc8e7a84cb001c0418089010e018405c808d001e3c7c13283390c2624cc3bd8f8d1ef23d3473d8f851c8216acb55477b801e1dec50a8e93109e3a3250ac80d12024d844d98a2b2d8a3fda4d9cf61109e3da2499c5b50ef91dee0078f1f0b321df4c20886f0ef616ac5788f551dbe544c5158eaf12ce2424547477b90de61047298eeb1ec2615c7db80cf0b521dea437ce8d0b563a023bdc77b1fc62404a898a8f1d752036ac78e3884cb09947c28e41000e020c73d80891e9a01840078f1f101a5aac3098f8c901b16642d58f790efb17fc9f24265800e020c044800f04ca184cad0426589ca001c04184ef01120f0405c808d2de9003e78f82df001e0994c3d8a51101a23d4003808905be0994c3d880d11ea001c52880810ef920364068f8505fe3cd2406c30505ee3d023bed87b0e3e1c54313881104ca0b7c275871b14a21fb4406970312660c1417b8fcf1d1a3bac7a0855100d2051c3e088f5000e394c0138017006e033ca1b82b7056a1124225834b1d7621bc0ff816d2b460e2c0918915122e243447489b3120a27ac3be96a1013e17947db859927c924ce132880d05be2c0c76c8f7d1f0a604417f87d11e6a16143e088f51372001c05c8e411216005c01b809f301a07fc754480d901a0c1c1828f74901b2aac7c24265901a099231bd8471e99099649984e50fc21e2c26e854909ca1c5446782df04ca23d405c87b5101220ac31a8637197924ce16f960e91eb015450a4265926609940484283a7862b92048cfbb1e9a3cd41728e06801f3c7c16f871f0e2a1394386871b1876003c3da809104ca20341418837119e23d452b88030fca1acc55a84e50e2a20dc4678f71153a3d6255ac2e51e7a3d2c54ec6871182377252bcf5d05ca3cfa492cefd05ca3c0247ac2df0f6a0dccb07878b105e18a4404480d8f6a0b7ca84428385be584413280910f6a30ec16f8f6927e63fa480782e505de5d8c1b981cb1f4e607401a82b31f7e601421085a9201623d4c14426585be619a048c7b505be60ec49980911bea380461d8e190f6a0b7c38a84e509d61c6ca8486b7092e38b4234868b1b11024649982df012209947a8828180b25d8a132cc3b0f6a0b7c12387150e360914a84821d04ca582400b81f3279e1aca048c09104cb0b7c2e5880883970174bb14091926630ec386871b0cf2384404887b505be200c3c6887e812302444998c3b1c3237c4023854f1c0209fc3da82df1c521ebca6289a31352287ca848e2d0fba217cab789fb08722034c388dfc812324cc61d8e1905be16642cd8ea51c29003e78f8c3b12660b7c12382451c1a003c14687c12ec60dcc02c9805002e00d415984210122331c7b28e1d1c3237c471487a50b4e599432889a91252279450f95612ade37d442f8e2d090607c40fd81fd27bd024678f800f0f820b7c1b982b308423834c028c3b2ec6017402c867d006a005c02a828d079a24cc38a84e50e363e7452b95032aaa233c35b892504ca02447468e891cce3a5c7408af1039653e2132ceeb1dbe3a6c7738ef91dea1e94b88865110be5522048c06301223f8c7d98e4f1d6e3fb4578814303fe542cc1a409181221a2c7ff8fc71d961e94b8881cba75a5582048c23b04860914048828105062bac54e8ab516c6140c13288ab12d502460e58ecb0122398a0e5c0630cfa09145a88ebb1d8e3abc7198af10f9e53e432796290a9e033c4d68ca9039623da5a8c0911ca6397c7238af129f223d642f88f48123081c0318143019e591c7db8fc315e2557c048809e924b1c5438d86b7006a3d9470c8df11bd237d46f68e2d0a9e5584328816d019e01ac345892516a22392007c00f30f5))) (q (ReplayFast.packedGroup 6 0x2044301882a9557009ca2346379e3e03e455a86370f6a2044b12463780d2003c05c80a1120250449b08f051e3e03e43da8aab0c6e1f9ca1387750fae396cb9993d315392ad678f80f9308a01a400780b9014224049b08f050f6a2aacbd286378afa18dcad09734955701a405c80a112024d8400380811e46532c78049b38ace4e849fb48898b9660621dfcf05002e001c02a805300ae00d407c800f1e3e13bc27282cd13661f9c4448aab156a0f1c16c8319159201a457883bf04162c0c0518aeb1202504454e4b039f7e3a040a39690877f005c0038053006a3b0c1df983095e33e9c73f87d72df52bae1c9820b295e256a564cfaf1d663cec7428f990f66051cb9b4ab58486005c003805700a60b3478f80f913662aac55a81590c0604341a58055006a003c78a8e9f1dfa5acc7864ab59e3e03e44d987e71fe52aae3f38017000e015c7f9982c91133c7c44480f893672aac1668f1f01f2003c4448017000e015c7aa8f590b3e00d47b489b30fae5bec73b4aab859a005c003805701f2003c78f82bb00ce2aacc1688891366568455a890126c2532c16287df1fad2ad600b800700a600d405080a3028e0efc1068e889113005c444800695570aec1668f1f145603e2521c7df251928ae00b871f0e2a3fcc3f08a0f8c4e26ce27784e50786001c124824502b204fa444c7b5102220ac081882c859b03e43f282cd1e3d203610693d88ef71eccb9b43938f665a1a168c2d1171e061c5cc42d1831a06245c342cf8fca0b363da82658b7e20020c1c7e50f6a200208fc953125a075207cc08d1e3e047c07c8599286228ac78c85ab1112060a11dc28500aa00ca07ccf19023e023478f80f90ab208ec01a803d007600e4ab9839304c908ee07c8613023e03e41668559047655cc02b81831ef108ee08f80f9059a08ec0078f1f07263d5416880671ef23a040a382cf01410e4e3df96d8859f3de4ad0880c84773c7c30180df001e08ec1218249002e01840448083021e514c1be814114ae3ce40508de71eaa0e4c74042cd81f2047c0078f1f0486092416682cf002e018404186030c2661b4087814106960df405094d91e6a615440642cf81f2184c16680f90ab2047c046800f09de13941e182cf1e9a3e3403389b300a6015475483352e3a3e042de86150ef6332a4d9cf1f0c06003c1238243049261b4019810f02820a141a594d91e690b3e16895a1059e018c4068913828e0282406c90126c258cc4d942cf909e0b3a168c15930990b3607c82cd1e0a184c0a382d0877f3aa40a38e66859b047c07c85592ae6014c1668ea9109e184c76142cd801e03e408f87a5077e240c48093a927c24d8449685691342184c04485592ae601543d282cd00a60234277824309ca20341e38ae527660cec25d847f12263cd47c0829b0b7a063460049138fe6601c044884f302e3bc42de868329dd20362be8113059e213c9de43bf8fe602840528063041a601c31282d1ac560b3e38f87150e1a1c6c30a93e8859b3a440c4829a84cb3ce475787c111ea0df415c8449067103e608f8f1f059e0b3407c8035007a00ec01c8265001e3c7c12182490c060b44087837d1e723a8c3df857b301619d479f8eab1e92614ca148a2c81f33c7c07c83bf028261b21dfc0f91226003c78f82430492180cc368159021e3a141a5837d00c63cec050895513d903e678f881101f2180c40640f980aa005c007834b01f20efc9f089ed1df90efe1df89b12b1a3c421dfc249048a01a403380631eb23a141df813e901b01540298057001e090c122810d0282203448180a1014a01a4033806503fa3ebc7598f3b1eb23b8c3d297371e8a3e62406c00f1e3e4f844068eaf1e721e9c14d882f08721ef47e1480da7523c7c4898eb32bfa3f6c3de882e859b003c78f8f7d00d2203416680a112064f845078a158c0620c2507c00f1e3e0d2c1be89ed1e690b361218249059920360348f1f048609240a0880d006a00f408486071ef120360a08f1f30da050440642cf823e3c7c1678141141e3df4034986d006a20363e8800f1e3e090c02a8f350c0604341a5880c941f05040078f1f0486290c03487d1109e180cc36810d006a01541a58f47101b27b4a098584859f047c167880d1486244e007981485a3180c121824905a20564084480d9e3e00d401e803b109e2032090c37d0241099638f82430e2a1c3438d82491e7a09947d7480d848609247df82651e8d0b4612182491d02099473a42cf823e003c78f824304922854166c035007a00ec7bc8f3504cb181c1be810e8243180c087411f800e047c040812104ca26cc7a64265801e001c08f808102423c7c1328b1d059a0b3c01b8e41109e396a167c7d3000e018405c800f014224049b09633059e0e3ca138f7c859f003c3e980b9284e3f5a166c00700c202e47c28e531ec23fdc01b97068243186c08fc265000e018401380b9001e3c7c08f87c1059a3f3c7be8e851c96033c01b880d2b1e240c480890d26c2244cae88f59010a3b8c090812307160e447eb88110fda50dc50782cf1022018438a871b05a220ac35e862d0c522f72507cf1f0f82001c408801701720ad41a580eb0bca20aa406c5990b561df47d742cd800e018405c800f059a16943e896f10fa216940078e3128922032437c7a50acd0b360038061002e02e40078f1f1f0a394c74680371556) (q (ReplayFast.packedGroup 6 0x1d0c1314897912e3e52807c19d0065402e1a383ca9fff45548a982e722c13fce9a18ff304c13fee1ee83e91a053fde02a966c9fe7014c0854fed857a0f649084fe9853e0cd27f1c41909e93f6e08e826a9faf355c08e8cae9fa71e143c088a29ecb3d9422c40138026064a7e7ccf51f8f025461f499d933a14f27e1c50f087e5a527dfc02903ed3eee434879c9f6f1d8c4634fb391be368a7d7c07b05a93e9e06c83489f4315b4375867c9f3b10fc27a4f998ece14dc4674f9591261e727b0c8251ec13e363a8826a9f0b14641354f8182264d727bec11d038a099a297c52f09e93de602a9650836714440d94f7183a21d441344f698e6e5fb27b2c4e9070d3d8607283609ebb14449a14f59853e0cea7aac51f2e953d4617b97329e970114b864f4986165a72727ce4b1c9d11ce2ce8472991301146444ba38bb22e8a406c5a910193d1e175951a9e8b019cc304f4184865ff279fc0672a453cf62d19520998701046614f3b85f25caa79cc5a72e393cd6037955c9e670c3cb4f4f1580da5aaa786c59d299920d600c88349df314a470a4bd39cd62f4a77ac7a330252be63d88af89de301a4b504eeb8a625f32773c0af2fbd3b8e31f97dc951f00e454749a7828a269a581cb032a853b7e288978e9db313fcbbe400b806e002a76ac2f129f53b4e287978c9d9716b4b174ec7808a5c3a761c7b92d793aee03396da9d6f0124b2f4eb3808e599223bc17708ed090603695f682df09040b74863915a218a757c20129bd3aae2818e469bd3141c6f44c3b80fa30ea754c0492d813a9603a97349d471ed4b9d4e9b8fca543a749c5a929f13a4602395fc9d1b0874bdf41b38e8206ca744c6a728113a1602d95f886f301541bc4e81863a5a6a73fc0872dcd39ee17695d093ff01cc4ff4e778a5256624e5c243139539d6286825e86fb1f041be4be78f862f9a735c5592ae5399e02e96529cc70c9cba04e5f8ba657d272dc08929dd394e02e94849c9f1d9c0888dfd03be1fa44514e4b8a520d92723c735300539163ad86e90ee5390639781870a0e094271ec2cb28e938ee3ac85311195345e39a8d168d531fbc35485969c67144cbce4e319ca2393c3904e2d83de57a2349c69304d138a613591eb02a10056067803f002938663a881c704d1385620185489c231d94706c12d26b937f63b38537119537d627484d9053e0e026f8c50f2ef2114a6f4c73704a5379e04094629b13016ca4097a29a2f038c1294cc78a6e576a22fc45f073532f603d8313018932a6027831f2ec50df602a837d0571133e2ef93d088e700f43d294910fa21e94a44803d140a280c9d494110ad21b0c7ef447188e6133c23842dd85ba09da646c03b0f4e5242644c6530872064a636c0672c6530ee2e0968086f71f041bd82b498734ea49f095b497cf016cb0f46bbabba1d742e387b90d7657d439f863f2ae12f7602487b30ad12f4e3dc85b92d3202242bc94ed17671cfc2ef946497471f9c18d8804972301e40b8821b03ed2e3e5c78b91060a0bcc8b54b91a2ea0bac8b74b8fa04a409c176902c971b071c0e48c9e8477091c124823a96c71a8c4504b518f7a531a58ece39028639ba581c5a50b563eba545c0872af22a2a57cc43905352bc63df972695970c7422a4a8b8d4a3f4a515c64f1b65283e23082c684cb17fc415412180fe07ea07ccc6d01c2345a055c0f9015637e2087c4c3066102ae08780ab015b01dcc0d40ab9e3e0994055812100fa29340564121956a0482056cf0d1e2a166c78840ab821e2ad4132800f1e3e0484277871509ca1c6c122807d015a01ec03c80ab01520f0435a8ccb191a28aa087cab51e3e043c090ca0f000d043e0878ab504ca003c78f87150e3601f403d80b3016201dc03c86b50242139427783c1048a2eac5c48ba11766071c515caf11db1043e1328f1f0e2a1c6c5158007017201f403c86b5021e2a2c7be8ed91f022b2c3448be69517003c1328a2b000e02e4272807b09de01dc1e08a8b021e01f438a871b00f21ad478f824515962bc45d880af17212bc676a838d1cd52b2e5268aca951701f438a871b00f21ad41228bcd17562f4c5d180af15162e32087ca2b000e3c7cc22807d021d28ae55a8af093671ecc4d946378f66012451542658c6e099403e8ab5000e2bc65078f1e859b030c062822d0665099607c8df9156a2bc416682651e3e13bc2728a4d141e0484003807b00ee0f045818af91e092c0e03b8e6e95f301ecc348f012ce60e340558bcc95e3099478c4ab5802e012c0034a4380ea290a4d9c04913652a7603a93da945757f421c9668859b03e42eb8df884cb03e413285db1bf1099678f87b52f4a3c7cc2280f9001e13bc27283c304ca0b3431b80772b4228ac54e8ab50156202255ac0b909de13745dd8bab064e0dfa54ec0b909ba13941a5880901560cbc57c4a2b9e3e0b3400b8637141f058cc36463781f237e21dfc0490f664fda166cf1f14563c7c3da984284cb1c7c38a8e07141e043e38f871500ee189a07ccf1f077e043c16680f9111260fa090c14130da02e2087cf1f01f21ed408787e504c9043e78883bf01f23c7c087803b007a090c12488893082048479c410f80d20efc07c800f1e3e090c1248637156a2224301986d02b2043c0a0834b06fa02844809411153a536474095171f7d2b2618788f4956b18dc78f80f90f6a) (ReplayFast.packedGroup 6 0x115222fc45f1b4532ce04381f68a5f105429746939ff6344c6a1454d8ea21b0c349445fad3e1444aad969f0a22548c657854d032a5a7c2888d2f1ab6151c08e952319660cfc1e985251b2625344bc83a108be20e46f1445faa4632cc2928d93023a0cfc1e9823f03fa050445485052bee071422f915923b201fca3393c704b5356e6ad8d588a9b032c2a68141032a102cb4f85112a460694ba696392f5e5f3c2708451054a0c7c085822f0472008401481fb0dca18ea76fcedf09c25f3ab60c09519ed3f6e37c88bc9efb0ccc19d807b2791364e7ed8f7d1b25099e41b97ba82970474659826719ea246404a814aad7b32cc6588de319ee3f6c08e809523d747ac0a556b9809a06e2689c3dd07a6344a1b0d3c306c15a8603f81f0ad3f32046ef8d572d3e038419f83e12d415ace3f7889eab135d1c67f41df8eca077a3a3c51f26ae25cc13583a10e8e5622133d35704ce3f6c6c956ab8fe2227ab50cf69128225bc9bb4d2f9a5a2344697445f92922534477897908bd5a7e0ca8d2aa55f0bf49574cb38a3e148465950859a5a0384641507fa0fe41b417e9084abd31c64385867886bf25044b7835e9a0757a482d921305e648f2660cd0307a60f646604d03999a0f94681569d85ca43b2b4dd34702a524d649a8218ad0f1cc4b4353f389f64fcab4cd467002e5152a8dd6470096546a0eec1dd2bad5a562c586b4ad0f061c128567385ce484ab29c07700f60f02b28c84113560f02509c50f087e284aae8c1872fd155ce28782a92ab9548e2948546a95f57446c7514d8fda21127f6c763119a232c41e88969a7b13842a34cdb80420b52127c0e3049d327607980dc992f141c68b4c2b9856252a0cad413032a310c2958da2991f0dcc90e4c43926e377a349c63d0d250656ad0850f032a0fe42a446ff882a12320cad4130dfe55cc0ca8da3097e12f42588faf05aa5eb40429523191e33d41ec8d8f187e3f5c65781c5229930ae2578216832b504c0ca8da298434d5ca774c1387b20af483e4a1386da13d20cad5730dfe30ac60984b1097a12fc6218c212bb6284c03b9157032a04747f68c9c988701e403f96729827143c25884bd097e0504b438c1319b60dfc1c18c43295e30866668d3d1842325c0e283f323ad52beaed965f22ae5844a07819499b70504a3396472ca2323e6668d3d1842325c04a81c52091304e25f84bd09625a1c0a082a90182594c509ca132bb6304c66d94af191d5a1e0a094a103e20304014813f2ce7594cb28ca132bb606548ab4c2baca21d94b344a139fda0f645098c2aacd309dc03f935c835f143c0d780ff04b559960609647009a096ab28d63f1aae594437f9573097a12c425f96652bb6484482c91fd05ca33d2b32c34b0842050406480c10b32006c01a805103ee162caed921123fa489c91494450f6626c49f0829caca31bfcab98141097a12fc15480c12ca2594ab2fd21122ae0e649185653999a308404a83f320b159460a09573097a12fc15480c10dfe12c4aed905919ea3fb404a8c2aac8f012c0605633ac56383c1818e1eac5f1c143848626ac4b143cb12562b9c163ddc1838f86ac5301e40f855db87b233d2ab9d4130dfe143c2a18da29193012c06146ffabb61bfc6ef94131b460c44ad184b12f2a232449b46ffa826576c37f84b11b451bfeab98cf52bb6377ca098da3028212fc37f89371fae58ac5199628ac5722c47378fc31ffe587c3da87b722c622dc8b34a3380ee04fc00c8a328dff24dc3b386ff022158a66ab8d8f187e025415e9056ac4b0aac3db84529273247c49c561f9006506c3f188c8ac1f1f8c44f560980ee0314b00c019027d57f63258720abf320dcbde4d5b91a2356aafbc8d11b2557d6afa82fb05de47eaafad05705c64152af4d5e905e20bbc83155e9a4360c1c82b55dbab42143c2a355d1894630fa0ebc76504ee075c9ae55c385fa47eaad2c081010a452aad0d4131b45562641b88ccaae7504c2008da2aae301e40fb556f8fd2534444f555d80960dfaaadc52b0a8d37c61558df0aa935e54beb88c8aa8701ec4d5552385aa5eb40428272aa4310049aa551d8802032aa8dc0210211544e2cc87fa9367025c4d9550f8f6a542ec11882aa9f703fc1bf54f9838a11baa77c7530df5537ead1979527660b54bd694d9810a569aa66c01705a9531ebeb93b305aa021435c54af838a475aa1fd43f10f145d63b3853722e952162748458a8ef2264467499b933625c2a3ac75d1cb5512625a950c83af075c09c544782221d9c29b86ff8c364d72133d357023a099c37f826aa877038c9a4542989c60e1aa09c8df1bbd502627d8d16a7e71cc41294195999a047464741918ac217c2002c195000a06429f4c7070e2e1822233c28b08cd4f9e45a834509e9099e11f935712e6099c4c7499b8ac2266c2f84fdb8ea63f6a9efc1dd2b854f6e03b80c486bb208419f835c9f2b04147ca4139827251da9ecc29f06654f4e3b188cca79f08e41198079018904ee28f826a826f04ecac44131826e04c27c6c11d0a3e3e329e1c96f12814ef6a33801711494eb604282d8a74f1d9c0ef53a190fe11521cdc33f07363da29c3c19d035e00ca946c811070145d69c380812c0145be27484db08a504c60988032a2d70664019502d84ee4dec0fb50258e5e22f2233c41700650e6ebd9893a84cf0e6c23382669f2b))))) (q (q (q (ReplayFast.packedGroup 6 0x1434bd443a1ab420e840bb850d2c2e310ab0ac51d2c295df629588c2874356841d08c43286b14acbf253dd98da50d47654ee39dc64f721d0d7af07415d2e3e2888087430e84ba584c32b414f7643288810f024f72771c88328f21d047714aeb807a2baaba5cc4302ee5a74ad05733814625549fb43a1ab42601462184012e5e12dc25e97330ebe23ec41b83a0ae67310c29581770a1a22c4b9982430fd2228c3c9886b09ea586c1a4826104b6006401495beae675ef4621572f988605dcb4ec50d2ab50e867eb83a0ad2b5df4bfe879c874335dc6958caf1aae377c28f83a0ac0301dcb0080c2824360540905571b02a5a82a93c84d10924632a7dc02908365cba150c2a129f5545607f81a304b5121e24397c6a2af37f428695230a6e1d9c13b84832a6a044412188b12f8e13d406c840106ea545412d439f857a0e7cbc1847082ef05dcad04fc7a45a503c8fe95b305fe41627b4d0ef20b2050c8ab4e4f844209da0bbc1771ed24ddc6214a33ad8255c2492c04f018105deba582df18860504bf48f69124a0d9cbe983f90a16310c295974b05be052c51984c72fca310c16f852b029622c472798072d3a13d4435841f00360adc3c08c430ec6052c435841f114605dc3238fc70dca5a527e3c02300360b7c0a080c530066042727c52b11620914a938e4e94673da449283672fa6142c621852b116212e451984f508f25f92519cf692fa60fe4ba58141048a3f1c6fc8a332d3b3f5c7374925ae960b7c0a5981318863da41fc852b2a9260144588141301a603c404961f0f0a18a42ec969d2e6624946fc569db022605c0a1969cb02f454c1729154ae675ccc1ba58158052008c09f569dad3a43aa7ddd3791f761c82c09cc430a565f947b497d32e960b7c1fc98052b466034c0784b92e960b7c4048fc70bb260467eb9020b01f3f5c7ff580d9886601e3b1861b11f56016a238c42b00702646dd57d3ae960b7c62181412fa65fa2bfecaab005a04fabf4d3b5081d5f7e3b1861311f55f7620f84f4afa7310c7b4850b2ab546f6218842f23795f361478d2aaf8f05dc435841eaec313fc3989760aa3b130ca8e57bf85aa3ebc042822e989708f411f8c4a82031d0c0d18100918712f44614f958a263e521afc3f3051e20841af57bb81c65a6c68b563f8a5258fabd9c11d1c515ec6be985468203040412e5093a122424c2d0908eae4b1d04a3256bdaca223220eec13903ba00caa0fc7ef283d58564a589831fb523be19f84fd11dd53e628696149fb7104c24f94f89efb175caa948bd8a0222f2518c7810f823df24bdc75d2d7925d600c8029037925b629284b70a8d0e86410833f0a0a22a411f9725074225d44bd896d1462253c1ae826b08523f6ab9bc2a12e6d5ebe9da8c42af4b126c4ce4d4387ea0f846a1579d909a48b2bccc0751e195e3e3e0882aaf1b53f47c6577d8056009409f574bae965682a2ec50b28b95de624f846eae975d2c67a576b930224f476c574b98863da4ba0c40126ef14ac9bb573b8a365daab9bc10306fd21b64368647083d5cd62e080c2ae67107cb96c02900360422b95c02902115c9e1f0814e84db20e4136571d850a0a1c199570f8c3609cab86c04b02115c1e3c08844a71714a49c55703880214a49bbc50b0a9126462a89376887b10f44c8418190ca227a0b7c18102dd51de2989476adf71494bd455d58b561feaac4c5232b114f0e3f2879c9c8f5ec49e18e469ed33da46ef537780ea57547524f69990234ac49b93b51ed138f6086911687730f0c25d84e91c79085610a893e81b30ee406c4a41896e032a47bc51b10721d3c52044d580a651f20c5c181031623da1a6c34d09a93da60708f69128225bc6ab83d3067e4dda1d1c37f0f820e8ab7ac34127060e0402a96f18f760ada1d1c04f056d0e7e1d184d1073d5b9e3dd8382a98707943ae94c2adb713fc398818d04a15b3602681b69ee314747b84ba58f0222021afc0e106be3da24bec05d174910ee49f897d08755b163db8880ad83006c01180c0abb70154b3e4ccdabb60fcc6665673ace648f2565cacb08b15af6313858b0c755a7e4098626accb115402c8452aca3008400b810aabef00b400f8106a827012c65e4cff8a4633fa9f8c59d1485378e6f1804f08a1052e0a58ddea74b12c42a3414b926e4ed40a550858a4e151a807c8531c453fee71588b71c453f8e3c9878b11453ece2b693ba868f0d1cbe34f5d8ebe233a235d79908d5378e2288d130569368e3e0882c83d707ac0f38032902f0434be34693832a02141e0445f91663f8a203c05300aa115a0cad651078d052e0ca845f0d2605040a584b10966101c7838f05096a10540e08531102e41647d98da31ab2144427a9665004201ec03b8349107a597a6d1c1411b4642148774d938e7e4fc2660d06320ae0b9c82a414b8296568240bcfb31bc5052e0ca845f028212f420585092c2e052c28481c08297052c0e040d981b2205a0a5ccc11b2606540a58d2b01c203946e393a51901330666081c09bc75b046204da3ac8e012c01081069983037c6608d938a52117c2a484bd032a05042054cc18382052e0ca845f0d2612fc25e8d571a5630fc19f96bd0a0a052a349ccc1097a1a4a6adc6470e4134be4a58215895e08524e5c1b30a22090c3a19639139620d48078f5c8297052c657445fa826117a689c4510f8a) (q (ReplayFast.packedGroup 6 0x4e762ef939cabb700f43d58568a82f1ecca0b429d808a1ec414e498b86a60bdcb9949898896576a340c079009a1a023bbc461095a26244c593610eed262e4c5898914364d84c09583189d61394246582f8ef221e2c16c24113d6243c4b14da59b4a53cac15c45d26c253cac14c0770185560e01b82eb2b05608e1908ff69f9700ec7e5581d86e2399ac0dc06705d602827fbc3711fed60663419442aaeb1764aba54438fbe510ac0bc45d2a85604e43c87792d0560463eb89fab01f50442c4580da3fe484c172905a84ab24f412a58098e7e1822c03d579046d601628f811d0e9a38a2c01c4792fa15ff69ed8626a82f505c2b542d980f60b62bfdc50b2eed5fa628496730a8d5f4e85f88b7218533164118cc4af9b27743b657c78e7a098a9adc7390db64d6aa7eced929fa3862bc3c415096a5e1a128c4ff04a1093e39a824e9dbf12fc76f4c8d85fe323279ec03b1e7920d61218834a8270584a0957af8a1a548a722c7391c892be60228af89df3142c77c55a98f6e60ba1a3c4ff2ff504d609a8346a96b13bc055881909ba0e124afc07512bd4e1e03795a899b3070c66c51898a9e52d2233c511270e119c22c4df18f6e37c28b9c6a52c1545b622995df08a1320e641916d23120e3c8b94c8387d2320c956577b8a06094abb5c4d709215cfe3f788a6ab8f0a1cae344178332105ab97c66b08a904ee08e813a94831d7435a470f8e1e2902b05c0870b2d4a060108017020d40863f9879c9ed33da494090210292435a85ec48b0d653d967b28574a14f4c44853960b2179401e803867eaceb1e042cb567389c2135c2295531aa62189ab19c0290036042ab15c17503715836142960cac373c14c048ba8a6334c64b155325a0b248b417992108a5f09142975319ac660c041828fa2a6234c4498c859f264958361448380ac17167485853118b4a16ac9884407880e2292af7c0691e19105e3238416ab7f079437f54fba7ca15cc47587c308ad52363db87bb08a552163dc8578a8df22346cf5345a68a321a7b2c05d1ec94f662318cdca7431444233845508a60a149c35371a8c21aca16ec7f128c20b72978c28525e1401e9f2845681f703ec0194d418f825cfa20bc4172ce931ee3c0900697c359cc8ff4bcd8032005c09f43d798f60f5c1f783d91a810f5e5f083d7179931ee5d88ccb07ba337a394c7631f3214dcabc82768e4b1ca4395872518f54bc61438330a57f143cbbd52978f7e15ca945c4e109ae11628b5c04d22d6031a940c147028a405293fd7ff000d455e03e804f0189427e4a38268a0ff013c9ed4f9d888a3e7283ac8b1082a58327ebc071141d3f3e7e790751fae0b9c17f907ea0eb3f3c18382f120fd3f5e83782f324fd3f3e7e78fd705c60bec83f4fd7a56e0b9484f4fcfa52e4a0417790749ecb143c02b805b1ec93efe27484db08b13b8e2cb878d0c95391e3dd87b728b60e0c1c08053290936ce36686d11b6538563dd95ee924718fca32860b0d690f461e889229b871ca43938dc89ab313049ec4bbf87220e3490f49239ab2248c5df8cba9ab333f466483e517950fa61c8838d257d0f461f483d099070e649784c658f1a1e0443f4c4b98161b346554c43a2360d64945446d8a3611b25dfc3cf07a62eba5ddc7290e4e1c946e14bab8c1e1c82520c7170c4d0f8e68993a087a30f445dd83e317550fa61f483dd07de32e251bc0970b61263e1ee83e91a0925c60108fbe87a30f441eb8ba892470f641e78bbe825b04b4bf744798046005c0df442b8f321e1c44243d5825a54d21d0c0e71046391a1aecd7707aa310c9da8763199a14ac465835d2a920e8428680fd2762151c20188311dc6131a1d0cc430a5633346328c43276a355c1ea8cf507b60f54621876311f620dc1ae8ccd1a86312c67a8caf0a3e377c69585011152248a1aecc43276a1d8c47d883d199a14ac46588b106ba090c28693b12e9a151c201847929f613d4b0d834904b6098400c95be86bb310c666852b18ca0f5462193b5199a350c625895d19ea320c27b8caf131e29041e68d2b1aae32041d08ddf067e147c1ae88a910421cdc4b8896f12d623fc51b88bd08560954073862d1b8d320e62193b5199a350c4ae974d131f32bc4c7851f1aad263e6408c3f131e377a632c50b1c29300e1e78c0298b3100c9d84c03867e0e72491c33f1246363a520c4b90195261e2928548929f063421d96da8df3506c3f0946e87ab310c2958ccd080a4ec46bb8ccd1a861014bae8c430ec614ac46593b51482222c65783d5190636446208d590a363f6c7e789870df2253c37d43d5995e222c62596170a16355c454851f07aa300c6328c591fb6104c47789809f9f5dac7ed43d59b1e0f546954a2f838e34bc70c498f8e6e3b6449d93571c3237621eac3d5067e13fc11f851b082622a439b8821131e25ac49d8a2f117a10e49b84e0da2ae53e26a1c7650a523832666cbf502ef56840a5817687435f346bb436ba91a5d5412d4177988614ac0bb850d0a92310c29583a1276a3334aa488b102ee14343b188cb0282102cb97934f06d6350c771ce751dc635dc67a8d571b1e377c6e38dd3057a207c43b92c69a870e84263436b8486582c1b5825b147e13d2666cc4312ba4ed4b9784b9074260147eb8ccd195e3f3c6ab8dd90a3e1d4471443a187420f340bb8c43276a350c2869616af53) (ReplayFast.packedGroup 6 0xae63ee827f2fc20ae47fe879f0f82217c7fa89fd101e184c7fc587d80aa39540a186151d1d61e616f83211ec6541c4b38909040a222cc368f211ca6108451256ef8cd621fa790c3211ec6019c16f83711caa00dc04e81431d1e185430d87f48d7b2c4c35e88471b1b21cc7904d3b9eae3d6c4998f668d7b223c589896509da139c24682df0f9e21cc35e8f671dae3dac3d08d8d0ff6280ca0889ff1a7536362d28d3b8c263d6a35ec8730f9e019ca25936114061af47798eef299e16943098ee490e722d469d46bd80ce512c9b08a0312ce24243e78205144a108435e941d0146002ca67879f006a0ae41b983711cb11af61028a250842019ca2589671212583c2cc85ad0b4a280435e86131f825b8c742866b1d8a3abc80646bd91161c4c38c86bd1f625b8c326866d0cd621ca500cfcd1f6a3fac3f5986c92cb0c84c3d82df1c3e380c6fb87d312ca526c71387eb1c2e28043468d8d0b42386aa4dc8b5108e388c69dc3731b45259616f94b726c2280cc3d88b511660a14c368e133092385c2ac879d0f82388c42389318c26389a447cb13064213b4273848d30f60b7c45988b11262223cb598e2e911f156445a871d116613cc389870b11620a144478f631dae3dcc03282050fde507cc3688a70f8a3d5c3518f6f2c1e3d7c69d8902911f019c4b287cb0fde400477d8815040a259c9b089091406583c7e4949b0b3216b4b718ff10cda19ac447560f8b565bba4b2c0670ab222d445988b1050a61b43ce879f0f8a2594b07987d114e1a8cc3c587d941e3beac3cc8b30e2622c438c889f0d6d583e4b288b311623bb48008fb91ffa0814453803d01461a8c4818fe51a774ea47494965916622c44b290011f72229c2d486a31fc9259645988b10b5a16ac7e48fb50d46229a498cb13064213b4273848d30f60b7c45988b11a7661b44989891311a6174c4588a730ce1a0c4b294b98b4a16ac7d84965b0f6363470b4931a09e22cc4588931113e38ba498c9651262583a4b2c8b31162227c77d493188c2081449889f9102a3f42498c8b3116225944b38931121252e40518683007a229c7e4560f916622c4c3c4d3bb0f6413c589832109da139c24682df11621f2c69d8f631c063b5c7ad8f730b4a583c48094112a4a161ab07c2050b4a002c0518e3f007a00e41b88f571d4e5fdc7b7959514065044b8d95871ebd34ee3e5987b209e2c4c19082df1a761fa48008e2f1df63f842d28815040a259c9b089091406526e00580a32b2a399401c901306e25fdc7664d3bb0f6413c589832109da139c24682df11621fd469d84611bee3bb44508ee50b4a1e043e588b30e261c6434186b50b0e26c44db93a91412565477b887f0cd6193477087a52a0134ee3e5832130f60b7c38987192a6625944b38931121226dcc3e86830d6a583c7e88ee51c2e526c1028eb5297216642d58d3b1f61583ec3d82df0b0e16646c685a51dda6174a4d96e30cda3af26c6c59930f60b7c70f8df70b3a526c7098df31a7719b4b714b1389da139c246987b05be13c438987190672583c58987cb0fc21f941e186bd1a763eb47b98f931df6404423098849a77413c27384ed091a34ec6c6984389e2139c1e18f7f1eb6621c7ec4d8d89e2139c1e188b130863b5c7b584650d1a34fc41c8d8cb087512c2318967136e610c7798d3f071e3b6a69dc4f109ce0f0c276848d1eee3d4c76e8f9b1f5211a43468d3a962b118c4588d7d1b2a23546cb4b13850a13b4273848d30f60ce43dd960f116a22ccc36879d06722c542ac84ed09ce12342ea8b13311a623cc48ce2f1fc2167c7e4588f9632118c2348edcb11b380c7ad859f1ead2cce7a98edd1f3628047d64b158ab213b4273848d05be2c547078f531dba3e7c7cd8b331f2d2c5638987190ab21af4c468ed71eb63d7c7b9868708ca2c52c46c5593116623477d8ee92a5a3b92c46c46116312cce01e80bc96271c4c38c85590d7a13b4273848d11622c4c5998b3f111a3eb47b984611df5622ec458e1b1f9a167c7da588bb116384c2d18fb0b117166c2d48e16ac1f22cc458960eaac71ad44504d8b9f3e16847cd4d6190b23dfa447cecd1d5e404a439d86710e63b5c7ad8ea71ede119434684331ac121ce23188731dee3a7477287a30866217cab194f290e720544b289e910e61a347ee8eaf1d6921ce231949b1b16358444788731d9134ee1c78d3a9d0b1f1c7425889b0e23deac3dc31f30f62164783588788c662161c78d3eb10716747895881949a0e12c3fd87f0b3a16847da587f9f9a169c7d8587d91622282c3dc3271e3561e644f8f72b0ef1fbc35888a6b0eb3e6c03a8f52b0e7184c7b5586d916a22cc14285570f8e1e72affc559116a22cc142986d0f3a1f2c3f595ff30e3213c7e0586f909e4012c36c7c10f8a61b43e988551ecd61b642a95952011619e3e887d31eb5618652692749ce73c0c7838e7b1ce561767e88fb90b3e387ac2dc7a50f463f12c2cd6e30c6a5bcac2bc7df05c209049b183beb0ab0d4c9fb510786a6441ac29c07b009e0c34062584f8ee21a7ac26c1b92f9e06fa5f7c82310422fbac24c7a50b3a5222c23c50d04b561163f087ed06691f6e34387db111d610e039868d0b1161063dd832106e60aca8fdccc105fe0bcc8fd58359cb660ce3059464b027061c10a9686ae671d6c29482769a5f071437d849f1a5d))) (q (ReplayFast.packedGroup 6 0x1f1c45a87f50fd6398413292748feb61b43fa89332009398677a986d11661fd430d8e991c7f112cba54e359ec6019c7c38ff92996259c48495831caa26dc3e396d9288a3f4269dc4491ca52dfe15383251e352c66b8d980b07092c563e38b152db2395258ac4f109be037c4998384911f3f940338ebd2d5e562a3fec8b31162227444f868308ba223a15cc06702865a8a153c2a71e360ae4785987b06422c643f187fd0fc22c545bf4cb39b0212846cc4b7f916236f4599c8d11b7d2c5627684e7091e0a143dd840716665b8c58a98431fc12c5627684e7091e137c2d1854516fe53c433584551a762c547a78ea719663dba69dcf931d9a404c659c53b086635925bfcff1162a3d7a599c4ed09ce123c26f988d3122151458a4b19850a1eec45a88b30f3a22c4565cb7f11a22de2447d5cd28850ae61538f0b057261ec1428e1f06421eec565986d111d2b2e7018e0b09e2139c27687e30fc2123c71783c3310e389a447c4071c2e380c45a88b311621e744478e2f1596622c353889c95971f7c03a82df116622c444e94d3113d223e70184e709da222c231848f1631101e45a88b30ab24f0a153cf0b057261ec3fb8339080e0a9c7018e13111e385c565806d0c2a37ba589c6251c4d055e0ab88a4959761ec4478e170fa60b7c45988b11596280c9b0944b2a6638bc22e9876959761ec4478e17010e1e9476a8e1b0d4a2b2c717941d0b32526cae78e26959722cc4588b12911f0b7cbcc42a7880e61ec3fb833905be0a9c0348f0d0b4a1f444478a278b4a01a4ad742a7880e61ec3fb8339054e3ec430987cf9f82211c3e7488fa99e1f3e4398fbc854f0b7c3d285ab054e4ea450287fb2e2e1f34c399866854f0b7c15c8f0b111e1f3c2d587a5054e2424504971715950a9e16f82b91e16223c3e785ab054e289c5998f6f1d223a9a599c5ab0f4a22cc4588067058e583c22e820b2df23ad4353973e854f1e9401e85ab2a02193416f82b91e16223c3e7828500b205c456580672dae0b1cb07845d03fa06f41538f13116a1c7427987130e161564659941f0d4a3fc2565c8b311623d6c5998f728f9f16ac3d284e709da222c3e7848f0ff6281450193a926c2541c7ad8f6f010e3a4c7488f5f1d4e1a940b8821f03ed223e2d587a5007a0b7c45a88b30f8a2b2c3e787fb140a280c50493a926c22424a8085672a0e19342f28887054a0a7c22788331d4e3d9c105888f0146029471f80630282229473c4acb8f8a16ac3d288b50e3a22cc27987130e160a1456585590f3a507c3e587fb140a28249d489092a02289c326844f110d2b2e2d587a511663d6cb8b8a0527525404326887e944f3dcc76680670416583a33ac559283d101e785987b0fee0ce45138d3b159619d415c8e3502e20b7c2038e611cd21e843d18873201139a601b85a52e2e524450481fd042224244af958f00fe3a2a33ace350cea6092730d87b0fee0ce47308e689e2f084478b4e61b0da1e843d18e6120120dc43038c7a9cd30b7c785987b0fee0ce45138d3b159638d420385a528d9101e2d2986d1ebe084473480371c7e0dc472997f71ede28b45018a0928222424a8880a51ee605043f48f6b2a2e39e430084069cd33d7c10896ef29220dcc3d197f71edd38d616f8e351d4e00e443996ee9c6b0b7cb7c85a530da0174c3c80391c6a3ae40b283710c0254b44528ecd1cd21fa454e8ec4b04b1f1c459887eadf308441058eb8addf3d7c7b382112c0b1e84a484acb944e34ec2d280690f8e0b7c4598acb2c0a5bbc7b75605b0da1f2caa5d46b2b292b2e69d8a2730da1f1cc3d87f706723c2c459954b0fd25bbcc3687cb05be137c27698251596394c1b996052df161e62d2952a9c6b00dc01c8e34adf34034b7c8ec4ac0b1694b0288472011609633685c92dc5559603f895eaa97289c69d85a530da1f2c78582df2a9655948099605ac0a5652ab2c7c711665bbaaa5c5a505be552a69dca270f8e61ec3fb83391e1622cc70198252dde01d4c36987b05be38ac3d185c92dc619343368df3086634ecab28e2eb04b61ecc3682df1c361684a968e2f1a771fa469d57e180ba6092513d86d30f61fdc19c8a271c2e1fac69dd49b1c4d289e16f8f0b30f61fdc19c986d0abe21cc69d8f5b1faa019c3d088471fb21fa47f0941d0b3216b4b718a010cda19ac75a8a271fb934eec3687c70aae22d438e84f30e261c2c142941f0fd634ec8088e59908e49d269dd86d0fd6157c69d90051ed61e84033941d0b3216b4b718a011d0a19ac7628a27201934ee3e3855f108e34eca8396d90b6a259c72c96e3121200dcb6b8fe71d0a19ac7608a2720115b5e2d68f3e9e43169403395ae96671ac4589c7ef11390ae627384ed091a2c4c19082b91f462ccc7d688b3116221cc9c789651f4934265168f9f108e602c7d24b33b0f60ae47078f5300ce3b7458983211f460b7c26f84ed296e259c9b0890914062ccc68485990b5a16ac2d28f9f1f2e3e6c7428e532e5e5b8a684cef51f565fdc75680392dad2cce589832105723e8c16f987b1c1e0dcc7d28b330b4a34247cd4b3391162ccc684c61312cb211c7d4488f806e1e8468446bd8bd6159a15ccb13064261ec16f88b511660a14447888b12ca1af47b18eed00ce541c102896112ce2424c3c8fb90a9e00f4051809d30ba1564512842130fa0ae41518f210f39) (q (ReplayFast.packedGroup 6 0x22d438e84f30e261c2c14286a31f721f1c4be96e316fe507c7b190010026072c7fa80110f523ff433587f51fc9004e50082a5162a399a008c6a31402062c7dc986d0fd63fe43898559050a1c2c45a871d09e61f1ca0f900116fe3d8c3e582a51cce0d2c2cc96e327ca25f44998a3d1fea395440780131fca1fd40088ffc8feb1084152970108963af47d1877f841a2892008c03704fe19342f284210e3221c442f957710f211240088fa3012e2892009c6a31402062c7dc87c70b3228f472a803730da1fac7fc89331fea203c1528e67050a2dfc7b1827f0e26156438588b50e3a13cca0f90012dc619349f285e50f9625f4210834b1d0a19ac75e8ffd10be21e450c8a23002227ec49580970025004650c8a1d13f6243c00880ea8d47062c5008559116a1c7427987130e160a1435187c730da2dfca0f87eb109a214c3fa46a38c263f04423884f0b2b3ef42b1c8731ef5157e0c58e130b3261b43f58e27054a399c3e38a011c3e13c426f8933147a526c1c2418b8ab222d4459828503161e742ca8285116622d42ac818b0f3a1fac69d85a70b5616642af8e272936213c705455f850a22cc45a85590f3a1fac15284f109da1c640279157056a157ca56956b02f600cc07781268abf3fac0b3884f1f05105eab5822d08a9062e69d85a70b5616643e287c10f4a153c30a818b00c2021c044807d1bee380c70d8e231c5637bc3e986131c4e203c1cc82c90ac638ba164c27f10be11a43bf82af92d20b220c5c7810c2a1f143e087a50a9e157c38e84df0e161c642cb8613082e013c02c8055055e386c7118e2b1bde389c6f9867f04c637ac30491730d461f3440786550bd6033c6fb8e2f18e635b45a0806b10be062c3bf44178f0218543e085971bf6156415284f10e3a137c14291571876031c0b380dd070a00cc20b82b09a77280478d4a9184fe108406381fd0a9e13c438e84ed0e3205740b18e8f1caa0374036803322d605ac0bd8ebd002a52b43288fe494030a143dd8406889f55345488e5a854b113c14282a516fe1f04184830f14023fa47c34a01850a0a945bf87c11402215473c444f889e3c4a5bfc8b5116615648104b139c5619dc5154a27808621ba227d87b089e37ea50dd6e30cda5cba227c44f14030a941878f1a92635564051444f854a0c2416f88b511661f442d2844f0aae1f1ca1b8a2704cb22d4a678931109e09948024931916a09947c5458580d251aa227c2a506160c2422788591eed113e03482df1e1a24c47e2844f03fa084410582051f6a3ac4770866f27ad113e4988fc5054a0c247bd85a50fa201a416f85851372242c051800b10aa00e47248fbd1d62113c1be493185be16943e880692a9520ce45988b10fe222723f7c0592dd5158e45988b10fdd0a9ead78a2c854b3c0c16f987b16fe1f4c15282a7063a382c4198a0326c239ec6f78a0108ba50445028e611c561e8c4988e1b1436385c2b185990b4e384c3be8d3a8ac738ac22e8e3f1c5e217c2ac8e1b275209fc45a88b30e161c641428b1330da1e7470986770f82153c3278e2313fa375440d85629627117471f8e2f1c1613c427387eb0786389c589838f0b1e351a71fc8b311625aca50dc8b100ea1684a7394432a4a38ba498cb7f30f60a9415382df0fa60c74705883314064d8473d8def140250445028a1b275224c471794b71bee38fc70b80752d0a385c03f82251cc238ac42f87a308ba137c38588b127f237cc9a18ecd1c263bd4a21888d188e321c0c2818710f13bd62cc93e50c561bd2766c59d1d2138fe35286251627382c27884e711620f0c713838f1abe22346a94a01858653cc1c78b131c2d24c6498845d090652746fb4931916622c45b1938f1c2e599c7134833854a61ec4198e130f8e2dfc3e982df116a24c4a6782651c4524c6152987b1066384c153831d1c162dfc2cc88550efa388a419d87b054e0c741528e0b16fe0b7cc248e17109e24c23f7c7ef0d462272152cb7f054a20cc2d28067284120ce1529361140625849d48b7f054e0c7416f88331c7e39845008f7b1f063a4c7c84a01b0b65c5c2d685ab109e280271fc8b31dea38fc7664ef5916638fc3e98f4f1a763bd42da8f7e9e9f544c3be4ef59a7616d442a8fd49a771f1c27884df0e161c64b718a3d0cf60e1469d483396fe0a9c18e883300ba4f0a73cc61330dd20ce1538e61054a4d845018b7f0fa60c74c2d82df2baa3dec7d8861330e10a960338b7f054e0c7416f88330b5a16ac2d28e791dea0a949e18f7b1f62532c7a753c3b01621647bf8fe99f16184c4238f8e9deb3fa477a8f7a9fd3532c77a8fb11e9f184c7e04ef59ca62c6602e84f109be2c62766c7a10f4640244998fdc9cf33e0ca658a0090670a9c4598e3f16fe20cc73c8ecd00ce0b7c153831d16fe20cc7838a03299639ec7e08e830c4a580c7d84ecd854e0c745bf88331e0e39e4504890918da00f41f0981a9cf3616c16f97169cc322cc71f4833854e0c744198f069cbb2404a089525288520ce16f806729962dfc73d986d1066280c50489092b0639743f58e610c363a1a730cb7f00ce56bc4194e5d8f8e3974b6c96031fb120ce16f8067299661b43e3805d0aae2dfc1538325063a61ec45a871d116613cc389870b050a215473087e9283e40147ec980b0bfe3fac4198a2d1fd25d2c8064e6190aa019ca658e7b30da) (ReplayFast.packedGroup 6 0x510c17589b11f0e4ea41b885670bd63952718c5d703b20322689d00f1a260bcc3fe49a5925615f400882a511661c4c45887191f6a3fc47308fef134a3ae456c8781113a515c44f49a58afa22cc38c88b10e2651647af89a51d2133466748ce310ee33426f1c04f0892089cb6081bc9b4f0bcc6734da59fde105e3e284169b17175c6b6c16730a5347e24782ef2809322e7ab8f9700ea5072495c92b13fd289e1b8860893ff062c78d492b925627fc429900510e621647c749ff90b2186c4ff89b12752289c6b689b7141200442ca8d1f2e2e5074179885318e6322c7c54a2780220a9445a88f50f8221cc41585e510b2390c5138f7a9adb0a9403480731ad927fe00882a513fe56340348d6d80de3a2c6f78bad1cd9347e00882a5116a347c7bd8e7d00de56344d893a910a63e2c47a87c11056390c2f28a269a3f21cc6658d1390a63d9a665c8b511620ebc8a64c8b90e6059c7f38fa50bae5392639ce2310e6382a2cac7a50f4216525d6c04f0bae52b25abc5d7162b08b42b2492b909a24aa56cc0592d8d288e7d283071c4524ae0c588491fea21cc4288f868acb059c064455f85e63dba0c5c18b0baa157c3dd857d00220a9445a88b30e26139c38588b109da1c641428a231256222c35984170cee2d042b28fb51fde2c5475c96c91f3e0c0467d8cf315b222343ce8cdd0fce123a58ac6551d22268ca0889ff1dd22c54678456583161754511892b0abe1eec20b8b410e2615f438c888b0d66004415286872a2226c44da93a913ca2d5c2b28e932abe3e5cb648eb08acb0a942af892b0e2615f40c585d50e32222c3598a230f76105c5a0868716ae54444d893a900223f147d585652d9219447644b57860233ca2b2c03d2bb6159452485e507d12d0638c870b0cee1c4c2be888b0d663dec7c187f51f212c5617583011ebe024c7cf492b9446062c2ea855f0f7600441528417162a00f449595091f2649d47f8901311ea3a4c732983b135a05247b9890b30352c562be88b30e2622c438c8f7b1f921f8ca2c8b151ead24ae3dd8a23054a54244954b1585d61ff2495c8190316175438c870b0f76105c33b855f050a3e4c7f890130c9e2c543f0884b12552c5645a88b316ae1e72511c18b0baa1eec152887310061f8c20b8a2314931c6438586770e2615f435990091f7a3f9c3fa92749447062c2ea87bb0abe21cc152941b10061f8c424892a943b3a4c4c8c9a312d350447784417854a22ccb808416925700441528fc11fd64014808803d0f5654444d893a9298a3acc80697011d89243e67588391995157e3dd855f07d218a40c5455f8abe1eec2be82a50e3a1c4c2ec8e6302d6076483f862683b313c426f81d88abf1eec2be82a50e261c2c38c8e130abe38ac40488030baa1f8c33b8e1b0d6638bc3fac64f0d471a1c6e7455f8f760a9445997012d4a105eaf4887e87d322d44154011802216640c5c2a5101105ae3f0880481530a9438e870b10e63fdc304401180223c6a009d4b91c2e167470940118022004c78985a51bf5004e0088599054a13c426f804f002605acb7882b112fa0adcb3e87c103163f447ee987f015203240ecc16302ce0e12054c07b30ce01e47728f5b00ee3a1c38984e709da07f4054822d04523e6c0ec8eb483170a940b5897d009e5bc4009807700f201ec2cc83e90d46058c0648f0f09ce13c41e0859d0b363e1c7478f631fca0e34116818a87d30044152816b12fa013cb78967d002601dc03c807b02ce0fa42ce8f1a87d3166406481fd0e26139c2768fb91eae3a0c7708fc530ce61fca7282291f2e3ac40ecc433082d05ae0088599054a13c426f816b0192058c0b38f1303b2167478798811ccd0766008801300ee009c38988b50e3a22cc14281d91e3505ae00980770e26009c00888b50e3a22cc142816b07d23f440ecc7bb03b21e721f4c01300f20044772807b1eb601dc74380a903fa1084152871309ce13b4c3384171f3608b41f4441784f612641788461091a2eb4645811d1b4d05ae00981fd084201e403d816b0b4216742af8499121e1fd426f84ed1dd2105c770490f89be13b47af8f57082f08a420b47f588c20bc46d2455f89be13b41f4822d04523e5c20bd4bb08a90fa600885990e161c64c3f8d8b2dc6152c68f416b82d63c6c00980770022166438e87130f7661420b5c01300ee1c4c008871d02d63c6c0ecc7e10c4d062e7768f6309ce13b45248fa282d7139c278801300ee01ec1e080a9004e0a9445a88b3050a1e743dd82ab1f0e4e241e84013809e00442cc82a50026155c3c3878f056e05acc3f88051fca3f442cd8fb882d71664063878f09be13b420b94a9002b3c6cc4185571e1d004e2cc82a5009e0314278871d00265a040ae80dc80270a940278599018e07f40628011116a13c438e88b309be1c4c273870b09da1c64142803302d6004c0b3968102ba1a8c210916b02f608840ec8de31a2606541c2879d2f7e2934c3f80151f9a3f947c18e311f6a3a2c7cf8f5f0fc20fa402180cf05d209fc4c8401583163d6c7268e871f623ad413f806d0a9e194400a418b8b3639247418f571ef63ac47cb803f019e09fc1c682e9132100462cc82a50022157c8ab81670b32062c008855f1a760a948ab86130c5a4f94c4446a3854a13c426f82b1056e1f041c24013a95a55ac0bd4011831628042ac8599054a)))) (q (q (ReplayFast.packedGroup 6 0x1a8c6f08ef714065044ac3400d93fe122c00887d1001a3c322afc4550866334a245c0010d7e062c2be8011054a22cc2b185dd0abe3ee470f80690da61f14b8095e91d7a221c406820d0ca2112c11a954f1f464004177848b1ec51b4e0c5855f1f72158c00086bf0afa1774008870b0e3219dc5158ffc8abf158c2af8e1305e60c147ab8f7b19961f3a2afc7f50316000435f8563054a22cc3fe855f0f8a5c0422595e9110d157e0c580010ac61afc2be85dd002222cc38587190cee157c40c87c110e61b4c7158c730c9e0bb45978e03303e213c71346d3860a28ac7c8455f80021afc38c870b0cee062c2b1857d0bba00442af8a2b1c560c147c8455f80021f442b1855f20122874711455f80021afc38c870b0cee062c2b1857d0bba1b4c453855f1c55229e008871d0e16193c6da8821103e34645138dac8da7000435f818b0afa177466586bf0e321c2c33b86d3002228aa3fed3191c1e21cc1798a231ea6211c6658fa88feb062c00086bf0afa158c2ee8011054a1c743858499060e0c0c98c8e1318e621cc3fa87c52e023de4af48df30c1237ac32885eb1b591fd670986bf0afa177438587191625158e00086bf082e158a004c20f0d0e0024aa745638316158c78d46a380f2013c15284df0e16086c492898d02c609822b1c0010d7e1c643858677009e004415284f109ce1f44c2d85631f8a1a8cac38ef70fea20ccb258f6f02ce0bb47c847f58ac61fd2351c01113624ea47598ec90d461fd67d582f106063dbc7c888732bc64024369c84720191a8e1528ad90892378c3e081d92ea9158e00086bf0e321c2c33b857d0e26158c35186d303861a2435a87fd000200443e887190afa1c4c35f81c30d6a22cc27388b109da123445387e90fea0bc41768fa91eee211c4398fa48feb3d4c7ab864f04111b4e2b180010d7e1c6438586770da63c0c1788f0a8fb73b5c1788edc8da7013c0008011054a1b4c3ed8ed700ea0bb476d81671bc63a7447389a08fb7013c15280790442592c31880c68da73b847ab964b05da059c7bd46a38ac6616c00086bf0e321c2c33b80110da61a8c32786531f923b847588c8b04421fba351c5630da61c4c2be80010d7e1c64359870b0cee013c15287db0d463bec7b9964b05da059c7c947db8e2615f435f87190d661c2c33b87f51b9e0bc43438f728da7000435f87190fa21c2c33b80112b0e26d44f486d30c9e24aa369cfc91eae217c23487da8ac700043e886bf0e321c2c33b8011054a158c3699587136a27a4495864f0ca63f24758885f0fb6117423295431f2e1e0456c492b8d121c4c2be86bf0e321acc6e746d38e2615f400086bf0e321c2c33b85630d66013c15284f109ce1b4c4198efb0d0e1ff2419c07b2c9611fc0ae8167032a3eba3fecddb1b9e21dc32786531aea112475846d380021afc38c870b0cee158c3fa83030da61ff23fac7130afa1afc38c86b31f5a1fd47cb47fd96823e4a369c0010d7e1c4c2be87190d661c2c33b88732bc6292442390110fea3f022b1c7d10002004415295b30fe2122c2b195871dba0c0c76d95e32b763bcca8b8e6c8ac70a9438c857d0e26000435f848b0d6a56cc00888b1136a27943fe88330ac6193c36945639f2e3ef4181856290671f4442388551066193c7e095e31ef520ce1048f0a8ffb0a9424595b31dba0c0c3fe8edb108e578c77946d38d12374446b86d28ffb3b6c4398eee84130824b26400180220a9449587fd000227fc4198fb51f3e2e4418382f10606386c7af8f8310e6578c7f388471fd52e467cf8ff10f461f44aca8a0514064ea49b094111d9a161c75c8e1b17223d7c245967f1dd12e4603a8815058e510c7748b5788ba1a0c5c84833854a20cc4588cfb11ab234467c48339066175c4ff87fd03164c644398853144520ce3fe84df09ce151c00888b11b7e36f446a8d988b2b555c7d2400193fe1ff415284df09ce00043d285951f2e0f3418185450a763382000c833140a280c50493a9121236940008f288b0f1f447784001a8221ff44958011054a0a143e297010b0e00047e48f971d6226942eb8e1314eb01a401c820b01452696a0888b511662b3c3ce87f1288a3d5a000c7c5002222cc43f864d0ad20004ac648339b4a1f443fe8011134a1fec2c3c2a52e021f143e887fd125600444598a751f5a3e5c756804710fe19342b489a328222d5c74488331dba1a0c039858696af1f442be8011054a139c45884ed30ea3d4c2c382f30d06383c4508bad091929d618382f106063c0c15297010f8a004445a88b3050a2d5c7178df31d121fc443f88331bee1e7436e86df040229d25abc5d730a6059c78349a580223eac3fd830705e20c0c7158f6f1b163e423fec92b0316004415289a51cc2344c7fe90131c623dbc5ab87fd0fd221348064b5785e60bb47158b571f21344e4958d131e6138c645988b10fe2120444f4d13934a062c00888b5116622c46898e310fa2399444e889f0d061a9c22e84811cf201d47249443108a26e41c582ae9cf33d5c7538ed71d2201ccaf24e658fd22694008818b1a2638c4724c85910a6213480288731f1d38c67dc8ebd1d22268ca088e310fe251147b14e31916622c444e889f0d061204a218f629a27062c00882a5116622c456c844904565d543cf87810f82131c44e84810d0638c46898fb91c3e3fd47b1803d0ffa) (q (ReplayFast.packedGroup 6 0x3ab47078039050608343e38557002222d4459806904ca3eb4a88954f1372193448596f31d96028c2ff8f53144650dc4b24265854a0684b80800112fa112c756828330da004445883e883170a0c152800112fa06842259701039661b400898590c9a18ac9f285cd0b9616d40c584851d5a3e947d18e0f1f360834034954f04ca3eb2242c64d0ed21084242855f1be6385c71180091c5e1fa44238e268abf5be418393691829121675e8e1f1fa2083c01c80692a9e1b6480089e70fe2242c79f8f6287d31fc47a98ecb05e60fa2141c2830c56157a141c00105060044242855f854a0684b8081cb1d7200044be844b1f3e61b43e5801127ca17342e585b51c363f947e696f900720c1c03496b4890b22c42b684179b760f8e6df88d31b790a0e152800112fa068422597011166137c27683e283430a9400081cb03421f1c56c870b0e3219ec02e93ec834300040d0805d0f8e4fb20d0c1cb000261b4152897d08420174008864d050617342e585b50342383c7d18f9f1f563e6c3d180690abe3eb43f487f11f523d4c1798f211a1109963f489648343000414185b50b96173426f82a512fa13b422a81a1035a19340e5986d0f96004420b87e90fe20994c0e8f1b090a38ac70d8e171c4e380c3d1820905e22a746fb95651bdd121618387f1182a08441028fef1f9a3d7c7288ee90f4639a2132c00130da105c3f887e90506172c2e680112632099471a8e1e84cb000414185cd0b964c64c3684170fe21fa42da87cb0f8e0044242826514064d842b18f5b1fb238847bf4563800261b43e580110b0912162428e16882f000414185b50b961734152897d09be13b422a81ad03961c4c38c86b30ac6105c98c8c1519e63c5c7178e1b0d0e385a2b1c7130e321acc7f28e1f1fa2400410886871879105e1e681cb054a00044be82830ada16d42e684df09da11540d6864d082e0c1c78b8c14882f1c4c0e587190d660004c3687cb054a25f42108c731c5638bc70d8e170f42217c2a8868710f237145ad8ddb082e2862141c2a5000225f426f84ed08aa06b40e587c71cce0044278877d147a0e142b282830ac616546738dbd060e3fea2cac5951f550a0e152800112fa137c2768455035a399c3be84f10f8e28f41c285650c9a072cc3687cb0842004450087e10fc61f9c1418e0f1f363e947cf8fa91f5a3d4c2a8880f2a2209fc4d88fab0f52217c4fe428389da139c3f187e7091e22c43e782830d46335c608890f09420fe466f47cf8e261c643598e031c5e385c70d84630d0e35fa351c7e70fc61b4c17780691ebe3dcc108954e8ac7137c2768455035a3e8c7f28e1f042230d20e5c2a5000225f426f84ed0396172450d41cb8d4600040e588b50aae22cc3e3943700ba602c2b146a3800261b40e587e71e35072e00082a51cce2c64152800103965a5c78d85c90d462c5480746a3854a0004b4b8f1b0b92072c00888b10d463d9c17987c599d2234467546a3ad2e214c78d4563854a00044be844b0ac6213480288b72019158e00085c9002236f22afc85f29ce514443c44859c16380c71382ed2c590fa6480982b1cb90a0e3f087e30fce40447f58fa91ed6084451240a9845a031a000c001050620642af80a9090a3f4470f83e91096158a242c2a50f76280470b85d91cc605ac0ec84851fb102a62af82830002004415286a31f623f442a787ab0f7602a4b648e611d6a3f7474889a310061f2c3f087e30fce3f647f08f5b101e217c13f89fa8153000415284e709da3e6c05487e30fce3f847ad848f05de4f62054c0010f8a3e6c3dd8283054a22d445982850f3a02a456d881f0c522b4a054c2a5050a22cc45a87bb0f3a007cb368031005a2aac0008fb106020bbc7bf8f5b0152502c7bc95c71d0e39341fd85eb0286296a3e2cf9b0f76004415288b511660a14369985f0f3a3dfc1808ace8da73e6c27384ed0fc61f9c7f08d1f1eb51a8e69d855f8abe1a8a35ec07917c91a8e0008f130ac7184c792455f908e0a0a242c04f106e0a9438e87132ff90fa615284731e0d0a0e00082831f623f5415288f51c9a010c1f48fd110e635821f4c8731efe0a9447a8e4d0f82004445a83e90bca368c1a5855f1c2e158c7ad86290909158e0a482eb00ce606c4818901121a4d844f594cb1d0e186c7ec455f854a6192141c011054a22d445982850ab228041418fb91fea23d43e088731caa2dfc3ce8f8700863d8c3e587eb1ff20e3c2af8e1f009e01f42e0915715220ada2afc2eb0292019cb54981a8507184c6c68282891753149cb8de088e717040b3915685070a9427884e708e60a0c78382ed1e0511cec448011050a11cc245986f0f822dfcaff448b8f4a0044b768f8e88e700441528a05275211cc7c588f51c86010c43785e5031511ce5019361050a213c80287c116fe3dac73d86151d29105e40d89fa831722d4bc7400d80861af2000c0010d7e105c4ff87d10916000435f818b0afa004415288b30e1622c438c82850cee616c0068fc50ff6280c503936128224f2cac38ee108e6194c75886a30bba384c66895111fbe10842248fc90d061b0c7cb89a5095a1e04ac244739f8a1afc38c870b0cee004415284df09da338c2ee804f0d463ac4239855f1f2d11ce27884e71066592c0ae81671ce500364ff848b000211cc35f87190e1619dc3e88011001a193c3288e2b1d92) (ReplayFast.packedGroup 6 0xc1417690568f331a3492a479593a6271a00ac01513690f1e1a083fb078d007e3b0801e8f1f1d64463478785f62baa3a5c5311199156e089855a8e8b1a3491445598a4a1562342c4b12805179e29383f9272915769119279073245a22adcbbf2cbd156625896ba85eb148c70c402da4fa00b417a82f905c24ada016c02d05c64aba2abd7b10195005600a888e8a6708b411086b8825713c42ae4015802a17d456540318a7648fa016d2a905ce4b3a013c74b13b9007e0958532802b00543b1801f0d0a00c400a8027005a22c43168558806318cc013c685005a005401895f7111e22c43ac87710f2a1e1c416855b0aae4de430480271e3d15663ca8787105a1d145248027944e2bd44118b4c803f1a14016801500621e543c787870ab2009c00f8557105a1e64afb8843101a2dac39c86e90dce2b4c3ed80c31002179a421c55b0aae60223ccc80d0c662daa342c685002900b600a802d0d0b296c447402d8d0a00b442184030f31210e00a868526ee1e6654c8b6a8e4702ac3918f048d0b18cc016c0150062210c44789b50f32142c3b1852b1196286c013801f005a4ddc2a38401167e0304b99813f0c5e1dc431587db02121a146fc8b1d14b1286e371974d29a9179e58185e6936b26d456d8b26936b237c5bc488f96d6203646e8b788e47215478c455d80020e0200ac0310c2e1574447862f0c561dc4569872326f21e3c3c388010ab20052391c78f0f0e15642ab8aab30d255d4342c5590aae2e422f3d86b1489004e009985c8abb18cc44743a18a060e82215c4bd0a8900c65128031111d09ae28685428063203459c86290c3654d455e8843187a2bfc018851f144a2dac3a6823f0ec61564a9a88b10e46155c50d8a810c6245748ad8e7104d625244a6891f168e2d7c53186852e4e179c4c940318ec6210ca9a8a2516d6156440685570aba1a0c35986b5118a00c4a3081fd11c62a048ae915b22aa510c59289b52f9e279436b864d0c9e10ac8b34c3d9086186ca9a915f1503286c3188aff157a04745314031944a2dac2ac8031004e157454086b5113207c2607c12b2a692f9639589dc953323744718b268e471c8c54c824326f12eb6be696da926b5a1c0c38934972360fc6fc4b858e564d2a4eec76d13ba0d1a4a3c9470ed92dfe28f94fc95331cac3938a9896e7147cbd94a8195021b1c5af4b6f8002596a32dd6db13ae196a5adc2a5234d2d0625e80ca88ab142422a4b3f8062009c241951886cb14dc1b24b3ba48e1a349294b2f8b3e418a595d28f250a0bac83d4b199bea3b4a22ac41509621152589c415096214942464ae9abea603256dc8df16492b4e59587950f0e2cec415881f1e3e1f6c4688b3e959f1c543b94aab804e007ca298006952314acc264a5b84861cf43ed4a499e3e4de2515d0fb10a643e2513c81f10422ba2512c62f1435288e1f491de943b1d5435a4a1b901a2ce250cc5292e112596974928906b24462406c9651432168440685990f1e1e1c2ab8801249528662ab880d0ab2491a406c9650b36169c2ac880d24ad280639e877293ff1eb4c2a49e986a60efa4d2c35330ad25964b2880d24c125964d2855712c9279e30b8720934b156492a498ba4c225962ce924892570d4489d490fa622168c2d685a92625239e2cd85a12151229e0249416911f223c5b788d116e5223e46b88dd1709221e2d390b290f3492492a859f20c121ce30d90c0906753a492245338a664d7240dc7570e4120362cc878f0f0e20023fec4b52b7d1fd664b80e32ec91fc649f89d30cb11fae28485488fb722c43ac93788f9f19542b5447b8f5a262a23ac47b08e91ea60b196468587118c1c782c28f4306240c28c548eff334c6288187181d1b4e03d95688d47050c04e458580ca161233dd361282257eca99459580d200eca1645858076081417d80a28ac7033c0a18f348abf019cac1942b001913ce9159061028e457a242c05126c900363d5800c87d30fa48ee868b24bd0fa6344868723cd0a9615291a30c9e46ba152c6530ca24942141c6792f2e19ea132c16d283100463d680108397174c3dc8a2883432044b83882a831733d43fc8dba80230d4c17a93f6801301740008e6b2e09000600083e90b6a072c242826503160a0c152800112fa0684b80986d0f8e017400893ed084222c4326800919ea076667d88d319f1002618382f11be6385c70180090fe238ba0e5c485054a00044be81a10896072c733805d00221c4c27384ed0b9a29340ec907f30a6455c06296e300f2339cbc5848d0fb609ec6dc8d8103a2328a242c18b0002004445884850b9a105a242c26505060a94000897d0342112cb80842130da1f1c2ab8011116a1c7427987130e160a14242855f14022dfca0f8ebd1c3e3d8c3bf90008abf385c7e885cb0da5121600084852dc6172c78d448584ca0a0c152800112fa0684b8081cb30da1084008864d07d2172c75e8e1f001240043f88f6305de223a1f4c18b002222c420b426585060a94000897d0342112cb80986d00223ab41f48e0f04ca08347d18a010fc61f9c2e586d31f5a61d4b71864d2a9d0fa614182a5000225f40d0844b30da1f2c733805d0022173452681d90192455c06296e303fa3e6c03c864d2c9a3b72132c2a5000225f40d0844b0f8e00441428e0f04ca3e6c5bf85b51b4e3d4a132c2a503425c04000897d0896))) (q (ReplayFast.packedGroup 6 0x34ea342c5250d0926d639c89b48bb7176c56d46d3862e1b4a3f7c21d0fdd3a1e19698649d0b1edca3d429d88720a72741c0012cdd04ae26f812a9bff00046ff4e7dacd240b2507c2f1141d336615d8cd89cf34a5c7b24a318f6a28c2509c001142514162828f609ce700047e14e7180823d423bdc2fb0ef539be0008f489be31ed46f84e6d80023e72735c5252f5139a628e8fda9a1314c46844e658ebe37dc46546dd8c7e1b741fd428b85120a2c458852b09e9398e29a84f49643237c5904ae395c62c822adc04127724fda1c7c55b2cbe45941c791549cc31464bd28f709cbb07148ed4e49a702488a71ac22d018138ce7808e6f07323c8a6d2c0e316552fbe27f8d1696d71d644664b67a87650225a9c65d28652d2687b90f30b4e43e2595c843023a5d1a585c221045a1ada579c50f08a12b3e3868ace95db38cc875835321dd2b9e0e1869095c7237c5ba4a5397de2d9a527ca5307ea0fac5274a5394a60fb4571446595ce11946d291ee88cb11a423292a895cf4b5423291f8954b14ac5bd402f805e14ac5ba8a6d91a22dea017c02f09be15221e0c8d316f5043e5958af3103e2b9a05dcaf311ba2bb2017c3c1021e02ec5778b0b0a121434536802f14fa20845524ae18b9a175c33e4a6d821e02ec585850d0a1200bc57783c10f221e24143879b050a08b4261888114da2b5c570867d2a6e503a536c7890f36220400e8285005629b40b1810696172bbc1e08289051613d41428efd06a63c12017c01d005e089c0db40bb95de150c05d8285050e00b457bc2df0f221e244014aa5850a2c2c57b8aa4965720844118b4881770f04284850d15ae1e6cb8e96c515422c1c00e828500562cac05d810714da297c0708e489657007401781b7050a2bdc53e4a6d94da0d641aa928e94db442c1a99120821f0f042a480cb0a1a14240878b2b14d92bde0c28af694db1e24143879b050a22045758ad6821f1e2400e802f0f36043ca268881050a2cac8d78a6d24660d4c9064b2b916e2dd257bd19f06a6466a570cb7515c22c1a575cb2b16d64acc1729098878302ac9c283c10f220b7c3c48285050e200ca074ae190ee2d4a1e0ce3515ae143428483c11cba2a821e0c797050e0074144879b050a00acb8e8ae12d8a2bac0838155245e48fc904921d24e60f048b18431071a2bda72ec50d0a120074017832f098651345838a7d030a467c42c91a89c6b14342848287003a00bc1428ad70662043ca268aa114fa2c1c3cb8789030a20b48d5410f850e0a140874ae18f2e2bac3cd828521f648fc9048e352d8a2b84218927296d70bdc170908890f32dac43c4cc1a3f6330490d82e5240d39563cb8789269e144c415960c9ca34faca9840bb81764bc2726c6130d712a2614382851f9e0cdc5444e49a1d610c48784e43885e4e3410793fe951b10349194a6d95c229b40c28a8c963b02e47848b1d065237e271ace3324120d449174e3386b20d548fe4e3189ae1232717caa101c22bba710cb2117df23845ba4bc988265de25e1cbef1786207c5e44e1b91ce429270ac021002e0422707c4152f55380e454872f132537d6286873d2e9e37d49a14df7912a22443ce4df5ae66034c73b48438e9a04ea1fdc58b14810f1e1a083c707f60f049c1884306fd378e3ac852b1195378606f934c9ba31d6cacc801504ed36fe39e97ca8cb71cc40c6865a8a9b071c2a64db9907e20f43ce4dad88fe3eba6d3c03b05ca019cc25953288cb119423092b49b4b47e423191e89b4702dc05880329b1b0baca654d8b8f4a019c17997192c1d03ae1aa80ea81a7034c02980149aff4d7426b82609227018c4894d7183fe2cfa6b0c063006e1a8a69dc7552b891f563a6909f0ed90b0e3ea82e90585347e3f683af08ea0b5a452c1591149346645190751139005600a935e9a2700549d04467802a119a0f5c01503d5077600a81dc9a1b00549ef49cb802a272a0ebc01503ad342600a8fec826f005409b4139802a04e2098c0150261225e00a889699d700547194ce9802a5fe2671c015277d337e00a93c081db005407640ef802a03ba66bc015289d1e7600a879c806700540194cd38aa26042668c3251c29332e3e980670f4e0bec01d8ccb2a663344051849f2c825c5a668c7a729c1332e3e987a705f64f32645c5df27c931ce0ae93da98ab1e8cc17959498a3087c35285b70cda1bca61ec0592cb930e6184970488e70c7c2394bbfb0c65c425c8c2250b923534ab385fd0bee1a825bcc96912012dae5b5905f0b3641725b5c5a90b46491a5afc66d28012d3603d83132ad52d1e0288574967f00ec03280a2967305c410d804d18712c9e38988b10e3238fcab14b2591661c2c38c888111061f0c33c4b03910651e433c4aff87ee0fec0624af595ea208440f8d0695eb35c44118d0c95d71ed44164adb80f60c6cab54ad386265a3a565c0671f952af62d68ce695570eb47c44a9982c25392540c0011bfe0d4c7114a6380023bfa52dc31910112966c07895294930ca42b24a4582c62322513c04d00f2086c0614a258f0222724eec17526f6135c9a149b58c7e1b6c33b44db8a563d7207dc4e909b61142078c01501e203ea447d1d920b607fc8d047a1982a33542538ce08eff1e843bf4843802a1f04c0f423b802a08ec00340039eda000ca13480d8036527a3edd3250fb6418c175921a8fb7) (q (ReplayFast.packedGroup 6 0x497c93c855100de1f5cb688ba302ce440491180c5007e033c13f807923ce0fa40b6964498f749a40c991b10072083463d82df06560c8418a92450eeb483c21786a3a44645a403196d122021a8c481890127c24d8414a829b05320d2c3ba9275058a4eac2ae4c7ba2d21ee4b6885cb02d63a6c880927924be168cb49485d811a3a6c04588078fce3b0a0c9d1b110ba005c03f8077010602048f3906b24be488c0ff803918f6483c0c99235064259b4b78880724d23b342d18eed284a510a403c3210b9e20220c9c03902da07fc030801705d602f493485cf2dc6193477a9245064a201cb7887e1084249e40c996ad299521768d88f2d10ba483c74592231c6e49a42e78e57246a3bbc193832520d6491477ac039158a5b4488081491e8e348c93c4eef90ba483c02e8e3724d2173c72b92351dde49e44448ef3909649d2777c7e1100d02a605492449caf0c844044e379e623cb442e920f1dd2497c745922300ba46c471b906b007208342d18e57246a0c84b3696f12d5e3bb60338f2d1e7e027c922814126ce39ca774c05d0b7253b43118bb32dc5395e42e920f1c6e41ac7968e8b24460bac8d8820d0072019c2d194ea9c6f017419385d318e521768d8885d2446502c91a96d10c2a172c880925f1a4e49a404e906b06360144639409d86a2011417b8149041a01a47a5809d24f6240c9f08ec72b524912693c351008a54e483582f7029201a472b8319248a2b14693485d95da057491a815b20d60b94033804504fa1ee47968f310aa21f7c0af96d10b96440430d92791c6e3ba42d192692d2e491477692750f5a0d6414c880f1b4e254c4fd845d08c2504442e91e70c32183c2c48eb90d063a9c777857328664f42777c5710dd218ea776c5cb0bfe5b4c2444ee985ca54aa71bc20b041a4914b4b926898f7057491a815b20d60b9401d87b9002e01fc04191e724be02f493485cf29e253742bc91b124f619340ff8c6d82da58f25abd60324bd2b16108820b24d253c48d842cf95f249ea0adc07702b60cb4b1d428d86a649d20aec28d20d63cc40ae925f1e5a0b3c92986bb0e8331b493842e1909e49e2167c2cf16ae45a2167c15d24be0b8403682cf0c2649e4a65896127c20fb41df42cf80920a3483582cf2202012c036815d24be0b84309816324f21f64a65896127c227fc1df92750696180c08580cd15890b3e036815d24be0b843a09742851b0a34929803b02ba497c167883298db213c22d428d80ce057492f82e1051a49c463694cb1cf649e4312916898db00ec4b0936127c23ba471b89ff0b322f06880943124e92d5e0ae8aed8c2a497a419c61522d10b3e1c6815d24be0b8441989ff24ea2bb4167927095db019c17085ab18da4d8477442cf82ba0b3c92f483380ce1d064a993612996116a146c15d24be18548b482e12da24404146845b8c2649e2146c7d92d15057617080750e8220cc0ae906b0b3e168c92992692da2440469192792996212c4b0927527c22bc4b65927a82bb20cc2cc87410fbe01d4170828d24a601243d9859b24d2057422d924515da25849f0968913fe0efcb5f910124ea0d2c93d860318f65b0a576d4cb048249e430d9168851b1d0472f85e50fbe01d417083cd051a2934b68927522022bb414c8041305a254c8b4936129962ce630d927890671d043ef807505c20f341468b5720d605742ec883324a62934b6892750706440457682991782254c9b083e1058920ce3a08b5720d617640ae857d05c220cc59c9245065e08840644b5780762d5c880814929fd2d5e01d874105c25b4492987b32c06254c4d189ff27ee3aa493a834b0bca20c23a0d27116ae49c43ef82e1079a0a3415d85990b4a16742d0906b24a649a40ae874100a20b3471b807712a645a49b082408e8349c41e6828d057644045ab85990b4a16742d0906b24a649a40ae804b0c020b3470a96512dfa1d04289866d26853ba601d87a71202254c05083ed27ed2d5e3d382e128d905763ef82e102c60574880916906a20104120982d30ae25842f2925327c2397c4f6927096732ce48d883932cd6254c4ad926928224f8ca218bdd0d06193411186f296731f7c03a8b3912c226c4a998b57288520ce92f82e110660cbc22d92690d720fa46724833a3ce0b844194ee58c2a0f12770c30720d53b762eb85cd1b5b49a416f859924a6170492f81671dae488caf192791b5a491417e920f195239626d6d5e324f21f4476e804d236226844d194112b0e545c8f39169075a36b276ed6432c9607f411391e72c9a19448d84edb80f6013c7374ed78fa20b7c17382f1241e49140278ca90a96592c93a927b23ce193cac3964d1362080c9d491b1001a112488083712c913b5676a87d1309256b450191b128221af4ac391e69dab1e94194831f062649149079223141e59ac76a91e71da746c459c8a049d9b01fc04183e89d8b083410391b101a6479a75ec4b911413ae62bb85791d6b17f42fb8eb38cba1c82377c7210d3e1dbc3774eb1807a16a4abe4ead8b525c82753c01b002e07da20ec04f2d1d0f1e3f0985e85730e6415c94a71d4903be29684d90836107407783c69d3b0c1cb7b4a0f80e2283a61cc001187130f60008c3c8f9f011c3e748e78b46239a74ac0672b053a3e3a68f549d170004b674e8980023cca6c6c0012cb934ee0338d8c8d7b013435e4adb8db6) (ReplayFast.packedGroup 6 0x181c044808524be479c2d28d71120617249f094dd059d099602885d1045a5a3a030c003246a00fc91183110c0e46c4030927b297641ac13289ab1ae2563c8f391692b4a2aaa132c003246a027493891b104ca24544974061800648d401f92230622181c04e927123622be44a9892d00c20994137906a84cb166418885a524be5674aa68e5b15f6479a030d1b115f24f84502809d2c6e49c201fc09d24e246c413f803f241e0b9c505806120d6099402b9101145249ec57c895312b62424ac791692c062bb2514c26500ae440413f803f241e027493882e714160184835860723623cb479889ab1ae22e448f349ab920624569f089aa84cb09fc01f920f013a49c41738a0b00c241ac303826524f61f0c33585c90af10996033809d24e20b9c8d8860715f2254c2e4891516ad01868d880450c0e000c91a80510ba252ec19495b7045a56c40638a99159a49ec8b491e700c2440457c80cf04c9282e01f920f0c0e000c91a890520d60ca413749058b32027493882e70576019c2d2925f122a015c30991011356254c9b08905058926ae30391b115f20a6493d8af124e924563038003246a3cb47988a5724ea24541a58359220228f430081650f025bf4b2885f90cce1a7c2cb4915813a49c417391b1008a0aec4f6895326c20b1430989058c2a157201fc607000648d404e92711e5a3cc418e803f0b325b8c333865d04de41ac2d2925f19165b82137c599162900fe00192350c0e0274938803f05e641ac2e894e50c5a4f9201fc003246a01743e3831d056a3cb415b8e731ef24404b72927b0c0e027493891b1007e41ac2e88b14807f1e8c033803f0ff60b1c5018a0908ba4d8448482c501460284ac7838b03fa07fc0a0916923ce09bcab84607800648d404e927123623cb4934860720d616b4482925f122a491449989ab241e0174b728c3924f6488c3d182f3141526ae04e9271000648d4482925f122a491449992690c0e41ac2d691b10f4e0bfc4d58a0b244526ae04e92710c0e41ac17f8003246a241492f8915248a46c4934820d0b5a567418882310b6a3042499c7d30f9a488c93c8089122f0c44aaa4915920a497c04e927124d2181c83585ad000648d48d88307122a483c6658a211c86488c3e6845d24f20ebc9d94915813a49c4934860720d60c1c482925f0b5a000c91a91b11e5a30e491187d31d96242450494cf126649d2482d1b124d2181c835809d24e216b40348905248a0c1c486d59114e9241604e92710fa246c4934860720d608342d68039000648d47968905241e0174b72927b0f46194ca48964f05e6479c91180851cdd24161068c8c8c0f49a4303920f122a497c04e92710fa224143d38003246a46c44868917248a26ac4db8a090ff60b9c91195e324f2211cc3049ab813a49c43e880512b0e479c2e69670922f0bf4510490d85be0ca44864915a4d2181c90791b1013a49c4001923500a224142dd807d02ce184c062927905be0ca43e6890d94424912482c09d24e216843e5d25f149a1df6309819324e9181e9348003246a027493886070b421dd2303d269000648d4303877588e6497a303c09d24e21f443e38003246a0c7c7bc910100a246c42e6816718e6614c0629169244601e413f938723cd02a616f83030151156ea22922285c319acb714003800645a404e927101d7213c59c400381d6000c2e6906a800703ac2cc8003241e027493882f92362011403189131e76156c481910124ea4f843df860713da0d2c05382e08ab7027442a927081d7000c907809d24e203ac835806310aa49d4a1891011e76213c2d2927902d7184c92f40eb80a205ac0759100852b497c3098193908e49e20b5c2f90f4e051406783510ab621542f295b924e903aea18800990aa49d2001d1b10f8e000c01f8039220241ac2e68a3c80071f1c02e8f2d000641ac075830d00f600245b7925f0fda49e40b585992a52440447a8ef282d74f94316985281d7000c83587c7013a49c49118e7b12c224342e68a4d27ca28f493a85e52202051406780ea80071f1c02e809d24e246c47968f31028e0c14091820b03fe083492291e724d2000c9118e7b12ce2424c0d85990b4a3ae4308925e800711fc18596e9010a0b544d5925f07161f2c2d280028247048c0b585b524bd05ae0918599060a5ce4480941100c65632091d3e510aa17fc93a40e99766396a04ed1b11e5a3cc40c991690eea48d404e925f0b721aec8358039028e03a4911815d05d6483c02e8ee92dc6021c32691e703fe05b47a28a8f248a240c19289272b3e5bc2074cf311e5a1aec83581470072018c0448bd31dd2015c907910105ee0d4406780e902460e2c5728319248a2b1476389552e7103a60678039122a245c48693e1120a03a414a81851ac102763ba9235032645a48d896d10b96440401f877d244605ac72f93e520d6483c693809d24d105ae3be92232da2440406781450b961ee42f285ff24ea03ac488895b109649e40b582df061e0a64907477dada244042e587b90fbe0574907877d27ca49d42f28355305a0b7c0b5884b24f11dd60c991b10eea28a25d1d69124f11dd62e791692da25a5c8809245007e3a1c8358ac517460b7c19083150ee92e8eb6891010f723b0c0b58e9b0fce49e492f922305de0ae2514c19322d21ee48d88f2d1e6249a463d906b0d7601442e9832d1452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1060018211191a483c3e383091ef20a048809275006e581201fc5b50073000c02d95df24f61e8c01c803f008241ac02e920f00765afc9f08a0500c25e8c93a884724f20194a44816a80cb16940b5406180ba483c01f80032bbe49ec01c804120d600ecb5f93e1140a256450f84310c9a19b462a85ad24d10176020906b00ba0a1c00195df24f600fc01c87a300b63cb479896e327ca193433680e924d2497c2d682110fa25934a488c3523ce00dc0cd81ad010a440401980f71ca5010602e800300b601ec020920f0f8e5b8c18682b7035a031a020c06124d2017401f80390006577c93d87a31e5a3cc4032867300824f845028a2d306a497a020c0032bbe49ec21896bf052e0104880941328620a3491a40658006577c93d803f0862017401c87a300b65e8c93a806505320a5c8808353282648d2032c00300b65e8c93a806124d2577c93d803927c22814516829480c30174001805b0cda2d34bd180092469017600195df24f600fc3d1922300ba19b4b71920f00c2283c66591e720d6086c03240618006017433696e3241e488c01f80392bbe49ec030906b0b4a00ec92f96bf18a2254c8f3936110290186911800300ba19b401f822900ca479c40a896127c20182032c05b0af21e240b8807904ca00ca030c00300ba19b4b71920f00b65e8c93a88eb00720a64300910080bb49a402e85ad0b421f2c835405d807e1fdc00195df24461f4c93d80390f46016c7968f312b2a283c59a8ce7140a280c50491e727c24d84484817100ba41ac03c821b0066257c061826524be19cc3318061246a39ec30f916880c30c7c0b0920f22020104b5f405d8932000c6739269011a084419b8339001630d4b719101035a0dc4729403f8072000caef927b0f46491402e920f050a5b8c01f864d0cda0c74191830b24d248d483592230b5a5c5c4278a03140e282493c936113ca242473d8e9522d2440431280d31d8a0fa436b405da48a000c02d805d013a488c188923500c219b4bd1800880c3017418b906b00760c4491a806100063cb4798926904de479c03282071e7611ec5e0426f850e016c0b88e8d043a021423f81f700661d8413285e32901099602d88eb023f20d44c6409da48a018402e80390006577c93d87a31e563cbc3e9815d246a0ca4835803b00ce02749349717058e28145018a0927c24d8448489ed05360b140518429086e146c19f82072c61027602e815d246a0ca483580670fa6018401c800300b63cb4798822b0cda23acbd19275013a18042fb85fd02ea05c488086ef23ce0a64661925f0cf6254a030c05d00063cb479880612446057491a832920d616b42d2926924be08ac336809d11d605d42fb85fd0ddd01860018f2d1e620c5c132906a80bb000c7968f3100ba41ac0309223023e09962d685a524d2497c33694751cb61a6426788ea823f00e4673406180ba41ac01d80390006577c93d87a300ce01840fe822b24d216b4a58971680c30174835803900c22af4934406180c20174835800300b63cb4798866d11d615e43c0811f0b4a497cb6f8596823f000c02d866d2f4649d4475805d20d6019c3e980391e5a3cc4608809d0c0217dc2fe817522021bbc14c925f12a619ec0b891e680c3017483580390006008c030925f010e479c08f809d24d1047e2d682071821027602d866d16be23ac0dc84470c0217f413040618046019c3e9803b0072000caef927b0f461694608806122d201fc8f382070cf649a44a9971516bd01860ae923500063cb47988a9d24f201845d881432202183430096fd0c761d5ca404061828205942ca910106960d649d5927480bb000c3698227244605742b292348073000c16f8039248a00fc90782ff05ce41ac3699222807f1f1c56c403985be000c02d830705fa0bc4835920f244610743e396e3035a0ada001c09d24e2000c91a86070072491408f803f05be0c1c17e82f120d6483c9118051297610743e396e3056a0adc03d836f15fe5e1c7d7403f807e497c08f805d23ce018401c9245000648d404e92712362099493d8e9d1d5e41ac911805102ce32f2132c11f007e497c01c92450c0e027493891b1297619ac83596e30b4a29d45eb920e823f00fc92f8039248a181c04e9271236216642e8906b060e01a4486405d80ba0186303809d24e21e9c3d1920f05c249ea02ec039248a027493891b1007e497c3038003246a3a74835805100b900fe3038f2d1e6216dc01f920f2dc64f9432e8611273900fe30385b7007249140019235013a49c48d8804505fa00fc8358051297649ec02e91e71d5e0804911973d0fe60c4cc0b405d82ce5a3201fc03f0072491404e927100ba488c4828cca80bb00e492291b1013a49c49c6895b12120bf430385b71e5a3cc473f94751cb6479c34c8a8f0282182cc2784cf0c7500fe01c92450c0e000c91a809d24e246c479687d10fa61f3492f922324f216dc61c8e7f1cb6578c1d7920f23ce1a0c83593b3271a01940ff816d08ba047a01cc003246a027493880390fa224cc92f40398c0e000c91a809d24e246c47968f31007e488c188826520d6018401c920f00ba1f1c7408c391cde3de415a925f0102021488083670b4a45a48f38d1f028607fc5d140618c0e17240019235007e488c188860704ca41ac137955524f2027493882ff00c24404a188e5884df027493882ff2362) (q (ReplayFast.packedGroup 6 0x2c83580092362082c0ff92450126479a005c00923621f9c7968e83241e002c880803f22d217644ab92751d0e48d41ac800324a617ac02389eb1222256ca54829d24f500fe3f3940b2a8a48d493c85d912ae3bca005c07b0bb25a02004c0090fce000c929803f20d620242ea85bf24d2497c1f4806901264eb4922800b1d5a501c93d403f80121a0c2ed85d92bba49a434083e88013002401f906b0bb21b4a01fc00324a6024c8f3803713522794b5295a924d249ec2d482070c9e1b5a01bc00324a65a94ad492691d2649ea004c809001216fc92f400b9e5a3cc417d8301241e48d402c966d2de20eac22193728013002483580690b32491400192530baa49a42c189b113724ea44858e931e7a49ecb80920e80130a1c03d804d15ba0e2c004868102e21af42cc85c700660504092925f019a45a403795410b05002603d8add0fce550c296967b09221764026828700f61f9caa1841b006613a456e852d1e5a3a0c90785db24d2000c9298f31250e031c09280ef0012497caee94c301da049a004c57d0b361ae46728d69051e346a001c00920d600dc93880032a72488a001c003006e49c4a789269001241ac2e9800b24be0aec03a87df007e1a048f383e9008248d40ad81cb0aba15941138589248a26e423082ae8083002c001803724e253c4934800920d6174c01f868107d21ae48f3815d241e5b2492282e919b100fe01b9271001241ac01cc32d064e48d40ae920e806f002483585cd0071002e004906b1e5a3cc435d85bb007249c2004cf2d1e620024938803f241e01048f3800b24be021c774400b80060024938803f241e5b249228f2d00b601048f38e8924460bbc0b894f124d208441428f310b4601748b4807f01a6005488080db006e002cba289010d064d84a79845d03f609c4a4085cb2dc5017601f920f001249c4796800300b601048f38e89244653c493485a32d9249141778211153a49e43f0805d246a0c84761405d85a6051cb9889668083000c004927129e249a401f920f2d92491479681c30082497c0bf9223187a0c3c040885c8083000c004927129e200fc90796c9011a070c11b9269248a08443dc805b1e5a3cc42dc8ee917a6188caef85790046488c93d864d05de1ddc2108e53269e06da01fc003001249c4a7892690f72016c7968f31008200fc92f85b90af219cc331806123ce081c30f805c80c31f945d9960a80bb000c02d800924e23cc401f925f17a6488c0ae923505ca16e4aef927b0fca00ec76186a3065610c4922403f801249c401f82df05ca201c911403f8006002493894f124d2168c034857d007600fc8f383e9040e24c201fc05d2446000c004927129e249a40499245007e49ec2e595de80bb000c004927129e249a42d1804100761ee402d8f2d1e6202f43ef91e72da2172c44485f7220215e493a94810f5a0a641ac8cc312a6369c2ca81fd26c211740a081431d4a45a41c582712ae10106001800924e21ee402d85cb0aed00fe3d8803b1e7a10c417d970a8013000c01c85990012488c01f925f0fa201745f3927b0b9249a4020920f05fe32345168211040e280c92291e72822021423f982127f10106001805d007217249348009244600fc92f87d10b321f1c02080612de60214922864d0412479a02ec0390b32000c2e486010bfe49a4880927500ba483c17f8cc303fa081c03291e680bb17f430080390b9215bc2b6800924460234001805b008201840118085046e4db40dc40098072166400187d305e6002402e890312024f84a08809d0ada17242da86010bfe49a492f910124ea561c14c91e70fde483a04ec05d1212282417980390b32000c5f3927b0f465c5a02ec06705e600e42cc800300ba483c01d80a303fa17242da926924be081c8f3806517ce0a9c93d406582e2016c2b686010bfa4db44c6405d801200e42cc80030f8e2b6418e92351d2a4404001800908920df493a87c715b20c7442a923480130bcc01c8599248a00246659235241e019402e910106e2394c30081652de606cc08640658fa600e42cc8003120224249b08a09102a56548f3927b02e22f9cbfb934f2fc1017601b85991e7e0192004c0390b32491418387f7011a000c1e680092202017491183390fa6332c74a920f12125c0404e405d806e00e42cc803f24be01a479d920f00820204042916923ce0814091400980721664004803f00b900261e687f7011a491491183391996483c47a8008814b479c069916880bb491418380e9008202048b48147014a017493440e9a48a213c93c83cd060e00e43fb808d067655148b48147014a0192020c041246a0c1401f925f0fa20a1c01c859900061f1c030924501d2440401b8149284d03a692f87d10072166407491e700ba49a430082090c9a5bca074c3050006016c0b880d3006645a40a380a524d219b410f811f2de5029692f87d1007216640018211014a18044848be7013b2824aca927a80c30c2c56c40418006016c7968041060e0bfc9228e6f241d010601f925f0072018493c8917248a0104032c5c924d1018601f925f0fa20a1c01c85990006016c796805d24d2010492283111cde483c030910100ca479c1039587284a2cfa032c2870006016c0b88e8d08fe0b541c581310ac645a2030c05d24d200e42cc80030c022f9c93d8a2d191a280c76294112a2e45a202ec5c90071) (ReplayFast.packedGroup 6 0x24911800324a6004400280372362010490787bb064a506a020c0670f660b945df4037800a004400592450012488cb64920f02ba48d41958041006e584493a40418656400a01bc15d246a0b9400192530f661afc033803d1e5a3cc493d864f1d263ac475b89a3135a07f4103834b06b24d8448588f923ce4404565829b02e2014c0a08421036e06f4205825704b20e2c1d983a90cee0b0427a864108ba05ca002c01100164914004922300ce000c929800524ea1eac02e9235006e0104b6487890f6e483c93d82e50c9e3a4c7588eb71346081c1ac936123ce4404069803e80bb004400592450012488c033800324a60bac0ae8bbf241e5b248d84041a4f2001493a880f0006494c3d5800924461f64008800b248a019c01e827f0a9e3cac79780372d92483c172804124f6193c7498eb11d6e268c4d6820726c227ec47c82c52a66218414d839711de26045e440418016491401b832b00821e344014041889a5b1201bc009244600440019253000a49d43d591b12e22268ca088067177e0b949079823220200f410689ad1216027c0a1806122d1001600886bf00164914004922300ce000c929803d006e0b7c17282eb241e48d4b6488f530820dcc8d891010842112c328820d24f619f474889a9135a24a44858005013e03840a08c17097e104201bd2790022002c92280092446019c0019253006e483cb6491b1177e562c3d7890124f64d842258d3b308248d201bc009244649e43ec801100164914033800324a600f47968f3102ba1ecc91a8bbf065646c401b91011e2a45a430a83a702be497c05e91e7043a01041a5966127ed010603f840b08220e2c1d88541058a13d44b38477136e606201bc37700a65a9c0b2860308162294293900b0215004600592450012488c9348011241e0574b4b9234802300448f3800b248a49a4004922300ce000c929803d2d920c948d881ff008248d417580a3120624049d493611d2234ec93d927913125844880855f24e90046005924524d200249118011006e483c3dd8325008248d469d941b24f101060059697248900de00492232946497c0059245044a000c929803d02ba1ecc172923529e60cac22e84c70842598a008d2692946497c004953b2445002e004922300ce000c929803d05de00440058967121226dc79f80a324d208148f394a300b90046008920f0006494c01e8009244616642cf85a924be49a43f294a30c2a617c8f392351e8a45a2005c00b24be002491182ef00ce00dc309803e806f2bb4005c011241e0a14004922305de019c0019253007a27e475294f323ce0e2c22e80371372242c79f800b0146028493491b103fa050402c8171008204e4ab840418022483c004922305de019c8b4803f028e17541e39234806f00242ad40118012488c17780670006494c01e87b3002200dc481890127524f84a0883bf05365afc211842d0082018630a805da88a497a020d27b0f6e0d2c00192531d5217945ee941126c2002491187b304fe153c7958f2f22d200fc0539275069e2074309925f0fbe3a94a2189fb072a18f44cc8862807f488c93c855d2d6100de004922300ce000c92980110f0e46c4177803d1e7e161493491e72946497c00492230006494c3d985d52cc20a6cb5f842124f65b0c33797f28023002491182ef00ce000c929803d0b32167c2d4925f24d21f94a51861523ce5b0c230927b2d7e254c9b082c10c261572004c00324a61f9c00482df06360c3c18a831920d6483c91a9245007a00442cc859f0b52497c93494a30c2a479c8b482052e72240c9f096bf2d8649ea008c0372362000c9298009061e483c3d9831b20d60c649228315246a0b7c143803f24be01a473891010082240c9f080108083000c929803d1226161405240118006494c004830f241e1ecc18a9235063641ac01f925f00d239c4880803d0632491416f8011077e49d41a58a14807f000c9298009063641ac01e8319248a0c5491a830f241e0b7c01f890327524f845ee8011077e5afc32692750696532493d403f8006494c004831b20d600f418a923505be244c41940378006494c004831b20d600f418c9245062a48d4187920f05be082c030895b12125ce48b48aed0017167c53a40098006494c00491b1001641ac02e920f008248d4a05916900c600dc92296b70f0d00de020923500ba483c01f800b20d600248d88093006e5a5cad491e7135249a493d816d12523222020c05d241e0104005906b0006494c00491b1028e0bdc8b4861524be167c03487870c6e4914ad4927a80bb0104005906b1e5a017491a8149028e44048b480550102363202ec041001641aca05982322d2050c8804041807e002c835800324a600248d880470fce0104a05916900c6017448193a927c200dc92280612e3e483a030c2fb07250176b5b809e808300fc005906b0006494c00491b1008e48d4020916900c601744d6890b2e72027c17b859f0b52483c92f94bd24d1017691a8041007e002c835800923621f9c001925300ba49d44ab80370b32175492282390ef60c045c4920f159205a202ec00b20d601048b48063007e00248d887e70006494c79687ab2e2249a42ea94a924f61f3c7488f4b0bd6167c907910124be01540448d8c808300fc005906b0006494c00491b1008e185492f859f00d2027c48193a91d2249ec3db983a807f))) (q (ReplayFast.packedGroup 6 0x18b4415403f8782235c5c0402b8a1e41d200ecb75003a2c82012c53516d5007600e944714d90076012850b0a1a142452f801d07fa2a845778ad706be2c1a00ec7890f2e007401581070f221e6cb4a8ab915fa38bc08e90d6804b297c46888dd02ee00945528546804b297c00e802b09322dec14585f50eb21c341218773004a186c2008107163900963c88789050e0074012828515ae200c71a8ebe807318fc36d86b6806f38845298b1e8023399c02c867c801b553485e40098ff202642d940058f463f5a001c00324a6001493880090b3216742d585a724be41ac934800d007e48d401b84731c91003600292710006494c00485ab20d6167492f861324f200449078473001900460089245001216640019253000a49c42ce925f0072169c93485ab20d60104111822923ce46c49c6895326c25a0c9118037008501060089245001216640019253000a49c42ce925f007216ac835807d0b4e49a401f9235006e059c9119553018646c400d938d12a64d84b4191e70d4a1854a8f4011800a49c40019253001216ac835859d24be184c93c85a724d216641168a49001b213c91a4009801a41ac004800324a6001493887a50022240448494111412161c0204011801a41ac0048011000a49c4001925300ba16f430a858b0b1a49a48b480631e72583c8d881fd040e56ac8f3405d8006494c006906b0012001402e9270801b0034021d235007f001442c9270801b0024008800524e2000c92985d702ce17049348ed524bd00260049275007e0034835403f80c2488c16f800524e23cb47988305060e0bfc91a92450086483a006c011000a49c4001800d241e0be401f9234801b002493a8061244601ec008800d24f20b7c00292711e5a3cc465488f50f82013c6a0923522020adc5b7837b06da0c0c3f9924524be284c23a95291f5e0eec8b44061800a49c417982e705da41ac9078ca924690036002927100c248d4006922305e60b9c8358ca9241d0036030923505be00149388f2d1e62003402195e3241e0bfc835406185be00149388f2d1e620c1417682f9060641ac911920f248a013c1bd82da80130b7c00292710006494c0049235060a0bb417c830320d6488c907924500c244044d3884b22d2551493c40618a9649ec03d80111e5a3cc41bc82db24f201842e0925e80c3001493887cd0022000c92985d70f5249a40fe82210c9e59348f340098022000c00292710012488c179806080130044001800524e2002490782ff00c341ac01fc5d71b59002616f800524e20024aaa8192801b001493892451dba3b82004c2df000a49c400192531e5a3cc40108017010201ec044916920d6497c18392451d0200fc1b883672202347c004800c807f3a0415882b5087e1e043c183a505ae0d2423a4011802241ac01f8f311e5a0b7c0029271060a48d4183924505e6488c17f920f0086214c93a40438f820dccbb182b30032005c222843f29660e943c5834908ea0b5201fc043000a49c4030925f0efa0194880800524e2000c929801120d600f450293a910de1794504890900c2497c01f837710610196008906b14122424030925f2b1e20ca030c00324a6004483580052bde49c202ed5ef24bd010e0019253000a49c43d2948900831fec01c925e807f185491a891322d100e600292710f9a116a008c011007e339a008c03f000a49c401c925f0fa20044911800324a60c3418b920f248a0104c248a211da501068f38073000a49c40018f0d24a500fe002927105be00fc90782f905fa48d49228041162a49a2020c01124460014938803f241e0bf492286d323620be491a95e324f200e492f87d10006494c4d089a32822561ca8b91e722d20884483403f85be00e4008922300f600149388003009e35b491a830301524914934854b2ce21b4c1f4867d054a1ae46d84039807200449118e5b0d061fcca3a807b050e000c929800524e21e9418994132b765534572916908ba04d401b9269007e46c44d089ad11f20104027920f271a4914ade91e700d64622020c07b050e2b4c01981e508365f5201fc04d0d0200cc0ba86b6806f504c1898ae5026a0eac1c5954d08ba1fccadd91691cb61a0c03d8287000a49c45a686a52362479c0b6806b006e4914227820108360754019892f009e4f849c6920e806f504c88080cf0006494c021854f1e5a3b6ca72920f028209f44764011800a49c4008920f006e0bb491a87750006494c008920f000a49c401b82ed246a32a493a803f220200344d1941105be013c17892452ce2479c3e9958724d2059ca72403f800a49c401b82f1248a0bb491a82df0006494c61d8a9902c2497c76b9268806f0044907803724ea32a491a803f24be0104ae59168808300dc93a800524e200449078ca901d648d201fc011241e00dc93a8ca9007348d40028740806f0044907804f000a49c4001925310aa48d418f847302ce159492f80c5006e4ea4006910106e259449409639056100de03a89b12b190046008925f000a49c4173803714064d8415d86130c2a45a4036803e806f001493880032c6a494a008c00324a6001493882e7002226dc50498488023001493880752b190026b109278800b00148359865000a41ac00480392445002e1978808800b0024911800324a6002c92280050b3e16a492f92692d2e48d40ae920f0f76170a002c00b248a) (q (ReplayFast.packedGroup 6 0xc0c3a788ab04de0534398823d03962524163893b064218bc2918e1904b229cc7b896db16225ee45804259829a148c181874f115609bc398823d0396252470c82c7139e26ec12583210a9e15542a886c10b620b1417b8659011a070c0e8888b02fa063419d822f097e2c220a6c62b06120c0c3a7832104de18bc1a7814d16522a5c360873d023e0d24559825914ed053618483030e9e0c84137862f0a9e15540a6823f06be270c4e389d913a60db439e811f2bda2ac40be86c10cb10db6190826f0c5e15542a88a95150e1b04573973286bf153c2a9979e829b0c0c3a788ab02990d3e190854f0aa62d2c5539751023e037c55f85ef047e0b1c4e1430984de1cb41844349864209bc2a785550aa257b4286817d2e9a19644e789d9058e1a3c11f888d155d0cee190826f14d229c40c6855914dd0c76454888b05ed0c0e0988b5c858f15542a988ab0e9e2652137c2c7164609bc5aa830316f90c163158b4e86071ce43ac87730bea22c4bef860d0a9e15449238f111d650bae2fa82eb15750bde2aa855105ed0bae30d8e76851b1dbc39e95ed048622c42fa82718c1a19a2137c13116ba0c84182828d04e20bac5aa862f1cea2cdc1818abb04de29fa182c27115450a36138828d06410bae098874f0ea62a7c08f8ab684e309c45aa87390dd25e12138c321047a22ac098862f166e2d7453f83050e9e09c455d973303862ddc39b82ae858b22ac3a782ae826318cc0988a60852f1cb42f787950cb104c63158b45058a0c8409886e30db61afc2a78553052e29e417589bd138a0b6c54d975101be17bc3998b5885b7153c2a980e30e6a17ba14bc32102621b8c35f854f0aaa1cb418e89d50cb205f4bb68aa3052e0b6a18ec2c5064204c437186bf0a9e154c4e089c905d617bc06f80e32ea229a216dc73102621b8c35f854f0aaa19640c38a828517164c0614281823a5c9a0a6c54f0aaa154c399831c82630c843aa8a01029a04c43198a6711a229920a6c13106121794317854f0aa605041458e771c96044cbad828105b6038c2f789cd124225140a68de9049e0cec54142db8282153c2a88a95153629a404b86cf05b50a2e2f2854f0aaa154c1408349154e2e0c55f823d01c622ac145434991a22aa42a785530fe904c66f188910bea153c2a897df0262491c3dc87bf24ae214c92c433b8676025c523818714b90cee54a818716590c861638b22863b207cbb3428185022a9c39a8b4a855f15542a882ae861f54d4312872880731d5401c430d8bbe519431f8249048e0c2c0f185932f150c2e04e80330ae219e2184c62b16890c1e47596fd2f8d0a2e3a9828a860b2d74181c6c914fd0b6e830924905b64952180d249168e418217dc6c116b90bde0e596fe85d7153c2a88a36857722fc22e82ba85d3228400142e18aea15cc00b967485b7014403e80c285a7153c2aa85530e5a1b042f687950cad0b3e0cb80e8858f237c5bb42c58c5e2cda160c73d0a264d340699342857722844468002856b105425a8eea85671c1c52042af8396276c34842a78e6e153c2aa81870fe2390214ec9d72d0d0a5e39b854f0aaa19640c38a7e852b274432c428d823e2a8a145c7030bdd09663a8823f0aaa154c3618e0304b10a262aa8551111a1a5a12cc9db04b10a1e44c86b8850b178c01942818e6e1ccc54b42718ea209be12c89df12a20bd2132c75104b2277c4a8823f0396134c70c42598aaa15440e3869084af1424a1e421188d2369a0e0c1c10422087e47088db1bc908460e081eb83d636a2104c93902a507ae4698daa83bb27bc3d041d781c604ec08e83e12e8d07562fb959b2801072e2a98555132506e629697da83273a1c830417f82fe127c2508d6482ff30a424d8c2e82e359cc37f416b9aee374c43b8dde82d301d42cd94e729ae2f720b3c0532e5606e20b2c7df16f22cfa0b1c5ff252d00563b285df0e8602940b184e709be09dc00a934282c7090c4ee872082c3144c130415d82ba0584600818d186105860c2818918dd057662f8c27030e359a0adc8112d3d01be0b1804b00ee51540378a4482ab0e3403682c0827310e4a1f829a826f0554b23401d803a3992069c01d01a504d600e8da2826300746dc4127803a37da091c01d1ba1047e00e8df481e300740784015803a0052087c01d080d041e00e846681df00747dd40ed803a19d2075c01d03d503a600e81dc818f007468640bd803a272a05dc01d03ad02a600e8d08814f007409b40a5803a04e2050c01d112d027e00e8ce8813b00746714089803a337a037c01d19d5019e00e879c80670074019406580e253da031c70504ed00be0b1970c803b018c0178285050e0074a07406395ee00ba030c653008a31b202ec95515f100de33486f2805f01740178633006e0172017c02f003a018472a8a4e80c300dc00e87970f1218ac72a882d021e48ba01bc037005f007472a802e80bb2b5c571801d005e142cb06881901560a2c02e80df2df654742a4852916ea2a846f4893b14fa2c5c55c935729de2dea02ec01d05120a14aa3802e80875f8c02192c105ca431a021c2ff05ce421a020c4f91cc100fe27287151199007600e862d008200740b386330c6200dc2018043021e3c7c145803f16e223445b64043803a1e443c48287050a0ffc20284030a1a150440280bb1f9e2a2456383a115a1010600e87970f12) (ReplayFast.packedGroup 6 0x2cac2a845b9a2ca051c83345b7acbe484452192288abb36cc2ae45b389c615220f8d72b03e116c6b4c8bcd2f2116be459843f02551656891814322f5161e5f0858705e2570a2c3d20705c6486a2c2c36706e2455cb71804f27d257641d98a408ab354f433e441781921da40d78559082e4182102c205206d07e60fc903720b6083c830441f943213321d4c7812c3909ce285852904e607a420f83a88b071c6c28245718682594c062804f2ab915be5ad92670caa49222b2d26105e248622b1c6cb131649522afc29f22de4df22aec3e10aa1156e70a88c88ab31b343688db711a636d22aad3b32f5a5e5416a97d729b1154e3a689471085154660f86cb1839105e04b84168a9f2114387454b9482164c66b438586fe2b641c287c106fd141638c886d09e90b4e1a182d285170fec1458a4089b71b941fd44d39a6e353c0c68c5c899f140427f8c6a843f1cac3658bac83d7087c0f544cd91c623746d444978ae61f0c73c44918c7e1acc04394c088f71f9435c43c1878232d223bc7bb100111d66cd80e318d10f5e1eb922488cf119c23a859d165d11d692b85ab20bd119e923924b0b4a4172216c2471ab503de21680f700650b461688b9d172606145ec445f91620d0473142638a2600cc07f81a304c5116e1cc921884231f743d9821082ff116c0bf8d7c87830f04655445b82fe30b42538d6288ab36542508c4488875514221444f9aca36a443b8d9c82c31ae4225808301fe0582225c7072cf111165f88bf910ee2f6a221c415092d10fe414882700cd10b62168032886f5bc44be85dc885b335caec40dd8e120372150c513054110a63878a408767078c1d940ff81e603fa211cc470d9a375a20ec1e30d6a01f411844119b9236f42b08dd4880f01f4b9a43c7af2a5f5c26d43c190ee326a1ddc70726850ece0ed8032876323745fc43af91ba32d21d5ccb711a632d21d4ccd709e90e9e46b88dd17f906be46b88dd189106760ce81ae872f020c0194395812a24d21bec40116810dee011801703790a4e08e958885230c744b340ff81fe00ca07ac291052603d21bcc86902f2192a076cfd31fc603b2129c4ff04a50dce028823884d7142c200938a82f7144ca8a40e98986100413540c781e61c1c07480c702f50cee6ba88771b9d0406be0872081eb0c7419d40158eca04043a180152bae03d46bf436f86ce0dbc27a436d91ba05da1afc1a301fe611a1a7c91912361d1c49e84cd1a2d0a261448dda869303247e742c98692254a14ac2950af104c609882c8869304c4472433b8262265a190c13113f90c7609888f2861b04c4474428991be0a2217bc0e3029d0a2617b82891b3d040e08180a685d7025c7144289856218ac14493b505d50a265f98c7d05620bac6e28289192e25044e480e30e6e0c346a98cad0dfa075a186c81f0be50c26397887711790c161e9833f0a090c0e04b815285f74d246f442f79b3e0ac414682eb91a2377216dd6fd11d656020a7c11d029e246448d9357138a5dcc09d42d38bc63272163c45f1a310b1620097fa85633764157c8dd1bb50a9e08e851f012a0f647144085af5a0b5404295ea851b5db439e824311621d642fa8de31b7e183414697c30e410a5eb0a86fa852b006c32540f581ea031a008c2b12eae0042137c7c30ae5099641e801c84b3222cbf241cb8dbe1cfc186409f8ec2027c13d401582660052098c13116ed06be0d780a4833b191c0f4819d2bcd04c646e813081130224a9f40638a52018caf6413182622da20a6c2bd08e104c6190826f0c9a04c4317814d039609945b28a9f055e0962132c26503960534190826f052a2aa439e97512bda037c0be83050a9e15542a98296852b0c84137864d026218bc14a82a7055f5e6c37942a7864209946f1888b039609bc317854f0aaa15442a98a95154e1cbc3158a97103e17b416989c3138e21dc4ec89bf13a62a4c34a85b10cb25f640ff8a68852b0c8413285512fbe4952132c1cb029a09bc31786bf04b21b0459e8dbf152909660e5814d02622d946df8a9e839709bc098862f03962cc417d81cb029a04c45b2826504de1cc42a78555052a0962132c32104de04c40c3818d14f65f645824259839604c4190814d16ca2d843178b3104de1cc42a785550aa2154c4de85af0c562d0c40f87f90bda2b544e3977d13a62c140c68658839705340e5875104b2099415382af038e2a12157c321029a072c12c82650ea20a9c0e88b1b0a4a070c1378731047a12e4ba684d917060c7424842a784de1cc411e82af11522e0a132c75104de1cc411e83210a9e15542a88de311161a3c17b89db115227441328a830cb25f640c68b0c84b309bc31786c1166d072e0a683210c5e072c59e82891561072e1378731029a0c842a785550aa2154c360825903962b046f18abf111618ac559881f0bda0b4c4e1887713b22ab434a97d9039229aa0e5c14d064209bc29482a7039618ac6a197cf169e299c58780e305b65d64bb042a786420a261448e7684b309bc360814d06422aec73b825916360a2630d85f484b30534190977f05d6072e1378a85054e2e0a0a6c32104de153c2aa88ab06061d3c0a6823d0e620b1c4e7825903961b0416282f70cb2195c0e1888d02fa06344389733155e115455641cb8e9e22ac0e589db064209bc3178ab12e66070c16282890d862c44bbf8a7284b3)))) (q (q (ReplayFast.packedGroup 6 0x304065850b0a92149405994df02325f2431b850b0a92149409b41278eba1334060850b0a9214a408c97c9033a049c372858b2c5e189c21485e303c6076c1318192824f067426680c10196142c2a485250166537c27181192f9207640938221045a10a48ab8c3b06fd067605984cd0182142c2a4852902325f243694137824e0762059c4cd0182032c261850b0a92149429481192f9202ccab8831d026d02ce26680c10a16152429481192f92064c26680c10196142c2a485250a52138c08c82a1026e130c16f85990b161c3cb1782612bda02cc14585b7033a16e48ae962d22a90a2e2c584bd098617b431886dd06f506762db81470b72415cb16905e816702cc2eb93c7051504de26680c10196130c16f850b0a9214a408c97c90756370c0f8816102a2154a093c3e3013204dc093419387561d3446b8d5f1b96075c64341739b96379464b8c8682c3357c4698d5c82a31b441f1413791a635746098d94824f357c6098d968183133420083cd0232142cbde817302260584046863700ee030472586e5285e04fc12481272e9a151cbd6851503b2064c3b58e29075d03060b08e87099a05cc0b08077080203045e685290a16046431b89250a8e5fd4263875d04ee070cbd68051009a04dc2c5808d02265ef41e6834b03b2054448e84af0339069690c82e7240906762eb8421093202340d7821707761b3431f8ae10d6606043c594bf033a481c426920a833b0674173884d243d067687c924b24d617ac453416182e6133408c97bd08020f340ce8e4b179a0c8ca0588090dca07640b08ae904725bc40d286ee82c31334285819d2e9a0464bde8e4b08020c8c4048173079a1bbc03fc6e51c96605403f81610b1e188c1fd407f80fe0874a339846864705cc266819d1c9660545e681192f7a10041e6850b03b25d34bd68cc11a0600041b384bf0a7e0adc377878504865f720cec4cd02325ef420086d3099a10040ce88090b1605cc08c97bd0eba142c29497f50aba151c26381d90baa172c191863f036a15643594323835e0eec04a9060833b0f340ce86ef02e6133408c97bd0802142c29497f50aba151cbd684c705521a8a0cec173099a0464bde84010da65ebcbfa819d098d05ce26681192f7a1d74200876912f61c5c0b988090b16175452086b30fc6200c3c2889f03ca38b436b417382321da44bd85e30e2e05cc191863b016e0ecc26d432382e6133408c876912f61c5c3ae84010a160324b60858b0bae29043598a192c521494241854682e705cc266841f02321da44bd87092f7a1004285974d04c215541b886a2804f009c4698c871abe08f41914027990a35e40138de4864722a44698d7b1b2e321c1a384130a02146c1db42d38d6a025c0d042a38fbe16220d0c8dd1b79046630d8118824f12e425f853f04420b4a08cc127099a032c08c84cd024e068426193770df10466266850b024e0684b1381190342049c26694d1271e0a8c309853301950a8e08c94d1271e51c40d081270ed2184c31d86e5292e177431f857b00ae3da20f8cc4511a64eba00ec52b0039068609384cd0a160d7c06581a1130e131c0f896111c8e506a0f8c35f034207c4a8d80c90bae184c09384cd0196131c151804f0556592c132956f0d710a8e09384cd04e7142c2d9837e83e3049c26683690342049c2aa87db0d0106863b48127099a142c065863b03421f8419287ff04ca21141a2928c834313340f89741034107c63b4863b06be0c8c70a84cd0a160df409396fb019619e409584230bb60154151826529a209cc0f8831d8dba0c72132c52b04c9108e02585c28647133409380cb1ed2142c191945f06fd097e285825e8777108c4698c450d9a375218ec3af063a06ba1afc35f099a049ca7c86d686d3142c4c3435f8232133409394f90cf2142cb7d81a102560ebc0d7868f063b1d345dd86910d9a1db42a989f11a7e30846af425fa8be0e0208cc12726ee133208ac119022a0c72093c12702e71334381841e824f1334200812728e2506ca68875d083e142c1af825f2e9a21fc2aa938f1dbe0adc3408cc10b0e089c1dd8b0a824f1d74266841f06d222c4295895d119620f4448812702e61c12169c50509b505ce200850b04860d7c12f84f52f9e0b4c1d9850502e6220c26d9847101215d41b883770f910da626683cd09c60d141a18369083e392c2a588450b221fa4377850b06be611c2a383b304561ae22a5c4cd083e0da42a58705899a1c0e72583cd0ddf0ebc46e8c851aba36946e4454b86860d7cc23969d27460ecc11581970e0e152a369c1d90da60eaa20fc4cd0802107c36bc681075e1b4e3a686b5054e1aee46e8d5c8d6b237462246a39982076234bc8dd11ae3792348c8dd1ba91a3e30697248d03237467c4679815602e42b2c8192ffd027604e823885df39b41bf4193a47648642b282ef03250a1e0f282868cef1ed4b73458f8b1e1f8c35c46758ebe51da339c04f097e14cc15b86638f0a202a32bce2d299a027a31bd6091c960322318d46327921fb4ad3462588c234fa311c645113d181e03c807d2f15180e3ae94771132393219cd3b308ee1f9419c45ef946255fa23bc33908ee0cc22f6c1f11d1a57b22edc335308a4f222e3d1672466051c83445c38646516a0f8d4a11c2a07c22ddc0010e4115763ae827703d202922a8c4f31ed236cc2ae8c4b01be) (q (ReplayFast.packedGroup 6 0x5d7c1ff97710952032c91784f70a12216493586392ea60864b918c1b07ce4eba10ccf1d19a2302c60c8263091630b490488ff0a3a0d32073cb8701ce2e2a0eccc37188a1ccc319881f11a20764ba8811f042a037cbb78219181907660ec976f049e30346128b97180e39dc1f080e302260bea127c50b0bea14ac6f18837172a4ddc2a384012b4630141e6881f192e038c4a082fb123e272447e811302a617c442d9599011a1fdc0ce8c09191e33020ecc81f0e665dbc0ec8219172e038c60341d98a562e5461181d9180908666128b97029f0f840a742159bc61d642fa88b104861cf41468a010c1a5faa0ecc11d07c2038c1a797268273311446f8c2e82331d245f2410788465e0c132402b8056116a06cc49f042a3b62031c7b1027100ae2668533043e086401586970a1a14a412281111bfa54d470687e901b20b1a015d7af29f214a412287691df2100415887490d8e018c3b381111bfa538c70696690fd2120c0158ea727aa04640834063af5e126439383a703b21db404a89f5095e018a10cc5330e4e087c34b88dd0432093c3a486c70eda27cc49e8443052d093e1448d2918fe303c1d08d5484332374393876905621d24363876d13e627d449e84af0d8e3be43938c8507623b641278d7902fa0df427c868104323652299c697043e0abc1d781c70d8e1c9c3ea851f0a5f4ed435d4215830a0852282cc8511a6321a0e5c1cb306d11be25986fe8687146c237402b868600ac4b844f98a1603ac26dc4b12c45133e28580eb096257c2221ceab190903ee1b380fa81d70a7c458850f0a5e0d0c2988415048a4f9c15582a9014203ac7cc8443198d128e3f482c68433072425140638432085c0be81c300c512aea378d7c8947025425182168953149c1ff93b0891730647558c04843f087c23fd3b50d2d119e3b488d708cd04960928129006511c63d084a90955099628d82bd1805098e61684131851087e35d8dc308b6133413186970762009c14b8e8f0d6a0ebc238821f1c1a53e4bbe840a843f257474783af22ea009c41883d301ca1a0c3b4810d18ce208c10f9115223e18ecbef82bd0816099489b87ff0f3e160489f44719d1e0ebc1e9852b0ebe3e045c2446786da34d2131c26308b723746e4443f91ba3732131c4cd04c6105e6a183ae852f23746984263899a235c21f875f0a56232c445895d0d6a0a5c22d88dd0a3e365420b81c50366098c348445b8d6a0a5c46e85090e9a365469886fb038a100c4a585451306126425e8471057a1a0214bc74d11ba35e414b8d94887f23746f244238946053220fc0e501c6316a20bc3a119090fee3f693ac87b3457c22d9264878f207c4118c948777207c4118d0e863b10149aa407f8a2601fa037c06f29550b3e0d182ce826301c4098407380e60c720e5c98f0395041608294c684cb0994bde41dd8a72077212bc52504ad0ece3da939285771a0c15d400585e200121d5c4cd2b410e1627c84ce86e3009c14443698f5e1f3a1afc1410cf10d1625e888286671d7472843238eba248a098c7dd02610c763ef867a86070bf472142d3808a58f2150c1fd0efd0a2e395876c84f7169c24542638d9a1f5210fc6d106061c9c48d891f138a27dc2f986fd0ed907c640f8d3483970f841f68cfc81bb4d7427180dd1afd06762d58d8a832702ac2b294b481834ecc0608a4082c31f9435940f7af5a03da09bc04f026d054614f8f59026e0ccc03d8d1301e6157a09bc04d01f655ca093c52527490466285852b26ee39cc2a3410595ca568c23f86b881ef38b466d865681834ecc9b84027804e0ec2059c4010a165bea013c4cd2ede009a03fcf95020a0e12013c07f0c5201fc266802701ee18dc059850b10121a0435d83d90182589cbd687da81ef01fc31484cd004e03dc0648e4b011a1a0435d83af07b2601207bc0b3004e01fc266850b0d021aec1ec88090182392cb1383af0aaa04745c740c18bbe1d743b486b505a6382c7038d930dee36cc84840b3816618a403f40b3899a0f3401380b31c9603040ec83e3075e1aec04c9804818313343ae852b119a186c266852b0a16151c266807f0166392c1d7874d0eba22c40e58691004e1a0429588cb1122233441f843f12ba0f1c9a78809097e030411685851ffe047462e8d37043e0682060c75d0a5623341328cc10f8e5f7c23381a08167009c05986d300fe009c06480b305a609140608dfb176503063b486f7004e105a059c02701921d7426688090a1614ac4ae88cd04ca0f1c2a384c7055633043404027899a547403f8629004e01fc2ef875d099a10043b486b505a602ccb0093771bf237ec0a88d930dee4182059d7030999009e266951d099a100403f875d0bbe02cc31385910b5e0f2401387690c52142ca2e945f09ca5cdc6c980c30dee1542059c07f099a5d0401386290bbe1d7428584010166130c9a7854509ca139c6c9872507560f8c34886cb0aa60582059c0270ed2133403f97410c52177c3ae850b08020f8ca3880cb0a92517c27284e72e6e364c2bc86f70aa21a44309832f0ac5009e266807f2e8218a42ef875d0a161004b7d82df048a14a4725934f04f615140f8837d03d207b40a880f72e6e0cf42788d930e4a009a03fc19d026e162c09384cd0182032c28585490a4a02cca6f852909c60464be484bf0b62076403f87db0ce6503a09bc127099a) (ReplayFast.packedGroup 6 0x587c7278367198102f628d841309fe08f4bf880e1067e0f4c49d89412e7625cc4b78701115a22bc175839d06b6044c08b811b04fe0afc66380f5038605ba03fc421005638341338011274e257435a82890d8e0462015c3af017a03a435a801107620dc4363802b0e9a2f941338f9502fa34bc12c813b0d020a9c35d88f107f201fa09dc4011cd503a600883b1075e02f41b8874d0a564ed435d88430276099cb4e80e9097211aa09dd35713e2252449e801107621084395828b17de5b6c3628691034211fc22d40bd875e0a5c29780110762210c08e851f129a25e4afc82ea803f4ed46a24011817a133409d81a90d2e133400884050a564ec4bae825103d61ad4133875f04b20d1c4658413093e24ec445897f1cd20ebc00f94e30d76070c1a1413b82760ffc10c813a8023004434081eb04b21274266823f019500462108011098e07ae34b895d04a1004626684b90932108434b868104b214ac209823f26ee4ec42a4829704ce13dc147872b04a21d7c465889503d617c40be86910c7e1b7c008841d2a06503ca4a8e850cf9094646e8250847f104c26686970a56100c1ff829707aa1aec27e83af047e0f3c12897c90ebe20dc4658265111611b2128c0bd1bb507ae21d8250817b1a5c9da84cd095202f40f586b504ce1aec0d4872b16fe105a06cc6b504b2099c39580d8879f0f3c21e44a98d2e237426681eb0952154c13386bb052e0e842d944a9899a14acbe788dd1af213341ea975d0d7611ae34083af0886096221ec28f067e22a428d8413093a25ac45b843c81b31b1c06c446789b25daa221c49d0a3e11aa1b5c5ed1b5503660e480d886c318f422141eb83d603f426641eb86c21a5c31681eb099a14342958c592e9a5d7435d97cf10620a5c12c836b0d02552415e88dd1b9235e41478823250507ae9da84a903d50c2e233830a8be313fc4a742b1adfa0ac22f6c6830955178646e89368bb71cc4ae8436f80020dba2e1c3f516cd15b628697c48aa7142c2a940bd884202f209dc421027500ae0fe802a82cb167c0b241d58bfa0752031c5c91d710116022806288ff1bac2b6825104a605f406f85c31f421ef423f45c38dd63e847d98641110116e63fc8ca28b6f16dc6218355220d16de951892b25dd16c62d882388b6718b46e445919b3a15846cc454d83ca4daa282c517193113e64108dcc8593011c13e82c90725119e1248466894b4fec56f447fa7d24eea233c73f0e421784185443f990e223463341f183e234921fdc06929b63bc21f5c3e507de34521f1c3eb07ce2eba1b0c02b0d690abe210847f0179099e46e8c8484b323746ca421f8a060d84bbd42198a4e1faa102d0a70432243c473888680ff0d0403f420184020812093c4a5188d02f635a84cd0a12049c05e41af8a12049a05ec13b0d7602f4266869700561a0c1d781c7035e1cfc29588b1005607d476787630bbe5ef441f883d07f6232a0d7c52b0a3e1a4412c854c82770abc266813b0bca087cbe7852b0d2d04ee0d78591099a1aec09d97cf0a5618b41f1413b8276099c1f1c8d7087d0e9e1e9934a8277009c3a6963904ce0e9c09d8467129224f4bf88504835f164427c84cd035e1aea175c3d3290d06be1338027043e147c3a681af074e047423383d30c520bac1f14267804e147c3a683b1052e5f2409d811d067e0f4c13345b181a608da2c8c0bd075d152e63296c289f318b410f44cf896a079444d84930fe61ae21b6cd531142000c6af888d1a7d079e3c68ba4835323746bc40bd817a350c0d440bd817a2f6c05e81e685bb038c0708d0683cf35e43b4836c835302f44718d6481d70cb406540bd817a1a5c29b97cf099902f634b83d50d2e13342c886b507620dc436385372a421d9cb3494e3004e0d2c28488b1048a1da401585e5017a177c2d984b101d613e426781e70352152ca0686bd0b6250e416e8d0320c248144d992488b6700ac36394e30ece14dc45887691cfa28cc39f86f120c2025434045b18cca4e722c8c697099a14dc28485910a9116be4468bde8b23230c205446d88da25da04ec6df01390c2e39f830a86d714341b5437d8a320df22c7c3d5038111ae20982bd1ee2074423545018a0221dc397858f0c7a1b0451a458f90ee4092178c2f120f64a9c17992848b17006c00b81fa85e30bc417382ff21110bc696182e521950b8e2c582f105fa0b8c96042f1a54a0bc4941458ba61a4a6417392b88b130d74ad04585a4c6419410691aa840f469c8cc8207206d159602d85768ac742fc99982f32579157e04381f2836f005c0db42b1a52e0ac22acc4e309d212ec24645538806589a2a8c4d91c61152e2588415291a200cc1d87e30d09041e0e281068a731d7421645338d86604a04fc5e3013d11b64c1846c87f73f4c077437d89f60df20a6d783029900c6018922e835314c4a0196bb07f6233a0ccc199035200ca252c88d1859122e0fa91e8888721dc32d40a1814238ea1bed6db094a4dfa1a7c41508b10d363b9860f0d410bee17d88512f390bee918885924d90bde30586ae85635bcc1c3428da45648b42d3922684c721043f98ee4849f467c328922a8433429c4878e1a83bb077461741d98e6a0bda073cc3f186e04e40ec8831188a22a440f88d10432039c10a8c4681cf043487d80e701ca038c5ff42198432311c10a8c2318320e8460242198a4e))) (q (ReplayFast.packedGroup 6 0x3c040812902b2001a081ce9f1bf207fc7674081801e091c0408193020652d2097c8531c39020600780ab1032091c12480810066001c1ea818b2ffd020600784ef0486149c040807725020f0c6fc80b90156206438f870d178618246918a51175220845dc400f87fe0ed41fe83f9047604bc0078135178618a40c5c62b031508ee1fc83fd07fe13742ab41358e2a1c340bb87732d2e003c4298f18825f04bc0bb8346825f1c5438687732d2e3c8c4268f188123024417680170475020e09a812f0986020c0c5c80903163c6209ac12f0986020c40487230c2a3c4409784c30106202478c87150e1a0eb41da8f010bea1dcc11286e3045a08ac7678ebd1bf23a7c00182f3293104be26e90848107137429383670a8604bc26184bf06ce02ac40c8247049204d427784dd04860f54019808101060bb421b838128fa02e4b0d4437898612fc1238249026a10dc37681a885db0244b788a511c3a38041768e0687ab02ac40c8017000e18a4bff436787fe0ff41fc862f02ee0d1c1b3800f104618a41ea446d89da0004228411f88da047c6a1816e88db047c0bb446ba47e419410591aa87d318b41f4402b81c61cd4015445b87c22dca21ec3ab0806032c21e813f052d10fe1ed81a0887b12fc1d5443b8c161c8220ec5d300a215e220bc5a7273e2682209d2610d12495a008c0110b11039e00880e682d700440b5418b8022062a1fdc011295d0fa60088dc687ab00445f543d380221b521e7c0110db10ee60088d908763004462043af802230fa1b8c01118650d9e0088bc486bb0044696435b802233da1a3c01117690d0e0088d4a866300446a842eb802232c2174c663272500961d58025047d0b966b282cf91be35e215fccf911be33820b4c00310f205748cd91a3234a2d6c8d3816923390ae646f8c84855f3854b4041d78c5623aa091c75b2b323d040914067916622d403341658ea2075a0afc15f189e0394629415f81c2038c65f415788ee2022069c4d72cad028e03e859680e700446404069a0b647fc01d82df1e123c2c9098331066e1f7c03492370146456403994270b965b442d182af21e248ec0b182b90cba199c920860d13cd028e0088f091e16172c0af82af0c1e18642ff81631b1218ec39c87210cba07e411c80e680e7050cb6890f080d31f7c2cf806913223aa2034c2df01a645643ef89690b3e1ecc034803b1202254c4d18acb01460efc14d856901ca0d2c0c490f100e64682069c59f0f6601a401d80d30ad2159c2f281571202254c56580a32b1e0efc14d814103fa43c41a581892c66468402995b482af167cb0140d38fbe2642039c0530b3e055c06985e523b23aa40b2807313450abe8ff923f0f5a09f4b6890f10532254c15792430f72200469187e32482000c407885f19a50abeb6890f120b60abc2d1923b2d8619ac63242afacc20a62153c62b1add0a5e31983aa851f0fa43cc8002851b220c5fc844517d22f1c5f88bed0ac22094990428ba0d249bc93393dd244109b630096fc84cf00446dd4197832e076c1184005a44a48448eb922d051a0014919425b8276096639e821904a35e2414442198276005410c850d0a4e5db42a3822b2f41086610c823f847e237c4688daa847f379446c8da884334ed400a41a9802233d20d1c0111b1d04660088d2a81770b2c1dc4055802232ba00ac05526de005408c82150176052e4688d7a823301549b780151af2237c9b78d64817701549b780151af1015600a8021008300440a58bf4804300446bb40158352237c020813b2efe047c34181a90232047cbbf842103fa54d429b9175004210340e580150c5e02ec187803503465604a55805500ae086411f88df1b3908fe37482390cfa13149c88334843310843268877110607ce84c92b325d62bac97087df0b3e0fea0d4c1f3035223646f241a9823607cc0d4416585ca05920d4c0412efe1a0c450811f035107cea23804083d7166405141a78c562fb2020c1a711be01020d4c36b0005069e0d3813b0352010410a88d11abd06a66a281a78276069c0d4804111a2085465b41a99942069e0d4813b034e5d4406f83e10a3e04743a89748834f06a408e813b008207ac9e281a70c5610340e58831277a45dc410881f1a2107ae09d80410842113c44181eb03962a320f5cd9d0e7a144c9a1817d269e366c40f85010c5e36620d4c13b00822f8c10a88d117f504ee0088ccc81bb0f7428b899d1f1901066ae813b11b232d45fc813b03520f7c06e87511f1a01044a68979023a37946ca87590a62233441b82eb2e92378469841a9802205dc5fb41a18022355a0bbc01102ed04ee6ae8cb517f204ec6d4850d023a5d341368d9482f700446e9416f80222fd209dc13b1b5104fe008835c8277046c10a8de4823700446ef411986d60ba207fc2bb193d03d6124813e81d3237c5fc40dd8a321412008c76907561a5c29580112f9e0aba008c0110351031e3f384928023004434b4021818e065c16780dd004203fa063c17b01761384289825b018e4d0a06ec7650346065c16780a501b9036621f8c7c817b4a04464407f8b5e2fea03cc3e107da0fcc65c402ba692094a013c07903e500463b483ab276a10840158e0d04ce00441d88dfd02221fa441b8767048a14ac45886bb00fe09648ba80bd052e009c28583711fa6228c06c886b04d6548c27a93770d02) (q (ReplayFast.packedGroup 6 0x5b6c51c830881cb1cf4ac09343119201dc13c400981ee2f6c07280090782052c6318d791ae61cbc0b588b711a235ec31593b51ade34dc071814e829703946bc816b042a052a07bc63302d50396167844e803b18cc2224009801230a46bc8d730e5e05ac4418529023e5ccc6a18c630376070c5ed8507030e5a1c49d893f13b212bc4e980e51bfa044444588b72356204400e833b0c7a1b0c29986950426196424c8095011e3c342a391a90a1618acb3b401d803a1a9c3df8b5a81cb052c6bc4009a76e05ac69b82a705ca047c631816b1af2392c19d8d731a862f6c071862f1ad6158436080e51a1609ac07b8009103e26f44e2819083db1b8c11841e980da4d8402c414d8a561d7cbe488cb106e222c0a68264838360ec2f34127971a049a0b4c3bb1b05057607b8cf8827b32dc4688cb482071e1451240f99042046207bccf110ee335204fc0e70c560eba042c73b0bbe206a02fc05f198a33ba02fc821103e32fa02cc7d92b2d004e00985370a5208fa009c0130aba004c3b0809f0c4d004e0e080130c5e384409e812d0c56016420b811f0a12142c0dd815d1062043402f90df010a03e202fc10d17862e6c8734059afea005c9db8169279209140e0801309be1d8413b95990c1e0f543178e11027a04b431580e7082e047c284850b0376017c9f2848900a2330402c81f90a820cd4150903680bf043441881bb01ce03dc40488010f76017c197810282d309140e0801309be1d8413b95990c1e0f540888e11027a04b40b4834c820707a4252810315ea06160c2818918f107a608684a5060905a6317862b0f0215cc383873d0d660ea43f1823f0a12142c0dd80f702ba46ac42991a881ef043407b413d8026137c0e0824503c2183cacc413390a621348674085883e2e6a009c1110025016604b82d1234a168c2d291ca802708fc12281c1002613c4acc860f03c25ca41ea855d006a18ac319813305824edc02c82df0c5e07b40f784e9025a1a0c042813d02d2289c028804f03d2057444191a9234e46bc8d691a30f9a09ea0f4c4bd08a105a60b48345110631949e4935882d305a40dd84bd2cc905a616f80e703f212f40ae91a9235e46943d18580827b039c09e848903d2024c19284bd068a06ec174816883d307e40dd854b2cc902160e0862b048a004c27895990c1e0784b9483d500b218bc042813d091221e209ec32f1d0e150a042c1c10c56091400984f12e52566430783d50c6604cc160855d00b218bc0f6812d010a2324a2f805101ef12945a44085a76e07b40f784f1025a039c0e0820527ca016c0fc8365066a10047d3975b0f0615ca02cc1c10c5e18ccb9481e903de004c278812d0c560914064880900b213242638e77276e0214052860f07aa03dc154813d040a125c0f0c73928c904f6404847e81ef20247d3840b0f261e0c3c5889f15b615cc10287db0f8901660e0862f101218cc09680c92e5207bc00984f10c56039c1228059276e5664205860f0a8604f41ea83d1041d01660e0972903da07a400984f10c560d0466b81ef01ee070431788090c6604b406480e7048a566430783d503f2016c02c820503c21f1209ec54319660f5a009c1c10c561d8421b871d0c4e0704317813d026618cc38588b1025a039c3b097f504ee08fcbad8773058215242a395c12d2e004c0868831026a102c25e81bb0562121c04b8bc305a23b02243cdff1bd60d6471142b1837605747504013800222c415884010026155423f4437838218ac3178111082e10dc0e095990ec209dc70893b7048a183c1ea834d0ec209dcbfa824509ea1c1c39c86b301820ac42a48547090e570473984011012081423fccc10f8910de0e08e110ec209dc20b93b7048a13d421b870907aa15242a38349081612f42434437838256643b08277069b07043b0824506990b0639e82c11fe5105e088823e880701a491c43d58ee21a821b2c1c10ec209146f393c901260c5c56d87810ae6081430787710d390d264d7877283c30b7c1a441c182ee0f0c0b7412d9c9604b43718365038104b609681e12fde185452087072f110f1e3288416860b4384872859b0c2a438a096c12d02750396072882513360c121e1cd430b1d0ed646f8dc8875b22c411f434f8a1e0d3a1b8c4d7285107fe8f181ff20c90d9e2c9858d0de507fe0ff91aa868f0d1c90687af24010d1e3d987b124a10bb634f8ee2852f116420a84c8841b100c14b4207840e0bb40ff820d23bd0bb6830820320910aee67d8cf30576337214ac78d0529093646f8cb4847718fc32381bc841f424c10792e50b5a4b9a107c5a30b4a4bb2105c4ab06d636820f8c63304cd062e3078e7c82b31d4c2918c2b04d104d669988d11a6104a60bb81a107fe05ba092c153268e0932078c3fd034203c41fe8d5c81e30ff42008d0507fa234407882151abd03c61fe840517aa0ff4200840501e1040e8739127041e44ea078c62b01e220c408140f5848a03d2081c62b021a43ec410881f1a0103c60708c5c815b223c824820b2331029e65a881f1949020e0f8882309f1020662b882118ed003e1e38c931042329a003c527048e020c0078081015a029c055881909de091c1228017156a0f54003861b00a6015cbff86152f6e18acb5081031bf260fc1b840ad8102003c041824709ba09140928129015a001cb7d805301e25a8408180e68103) (ReplayFast.packedGroup 6 0xeda0c1c183053348a41a48335211a1ee414c85ff2a150a66914834923fa42541a48335211a5b4480b87b91a46425c3eb93931002202484d87e705be1a1c83e829900ea29621e1c3991a9d0eee1cc81a086f3193c74989a913ca0de21d5ce5b09250e8e1918bda84a31cdcbc697ec802b1cf400a825086472fe45f68b9f17e228ec5e343058562026c49a42e78c660152143c5dd07ad0886285974c831b538c0888dfd2a6a0c143104011802218bc03cc0350022202403c832306ca12fc113822d04420eac44182e72eda0f0c1d183bb190e0a1c6eb818d23a10f0e441800924dd0eee1168221097e089c1d5976d11a20e8e1d18c8487571ce49ad863f160600e21d1cdd5031a46a2191c22d0442004401a807905ce07f446a93ae85cf17d4be586130e0e287203cc0110c5600443198078839f0d946794079845a004401a8809097e089cbb6822109720abc03c81cf07f220c4131c4a51455073ebc287390e0e0eecbb688092e660f5c14497df110609fc1b681cf1ae633c42218d8680f3089c00880352eda0abc25f80790a16152427183a301a501e601a822d002212fcbc28739044e1c1c1dd976d10120f5cb248831055e202403e8e5b0b2e098c14684a500f20b9a01ac3ab0786619401a8011044208b411383ad054a3c648d4926107d20c8c656839d079e125400143238e720c8a1f4c2a51956194c328926f090a492a152c5b919210a46225978884ff0a942b7420589f60fd4bdd41cf91060f048d78c4d1956063464d41a589462332032d267040a479201ac3c3006a004411687570c562d1c39c8772806b0f0c116806507ae30ec01a40658786202201ac3e907860044110822d0c660f5c24a800305120f3c30a80350d160d6c8ed403580fa031401a84950006396c8ef915f2432069487b81cd039e033c13f829100c90fa61e18011044208b440497890e0e287411f8613276a083417d43d787ae495c930833524950f9e1b28bb687af0f5c1a2835b248d0f5e92a833b24910f3e930868b23c10f0e3178010877701442ba82838e720a0a135c70904d50ee696d92e7066a4bb21d8d2d9068a4b5a1d7c3af175e0f6c5e543af87e60f8466443ab8442538c11f439f8c962eaa173c831221a440c88f911d05ce017a1cec41323c1069672d9157034900461d584bf00210e6e9859301066a4c1a1cbc5990ad10de62cc83ce83e316a40f843658ff207c21aec5ab03e10d6e2d381f0813302640f843558d9207c21a8c6c103e10d362d281f08693168c0f843458b4207c219ec59f03e10cee2ce81f0866b166c0f8430b8afe07c20edc5ad03e106c636f81da824706c409142a98b9e0aa2048c2df012101b60fe847080b301b402c401587160052184c14104b50c16356837885df137c23642eb8f721072174c05b0aee0b76315805481df01b402c8963141a0e643ec880f1075019e03380ee859f1cf4ac0804d26d90b063dc8564836f008c0db420d8812083420742b18d9e07c20edc63f092253040ed830a851f0a3c51142a981ce1ba424442a78682142c29384f4826704cc15388492a4e431c0a1913e854f43248c78143228104ce099884d10a646440a1914284f71d541a44097812e07c213cc27904f50a8666783e1176d093e1c7836c83f308e40fc80e6840305d40bc81a3846208020a6c24f244d04fe46c8dd68253328446c8cb6820f0c9c40440fd80024f94b7185f71b2503e603e860b03c2165a02ac3ab027e0a84295817702de142402a84050855015602a82a10a561fac0bb816f041a0d74094835b0a565f3c1d883c305d65ef43b188371196222c0d7810707710156150852b01f201540d49355027d015609f82df0a5605dc0b793b1078614249a997cf0a8a01541d78073034614740e280fd2f4e10fc0d09549057a3d348f481f52f921d7c41b88cb1116108c4c08985127a25e46f4839d01be0cf417740fd82ee05bc1e1852b2f9e4d4c08c83e7276a01541d781a3038a0fec16f852b0342552415e814d091503e6150817702de0f0c106801102520ffc20282a7023203e407e807307420fa207ec11902ee05bc29597cf075e015407e81af106255241fd81a3038a0af40a681f523d90a9e0bb816f080a06a2150c5e102350a1e6eb88771af501fe03f8bf285032594140910506a644da140c35106aa4a7a04dc09b03e1099e2b081f081b7036c1cb41d987c20762132c8532459087e31580e683e336f4599826703e218cc5f441f184ca36640f883cd26ee0fb468e41f183e2087c68e41f184ce07c41328d991cee044cb9981c30bea20dc6f1888b0a6e142cbb793770a8e351c20084990906339c1cf8d80843f087c13382651b3236f410a8c7103e239dc08985f5106e0e6c143421f84ce09946cc8dbd042a31c439b84d1050234740708821043d0a060f8826704ca3664b998de30a6e142cbb785471a8e120c28d8d8083e30a040f88c708503099c10a82651b3107c61508daf194607c45f480e31b7a325c4a0891f05020a1a150c62b04cd0a1e9da8d4684f72e6420f8c6084f30b745de4207a5b2320c2db8a4b25dd080610380e6815b223c10080ac84d71c443b9426591be36f2107c11d0b850816344925c83df5b8c8b641c18cea1b8c3098286817714b405d4191829e04620b5c3f90a165bd4b0887b50381053e0bb843d02dd052e28484da81ef))))) (q (q (q (ReplayFast.packedGroup 6 0x345463483a1003e08fa165cd151046366a164ccc102b90a9e24a83aa85171b8c2a64281903e34c2129d31b262a0d24856400d86221d54aa6800d14390866832924d067a496210bc1f1067a4c9a0f3c8a1000633040e9c13119e5020662d8823010106960d288ca837341841a2905e8203418c0809060836343dc879835b21f106b691c9237067648f20d5c09920c506861aa8097042d066e3b28e7c832b099c32c418381c25d2206dc0c901b506062fb948082f71a6c7e9416ba2a2453c19e901e82af4bac45b92e8829f16dc1a48280828b424419e92d8826f0d2419a908c82330ee41d8833b06b64b9208bc26720b904061ad905c81b7202405c4073a0be0cd482e4071a7121424270967308a206b42a54057a1b2436c1ad90dc8083010489c9135066a44b2020c04122560cec8994041868a0d6c8944007879a001c01cc4c30195001e003814103a5001e1e680cb06120f34080852727120e2c01084c3002201042859377068205ac03887550b0600e44418007046200343ed815d051646ba003c50b0682149c2c184c3043a11e435b8195147e2c9c00382a6807301042858341079a0404293938909864ddc038858300220c24010814100ae0874039803880af0d0411896070d2625f402b837e8083130c00883cd0202149c9c4802101b608c402087392f96045c59281e7030204643aa8adb03621854309835f066504662618070822f1ce4be5935b00e10106261801106120f34293938911060104080814120d2052487f862b0219036e261801106120f342939389028208740398039110641a42e3814909aa43fa01cc21d098600441e681010a4e4e240108739033606acbe580710eaa00e43318b2728f63c9c06d85c680e7130c00883cd0202149c010887100821ce4be580710eaa00e44da978b0cc65b6430a8f6880e3050414488a1022d010626183cd27120fcc0ae4021828201c437686e501de01cc03886ed0282010401080710dda1bac0a086e505121afc0bd8361023501c60388101829e0fb408c407180e20f3406586e300e20f3425c81010bea378cb0b87590fd23f4c7f184dd0ee218340334101898612e40808ebd022f000c1f981308203050414440ef84320a2205cc0ef0171024e7e9939280e305dc371809300e20f3414c810109760b2cc0081570fc61f840dc4101a76a068202bc0570c025152068d15d069a4582066c38f01a102e682e90630676417a049c3f307ea3382038c141079a08a4116807101261b8c18480cd05de064409b80c5017218ac70a40b9879a02e4129850f02820f341de85710a6a060a066c0930dd201c444180cd04a604048b3861b004904060a290ff04da30ec40480ba819b05741f7844e8177494492e833b24dd024e0388141012501c60bb80b5015e08b4111822902820f3437486e306120a2405d87710ede0bb4315835f020201c40a291590a7611d2038c2df022e4a1caee8327242e46948ee923921ea480c038816d021203341644117822e216487c4117879a0424b9680d7022e396c77185bb0599045e91c853b0b22366a080c3cd06be050419d8331028a045c87c91e11e360424b96868d01ae04040014117828a0b7c0a09287064e045c87491d523a604341a59856822f0c2c34680030766045c91f9213134a47fa08bc14506e6045c8d589a52339045e0b6811686e7215c904411782820b241c980cd022e254cb8693611d4a43b2198c33b05be452c8a4915922c24a1c193915522a658649b1839285db02bc05d876f0ee20504371828906121ba405a82230c5605041e6835f168e3c3c8ad91db028a43cc084972d01ae1c8417697c1167502ee11186e305324ed41e681a10c3602ea190c5c507550c361e683d127b641fcaae42a18dc64e6a105c8a106da000c1ee820a85330fd41f08d4481b71ce431f978b01b61c82129c14107ea0eba101c3e107da34120e9c3f3054106a61fa844e8343228400183f5041506461f583ed07ea32ea0c7c3d700b60dca0c1c14105122284001820b07de04c666e888d19f503be077924b067a495a077c34d06ba491a067d0f5069a43e2049c1a902de0f940c8406b85321f940c1861500d653b472d960b002e18443058613078a024c813909720fa41341cc80cf0342382c703862b0e7218cc39082890c820d5434580e72136228c7738808819f409c84b907d07320f14a4280cf211a0d4413383310c563522049c1f10c261f94b058e5b0c2a2024b6182df10025414970879f22e24b7c96e92ab23e2203c1cc80ef026222fc08192e280d70a6430a81830fca47f42c9860b0c2601ac0f8818f0c2607c42c9875d012618541e287e52d8654144da917125be0eec955418f8076184c30a87e504fa2024b6182df06322004a8292e1078a4aac3cf917125be4b743ec839900b2203c6a7896127c20c8443a829a81a30f140d0406b8eba034403594932119034684b90271c16381c3ae81e101260f141dd907c8127024c18c9503298101ae341806b207a03440c790990c9e296c067d097019e409a0c7c7b7089a4e4c44288670d6d034684b9027012608741e2907d0732353c1588c2280d7425c81390951c0a3824328806b209a024c067c3c5078641f2035c65100921eb413e806b02da080c1e989e313c24ea4493830d125a15acab0818f019e0344abd81d30bd2109c21a82530a3a) (q (ReplayFast.packedGroup 6 0x4741e042eda6124bfc0f890a085030a0469042d388025dda166c43124650a8e8de91fc853317ac1ac8d2084bf4a540f8906e84bb135cbba424fa5ba4ba419a92ee848341bc19e9292842f1ed43db93311d460cf48684211a1460cf498041f383e64164914833d244d07ce42b821883934bcc975833525c101ce03981f10692491a095d1792316460419681f12065033609580cc8353118c00141a785da45fa0b6c223101a5a320b5c46102cf365446f8d7c82ab367446f8dd4825704ac8578335217104ae1a481f1262d033698e932b067a430a01ed2c925960cd4966401f8f6a0cbc00f8155025600f40a39064807b04ac0aa803d003e0c643da8613019a0e441c692c4819b00f430a83190656184c1e28167019a2f520b3c1670c5618cc5e7416782de18b41a14155807a055430a801f10964e620aac6150f6a458a01ec7b50f7200f4926812b90ae007a03ad1810c364c8a01ec7ff00ea0cf418c92170ffe01d419e801f0f6a00f492d884b24b100f630d812b12c2259c9f0890902ce01d401e87ff067a007c3dd87b50f6e1e7c16f805502aa3c7c99891831faa4a7cb9c982715f20efc14d81fd226e47241a58421011505564f492028257059c3ff8075067a007c19587b505be015430d816b02da183430b87710c6618ac0958f1f23063f5439081550d3611747e9412ba2ba1e043c2814702aa2f0c22e812b03265fac451416d90ae49d20b5c7dd142e215c8c141678ffe007c3da832f10ae085a052d3b51a9d01d6197905f0ffe0cd40528075065e0c6482b40a5814a0cbc3dd895320aa007c19787b50f3e0b7c02483bf13d20a6cb44834b15023c7c85f8421203608ac0abc0550117014c319862b0eae17e4085866912e901d616f87ff065e007c19a80a50f724d84a79845d0fbe090403a94cb2822059c045868302ae1bd4379875702d640c47138e250c1e19a20b5c61b0c1a37bc6f6866882af21cc81540a5803e0c6419787bb0f6a1edc3ff82df02ae011c05282cd2172422486889ff134a51044a9903326c2532c30d90d282af410481d9039208a01d402489ff134a254c80e93612996186c82340a5803e0c6419787bb0f721ffc16f865502ae0cd405281fd097605ac0b3908320da0894169816d209505ae26084c3003e0cbc3dd87ff05be254c4d18af906d241cc2f280cd0c761ba408d41678fbe01d49b0941129e6532c120808b0d063f4c0b3861b21824354112846920a5059e8159035044a11a40b541578caa011c00f8319065e1eec3da82df20e2420485a8af908720d4c4a99361109642dc30d902904821de445b887a814b1954023801f06320cbc3dd879f05be02942b589a3135a4d8447c8af920da01d43ef82412996408c30d9078814b0b7c2f280e702ae2be4052895326c2504418c832f209e007c3dc87b50ffe0b7c0ff835320ae615ca7994cb01160724829861b02d5055e19787bb20a902962f287ff019a18ec19a801f06320cbc3dd87b505be2be44a993612822029410b908306a601d4a6588730351029600f8319065e1ee43da87b70ffe1e0c3c082df0ee2055c379867f0c86415c75294f3071611747538fd303ea37f4052854e82af1a0c0458857210d022e03a82a280d71b8c7e9401f80aa1ffc3dc87bb065e0cac00f861500d6186c30786190f6a18cc3158771011608fc088803f0f1e54bc108408b8986022a035c06b028b0514972401f8f760cac19787b50ffe007c2618055011718ac073863304be48bc5e1809720b1007e02a823f0c66059c3da87b7034e18ac3ab87ff0f760cac8fe8319065e1ee400f88cb09ae138c1c0808b01ce130412d86e904560434a0a81f31ed21112045d059012e2fe45e18157067a4b7200fc63302ce54d43da81a70ee218ac3ab831906560cbc3dd952f011649fc108860d0bc6233426b84e307023fcc0868f69003e2fe2108c7ff075a0cac19787b50f021e14390869b114612ec07386f30cd207fc82c8097040f2fe440f88df1b35069e1d687810f0a1dc43b786130c1608fc01f878f0e961a7c45141678f760cac19787b90ffe01ac84892d9067a4b940b3820709e6069a103c4f302dd059e3ff85e502ce18ea0d4d02b210641ccc2b90b082cf184c30a80cd0ffe099c2f2831906560cbc3dd87b50f6e06a43b8873d0e72081c0868e1502ce097403592f309e611120d4c61506320cac309860b0ffe0eb43ab80cd04ce179419787bb0f721ed43db81a9049e081cbff810d1c2a059c390834b29da1aa44da93eb0422097608d825d03e2434442590d284bb0f14641918b2186051c5e84211a3fa01ac84892ad25ea08448f94207878a1eec3dc87b50cee072c03582072235093e30a83190656184c1e287ff075a1d5c06685e5065e1ed4a51825d0396043414c80e709761b8c7e988c7049d0a660fe82991e0a00de30596dd006d0a660ff85eb21dd09760c986772dba3854a7641a98c16184c30a83ad0eae090c12d80e703525b74a7686f30cd209749a185132ca106a61e281a9036b0a645f183df17a906a61e2806b2122320c04b8bd482cf5cb426092bf26a2059c0da8cd6823706a422240cd823618cc06642eda05e07c48c340cd8c2a0c6419586130199046e08d832f0f721ed43ff8218823718cc08d4217842e42d419a90be8237207c08d42cda5420cf483d4297852e132a00fc8df1b36) (ReplayFast.packedGroup 6 0xf478f801300561edc3dd801f00620b9c09d862b0f721ffc3c1878101965fa419680f107fa211400a80e708d601a40dd81b7009226d485092ff29da0cf498240698eae5d4450097b509ce022a024c10d0091005609d8015021a48fc024c049268a44242188d7a8093043402482791072450a024c521115604d419f84fd086210942528f4306c500f6009802b0f6e1eec00f803105ce04ec31587ff01960f34196840101e22f0cbf48af5007a039c00a8081047a2bd40418bc3026a22dc07080490526003a024c4fd067e04b40ef828911ee208c6c2403d812e4154218905a8027007c01880cb007a00ac3db803105ce04ec31587b90ffe1e0c3c08785079a0cb420080f107fa2f0c04188450a42012409a806900d6047c009810d01022274070914711824512035c1131786003c9de87532ea2060c04040699cee003c08e918501ba4602024c78100561e0c01883fd108a1edc173813b0c5600f42008083178603c41e687b90ffe1e1430a860b1cee003c08e8e9902563a5c8ca984f118222748cb403d80561edc00f80310f6a1ffc3c1878101960cb418a80f107fa085c96388450c2a4d041cc91928057007c01887ff2fbe00ac01e80eb042d00f601580312f7a186c3db801f05ce04ec73b88372fbe18ac3dc87ff01960cb420080f100ea2f0c08e800e805700c4bde860d0c3620dcbef8763276a1edc3da801f0f761ee43ff80550c5618cc015923901960cb418a80688057015473b821511625fa40158f1f007a11145ed843108664a7c94d91b9066a19a4951403d80aa39dc01e88bb11721fdc03583e10092216c64d8c4d194a284421980e304a901ae0788d372ff610c410191fc80930f8408e917722fe460c196833d205d00f66ae8dc9190a076465a402b916e029c5fc8d5d1b9232146bc811d10ae00aa018c01f0f761edc3ff8781007a01543158633047e4ed4018820700920cb420680cd00d622dc6e48da91aba03e4172916f2ce6143cb12972309d6105416384550542096c65a820f057103e66d4823f00aa126c253816701ce257412d977f05120ae40b28cb4819b1d5c3dd87b70c2a0422035c7b700aa08fc3ab87bb0f72033407c93d30e96231cb39806b02fd03e602a87b70f7218cc3158207047e4ed441b861b2a6a029c03a811d1aba237c6a24075a30a01d406ec33d206501263da823f003e1ee43ff8781009211dc9da80dd067207ca06ec95d1cb607ca024c7b700aa18cc3158031040e08fc9da8757007a007c3dd87b90ffe0b7c18d80dd08ba14c44ae874b02f60a24aee861b036a47f413e82e508620a8c95992e125d645e4513804929e65c3c8fb8967014e073408a40dd8062015411f93b50c6600f400f81b50f7647f404687b700aa18cc315820702ce037422b8df102fa0a04165835706b2128409280e704b6020206ec2cd05c900c63da8055047e4ed4319803d0ffe007c06e80f9065a0c6c01892751c7606d40b38463256100c63db87b50f721eec00f803d01ba1ffc02a823f01f20cb4088861306364ed431988c502d605ec0d3848d09b213a41c081cb23fa4bf42188030834f289c0da82a3006300c46b2417b88ae289c237416b8f761ee43da87b71fa605ec22b8df1144e072c8fa816b256105ee02a817f0dc606d4127411180aa08fc9da86330eae4f4c3a588c7022259cc12e8fd3039626d48fe92fd089e0c2c21888df1a7103e608987570f761edc07c81098c26182c9e9874b118e59cc0bf8fd30792042207cc7b90f6a086206ec7b50f6e015411f93b50c6618ac01e87ff075a007c3dd87b906220374196840d01f2184c30d902f23060cf48bf40f9a76a1d5c9e9874b118e0444b39837102fe3f4c12d86e32d32069a06ecf1f0eae45dc30a861b0c1e093c3a588c70ee205ec390403d8ffe0eb400f87bb0f721ed43db878100aa18ac319823f276a00f478f930f25fe4a6406e832d06364b4495c81cb06962c6433b811b00de03e48be98572609037697f8f1f0eae0bb4850833d01ba4c1201ec055047e1d5c3ff83ad003e1eec3dc8311007a47f479b9291065a090412f80dd8c26182cc27874b1fa6231a01ec0550c5618cc103801f0ffe0374073803d065a025c82d403d80aa18ac06e80e706221ed43db823f0c661d5c3ff83ad003e1eec3dc92c925a63dd445b8bf9012e422c1088b190cee09746bc804b11924f4c18c8439080e008c306873d237600f432f81bc84230a64b5e911681bb0c4402a86330c561edc00f87b904b6037410892c925a622dc6bc8df10661084602a863304b61ed43db823f276a18ac3ff801f0f761ee41968315081a0d0470a840302131d5c30994ed118e1b8cc0340dd80aa18cc12d83110f6a1edc11f93b50c561d5c3ff83ad003e1eec3dc8421070a0c64196840d0682385406e81090c2653b446386e32af208d2084c10908720842084d03f23820cf48df40dd80aa096cb968e150f6e08fc9da8757075a1ee40298ac3021206fc2f189b50cd2391414494ed073622dc5fc8da91aba0374053434180aa08fc319862b06e24f4c309861b068222dc108c211260d0d065fc83410b2a42721a0c3410bd637221a0d019067a449218cc4210f721edc96492d3087246ec18c8331853238f218ccf750f761ee43da867704ba5cb402993d3037e184c306866900790c4602a823f276a18cc0da430b888a))) (q (ReplayFast.packedGroup 6 0x2dc03d804f042a1a0c0fe818f2a9a1ac410f823b047a06a40fd8587072625644f292610ca20f4a0fdc42f078e0bf49c68959279648640fd8002835308f49259249060606a490a423da352469c1ad91a2847708ec8d991b706b646d211dd201240e0f1c902421f8fca042a0c7c0b71012004405b8145031d085e173811d018908560bb814505ce08543039654842b05141738051002208542e681cc842b17349e7421389f65eea07bc16702aa0b94109849b01ee31a20b0c177021603840b04213893636a2104c63f0411080608580e108f507ee23184ac83db162c0fd85750402083a02ac1ed00a90036006805480d701ac02a421185220152107c28300a90826b038054840f5f2c02a4203855201520f9c2cf00a907ae135805483cb2b3c02a41e184f601520eec3d500a907660f08054810b021402a40e581ca01520ebd78900a907360eb805483970b6c02a41c1842a01520ddca0100a901be037805483672b6c02a41afaeda01520d3d84f00a9067eba7805483235d4402a4189aeb601520c2d78500a9060eac0805482ff535402a417ba91601520bbc75500a905be3b7805482d71b6c02a41698dd201520b2c6e700a90516371805482631b8402a41258eae0152091c73900a902863768054812b1d6402a408f8eb6015203fc77300a901d63b88054807b1cf402a40338e760152013c0550e962044050401f9bca22346ca401da4d643e42f5924a8013015438587130ee6000600480270066000427383ad0a920b9c2a394e51bf5002602a80270066000445984e70e1622c400497890dd2220c1d6854714365d3426182e7003a0264222807f2025007644188b102ba074c809400991625c4c02a80270066000404b809b00121b6c1d6862b05ce2edc02a84e70a920b9c45988b112da1004a6a807f00e9002601380330002025c0dd800905ce0b42004c0551106025c00e8ec88003015437685d70dce16f42ea86390c6a172444180e703760024750800105a202540478f0f14c63c4c78d8347003e1f44a894009910638ac6f98185001100ce02a88b309ce00cc37686e10bae18e431a80e7075a06bc46194d51bf60a24458800300fe025409840338066139c45883ad11865f3c1739713007a05945db403d813637ea019c4e7024600cc01e82ee8247009c00084ed0046048c1778453045219bcb5c412389ce00f61168a490a920eb2019c4e704525544ab5831d0759009e17388b1047e0154013936f036600f437984e70a8e152446180332d2e0f9c78d403d916208fc092803c804f0154385934309ce1c64173825902d2048c0cf86db0dce19b404f816b03ea009c2af83ad0a8e15244b680492d2e0f9c0a28fb9067a3f420b5c05502d20b9c36d828909ce1c2c9a18719024622c40b5813c82d3015417382590e1609849a180530e26139ca34827702d21b8431a88830512039c79483c102d7071c768416980aa1c2c9a182e704b20dec7be8055043e220c794844502cb025c6fd41459c2e387c19d8e1280db01b40ee4141af26015209dc0550e7a090c17b41378c263b92096d23b23b21a2491c412b80aa144cbc9411d8c5e015208cd34d00a9045640f8bb882172024009880081e70514079813725ad0426284845880e701cc8309255067a4922079c145026e07c484740d7a9da005caf940898e6e0e9a00cc019002e012c0444049879a04640a081772ea25db406f817d0612087c092803305120d5409681c70412084a019c12502ee0c2408c8141023e042408a80c9101204ac0a080c9043e5db4ba880530e7a04641218dfb20920714024934f01e600cc38b860b14825b5406d40338eaa10b40f080332dfa164c06d40498282032408c8dfb2eda5d44029873d04860474418810b20ca035c0248168823b0324404811d1bf617e4300869f0201047630080da822b04940bb83092ea2037c10a83cd0232050420080f1025a047408a862b10625af40419064825b047c0bb8215027904260bb83090e7a04b420081090eaa1dca084c1412eda5d44029873d0db651a425e810909ce5ed2084c243021104b60a0812502ee5db4513975106121cf408c850d048620246fd9063025a4fac0dc412d8e7a090c36d86a50d42036c2fd830682570a9483141258c5e05da08cc1770282046412c821e823318bc04b40498eaa5d44bb680530e7a090c3908049047504568f58cfe82235a6c6f441098bf21a82069c249048e00ca03dc0552eb60b9c02a81e500f612ec14580b501a65d340658cbd0aa1034e11f81c100a901ee02a86e30c560b9c0f28109096a0ad49b784cf289253ec11b804d2fa20abc63980c70b2601ec707842916261ff4106947f01a60f4408c410980aa1b8c17381e5021208dca86825b3005042602a86e303ca12e4301823e81f306441f18bc681d70d940ae40c7901212ec00980e1018e2002070c80900264e4a06ec01310110356450807f0005033604d905520c60be482c408ba3ba478419d91da8103202400993ee80eb2f0c418927480d71ce4373866d0cba19ac80340698a1212f4a90829f2ce62d441694049848614249a98525082a095c1ba80d51fe500f601e804791a22fe201ec16f042a2fea018c1d3000500ae2fb805b2902521200fc047140a28249d493e112120e5c14d818903d50056926926b06764962009c7b50f76007c01882c50f6a) (q (ReplayFast.packedGroup 6 0x20e4299062801f102c41893b7276a00ac00780831786071c04b81588073150428580cd0071035e2a388090a16523c01cc831007101ae0b293e502d205ac036809f0cda19ac17380c902961424035810925163efc27584190fd6021c0bf969701aa000c04b81d306ca418a036c66d0cd605a40b282e70002035c07393e500da132c2648297251610541a7806309ba03249ba80f920b1035e000816f02d2059417380c90bfe3ad4404802b01ae04ba036c16f0cba05a4091806b00da3c240cc82e702ca19b40b480c901ce02b40b5860f01fa006c00b951e81fb0b9c0b2880902d20324c05923d10a600aa06bc2bf0136027a043c0950349018e04d8097176d00ee0e781c7054900e602f802b8076419401580388087000403a816f2daa016c33686010bee018c0cc8785008605d40a2864a807349641a6926a805700ec10c87b901ae00ac16e82e90b0a039a015c12501ae00ec83280872da20b9c01593e50582060c01c814f07062f1c20f8d208057035c01d9065010e5b441738f1f006617dc0858809033201e438c802b04720c940a78383178e052491740d78f723c7c0b7807501ae07f40a28169040617dc08582950331035e00094f102de1ee478f80630036005c16e8203091207fc235821702d607dc406847d0c1e53d2043d6d121f5021616e857280c30b040fc402b80560b0202ec07502de1c8410b8b530f0a15ca02cc0f10195010e02d817526da58aa01dc03b043e010c832404580ea021c11380fd03fa05e2021c35d24d500ee16e803b00863fd47de87b9021d010e022803b1e3e0b9c305861500c2017402181d9034e09b44758489266644fc8e7918d267a050c3298bf080873c7c02e93e50c2a184c72d82e101ae010c0f4805880c300ec10f931e80b34a948c6933b25824cf48e7805926c62be2022c03b1e3e42ac8638e230f720b742b985770246005cc1994ec80773c7c01d90ab1c46011486882dd00bb09bc092860b0cc1011602e90bf05ce388c3fb8f1f008a49d4308957920a20b749f290770c16021472d82e100865204144904506aa0182042c2dd0c1655e40ec88eb0345011642f82dd1c461fdc78f93e520ee02143268123306a010c022904503d304943059480810b4f9483b805d217e23ac822865306ca011202ec05d0d4a0214b6a81ff0475021602e86991c463c7c042405d8fee0b7472d90871c463c7c9f296d505c241dc0219045024619ac32e81250c3e4344390902f15f218744a981e9219d00ee78f924d00ba00ec16e82e10246197407ec1250c16066201dc03b0d4a0b74b6a81fe80bb493401d81db1e3e3f9c02e860b05ba0764475858480bb3f9c78f81250c160b7417094810b0900ee0ed87f7047a0b9c02e8e5b0ac64af430a82dd0c26461c07393e5266e03bc9518ebb12c2259c9f0803b121227b46b0834b021a44ea02ec1db047a3f9c78f817701fa4a8c17f805d024618fc21d405d82ee3c7c07e92a304da44ec30a82dd039a461c13791cd1ac2017499c423d85ba08ee0738169028a0b82113c07502de529430582dd0332039c0b49432842b17445a341fbaf8255bc458872081e703cc85d8345219903ce1a481db265d02c605880f2837f08540df81fa842f048c0b7865d0331085610a81bf25ed08560df8851267507ee42c884d25f507c63e08273106106fe424885710a64be20c7c18f235106e68ae833b22c1063e8d2833b234502c642880b0820304040c7835d03b6492209bc265245d02c60588253066a04da0d9c24d19410666390807f0003137c00040ab81561394c1e93890986024402f417982f206620d4d0c5266a0d34996418f831e04020ccc61527d6547a0c7d26103e2492a0a6c1b903b60d3492a413b85620d546e74137867a4302058c0b126510306a4282eb00b608e203cc079101102c612981f1216d01e603c832d00e501e63c0880906560cb41748238807307e41958808804b130c03c4005800a02c405f80b505ba06242ba401384920e22002c0b1000a004c05f814507ae0c4c05f814505ce184c012840101e2185412d802905ba0434252805680530b7408684a5005200e41cc910f06b6444201cd13106b644f2014d1410732444a012c0bf0c260c4c194807b028a0b9c12d80290436185416e802507ee00e409b813b06b648f490d926d0182478209dd21923be0f64312923a826f476c91b9215249e0306230956c8073456c8af835b22c100a60a282330d6200a2002c01301620514173818f0c260624002803901821ac430a8233062e04dc0da838f029a353a060c0390053184c7db823e800b05dc0028707028a01fa012c10d094a06c2002c21b044e062405f80af0c2601ec0bb814505ce00a40cc80cb1106009406081b5000900a605f807b043605140bb86b71c7e04ec16e8615044e062430980b505ce00a4065823f004a233406084e3102e096c6ac81be831f004c05880bf016f05141eb40138162004c05f88010fca491c05880bf002620043f280e103661f840a2820104360c6c1978327065a01ec16f80b70006469490b923908c619446c340b7a5ca4aec981929d238e4ca4996839326c60b0a058c0b7042a051403e80b110120f5a05bc215002205140fe8217016e01340c781a9238246fc8e1821f06b647120d4c683035248dc1e3923a8353202491e418f828a004410b804d0466) (ReplayFast.packedGroup 6 0x24441880905ba15cc05c860b002e165c1d4802b008201bc15b801b1dc63c9c39040179012005c15b81e680bf003405084c31012009425c8169000e3af47e982dd2fbe15cc05c405b801a05a40508039098612e40128059000e01d40b7805b1d7a3f8c0bf8fd32f7a4ddc3c6860d05ba02ac033405ba86a003405084c31012009401c816900b651c402f80b902c606fa02fc05b0f021e141738007001a05bc03a800902d2028401c84bf098612e401280590c2a165c02f860b00460244afe405b800e00340b7807502d2028401c84bf098612e401280591012016c05c806f01ea0ada037c80903cd017e4418bb702ba171a02dc00d014205a4042405990122b9416b82d50f02005c2bc80b880af001c17380ee80730034003803901de06bc115856c80730b7401c4051a4de49741a68082808b130c02c4041888a057404c808280730b9cbb788310a4e003405081692f9e01140158bc3004220c40158bc3110604342528041202a43fc1fe8038808b00340868831045a032c74382628083043425290ee8053062c642400d823a0032008c4d91a79003600682dd0021003602d800d000e577406e80792ae900460088029001a0b9c30a8077000e03bc02d84a5080259541eb4029801a0b9c0088615000e03bc02d805f024a01045a3812300fd0046037800d05ce001c077805b00be0a24022805107ae125403e84731cb6028c1d48011080203c4038802900ad0046b09805b001a00441738007018a5f44119858b0a4a572424783cb09b20e1c205407188021292028c00d000e01445a385770f02040c051870f041e086c147406f801a184c02d8e87030a048c030405f821a10041574045808a016c003800d05ce03bc00897bd040e5f64aad95e30c263a1c09180330a16017c030cb4707ad017e173810d106202fc2e6840b2c920e2c030858700bd0186171815f227e44dc89793f122290116003800d05ce03bc00882dd008a081cbec955b0246142c1d1404585ce011202dc00d0022032a02ac525091e1364ba6400d823a049402a807f000e0b74006812305c2040202ac2e7000e0a2416e800d050e061409186050ae607342ba802b047208c400b84b903da3f4c6fe80f3003e207c0ba400d801a015408e807902150156006801309860b7408e808100c202c2009c11d101100362df821e800f0514006811d002602040b08201021620243558079098603040038071020e02c2003c00d023a2024261814502c21c6c383820101c2020400482dd0666001c03785b0800f0514006811d02c2004c40484c301820b74a8782010d56042c03c8c6500f60b9cb2c80550392001c1464055828a003408e81610026202426182dd2a1e0804355810b00f259640c8807b05ce1114252800721dd004e31f8160801b05ac08e800d002600142be80b680270b742e68b468023130c008400d828a004c25f84c3097201544be809d00b60b9c0eb81890e0e220c222800d0229016e02a82dd002612e40a281791cea065c0d781cb00b608742da86b882f302741738013097e0b740228bdb26ee0624191409d802612fc261805512fa12e4003809d23fa05140fe9059245648b464681db0b6a48a204ec013097e130c02a897d097205140eb81890e0e00341648013097e06244418145098601544be81fd20d249bc933920d03b632342da925c80ab004c25c84c3028a07f4143954d013a01540c4978102f248848349251033a49ba0bcc013098612fc0c4815d013a015400984b909860514143954d097e1f6c660853f2eaa07941088a3f06dd02760098145097e07f410e820911060274937810120c6492c1bc9260813b05141438013097e08741048883098612e4aa6809d02f1062e4688c8682f309fc910906905e633c204ec145002612fc10e8209098604740754013828a08e416e8013023a23ac0804013828a08dc0f1800902ee048c31f80130139016e02d857b0cc6070454841759b0622346e5414d829a418c930834924ad05ae0b4812303090396072804d144e60a4aeb40c3811e60a406182750046574a004c4df0011059632286410de5056e0dc915a829f1f840a5c11d021505265d38bf106fa2f6a097d227245a0cec91440f381e606a2056c0ad000504561788bb6821f09140c6410981aa000c01080ac81fb43cc87a833b21f103d630582dd05ce006c00b8ee30b2e06643c0878b24fe064c41740d7ac2614a40c540cd94aa010a056c74523ad026e1bd955280db0b9c144405d8002183c02e406b81960c4c031c55112d901160238bfa8077003c379403981320572007c063007605ac1738039051222c4007816902ca032405c830f07ce418c78c804523c2027c04d81c71741018e0b2880880770594404816902ca0b9c0648063012e37e40078039116205ac05c9063061e011401d406382d2027a01cc2e702d2059401c823f02d205ac04f816505ce03246fc8dfb001e202406d9063008a58fc01dc03b209100e60318b9501323052007c169013e059417380c902de000400785ff1d6a2024015812f012e0f9c78c400f82d205ac036809f0cda059417380c900d6003c2928529098e07d4056400f82ca0b9c0b480c900da4f9406b849902de05ac144809f0d7e5a9401c8549001e5dbc066802b30161efc1d480171056165c409815b01ea085a066c0c90106026c04b811517d9)))) (q (q (ReplayFast.packedGroup 6 0x5b32020c2e7017200940068401035e02f407e82dd094900fe432817e807700040b7800d05ce3df4026866f0cd25fa42fc8191036d00ce05c82e7001a00ec07280c3009603f416e803280770b9c144800d02da022c04f81c7036500ce019803981d22f8a019c475076a038c15c403185ce0322012c00d0075004e6e4803318ea141c012800701ce00c404a803700fe004c091850b26ee3704aad8401093233b408e8304806f00c46e4800d01ce009435f803305ce2fb463a85070026142c9bb955b080212640078ced072a370201ac1250375004e0098033804a0704018cdcb11a23722016c00905ce04740668157006e12f406d4025876a366a009c83105ce043400890fb10a6212487c814f21f9004617384a4801b004411280a1000e0eb40068169028a004c03a816f05ba08fc010810f01725b8c2ba948f0b160afcbf3874b066e564ca414013802202840a281fd1cb62a2c113401180220b9c00940178c2605bc00b4011a9c60042006c2230019005e3a5809500ea182c309802480270034003801705be096c009814502d2028414483ad06ca202483191e11e3202645d38be3173e07441f88bdf245a250c0a44013802e0b7c00682370462004c22496c912fa04740804013801a08dc1188007002e096c16f802d02ee0024018978b14821ae438d8869002633040829503090211e4b5584470882117c1d280f91f8d00c600b82df001a00c43388cc08063005c01682df2a9a047403d402d801a005c144802d198200c4af0839d05fe412482f868920c100c608e8e5a805b005c16f8012803f040410f8072802f0044092800d1162047416e8021002e051400f80b900ea182c309874b004b231c01f80ec803f001c09288b1023a0b740108017028a0a240b4800d03fa08ec0b196d51a9a00ac15f822f10a6029c02888b7097647840e88d94802f003411881eb03ca0404a4088ea801b00349da8010801b0b9c00f80330246003400b828900ea0094309828f005a04740304025801a009400f8075000e00d4119811d2fa2582403e962e803f001c006820d003e025403f817b30ca0bec0b48007041a00d43098059035a04bc29d83ae803f007c0c2402d8bb21f8c06e8804803f001c006820d002e0284404801f27fa0bea00fc00d014220241148169000e083401a8017005a0c84233849305b2614c3c687812c462214a11801e805b00340508809000e083401a80171f5e0aec016915702120a22012c007001a083401a8017011e077ca7182772bae3ebc26b84e3004a05ec404830d20fe2284232802d19b90096aeb8077001a077ca718007006a005c144807504665f442e088a1051d003600b800c804303840408fb6802f051400281d70afa0aca006c0bf002e12ec1538017017e031c00684bb0466001c144825b011a04b41eb8a4d2bbe01940da8137081a0c4c18f85510ab205c4af083870862037c5ed8d790222318a00bc00d051202fc12d8017012a01fc0918033168e0084049849507ad00867db8613051d005e0038289011a005a006c0070512096c046800d03be538c00bc8a101aa082c001836b01b2084c16e8174801b08b40038289017e096c046800d05ba184c19084951f6e000c06a820b06d603641098174801b05bc03a80bf000e0eb4116822902d2096c0068011002e3edcbf297e700b2138426b84e309ca063c0d68021081a0c7c30d8af302b6134c16e860d0e420094433830b017500960b480070c965cb41c3881901ed005e00880bf001a05bc03a8007075a08b41148169015e02d412d80171fa63f8ca11818f035a0084206831f006200e401f8041004a22140ad80bb0616134a020c78d0c920a1403340398fd2228c306864928e607ea018caf301f6143c27084eb010d0086003812f0a7600845f14017802202fc006816f02d2001c298874b1126005c02c81b5025d007e0b480070176046c097401782de01d41168169062660c4246841b0c9618340cc4011800e08fa006c007051203840408e87018e3edc056820b01a9001e00b80cb079a0b9c01c800d000e01d40b78011011a088cb1f801f0442010200fc01f2f7a50d4aad883d0fd218347e984dd00cd007e1b680d5003e2dcc3a887531bb9007e65680ff196d004600f8017001a028400380110172396c68180cb05ce00e4bef8043081608845b18030808700340508011003e02e430997df000e1854b098e5b002e0b9c02b81fd2a3a0114719822700c62d8c06a80030086036200fc00d002e032c17380570142001c0708809062a50d4001951d008a015406a80d900b6044c144801f011204d202dc057000e036417380d5008a5474b0980438512007c09a82510279004600681fd00220b741014011801a028400882452c7e0174b094011801a05a40508163002e0044035888305ce016c015826d2dc607f403784dd008608bc113805f00bb0b7402e406f801a05a40508163002e0044035888305ce016c015826d2dc600e400381fd0a8e5d342728043045e0484113805e80d714240f7405f81060144bf480cf01a2050c222405b801a05a402cc2dd04290106035840a804b6054092839e802f12fc0068169110600e426182e700b6102c05084b9004a0164003805f286a005ca38804101d6213493b404191062024020815d03561112020c80900de4cfc1569763109200aa00bc16f00ea) (q (ReplayFast.packedGroup 5 0x1c01081c10072016400888311455001e00180070046047c01a806d009206bc03486bf027a032c0be8515093228ba003c11d0006015c011806f000e048c03396130a5200240c2860f0026003c014819b0166014c09a406780e604f43a880671abe23446ae40739aa632b46ee875300cd015e0118527276e01a402b806c80d301249d84057827a0d5403781c700ae321c6e580531a6623c403d8499127e12bc03940538a06014c0344057838e0bd40ac894d0932247c478801100ae014c09a4003823a048c0c2823f0042511c0014025804e004c02d8079004a36a200bc125002d00b6092802c804b0814012407d824a043a024c049004901ee0b9802480f30444012407785ce156a039c1a1004901c6099802480df025c012406b883e0092034d7bb0049019e22d802480cb11d4012406386be0092030d4090049017e64b802480bb3e34012405b81c6009202cc2e70219015e0a9802480ab051c012405387da009200cc02505ce0c2400c93f4808f0b9c064809b00d25af2012c04705ce00945fd403982465d040078206804b04941738039276a2f5416e8bed17f21ccc40f81c1173e23ec41b800701ce0e845e3802517b6047476c894111fa5d041738bb707ce0f6c42d402585ce00e40e08b9f276a2f5416e8bed07422f1c2858bf90a0e50d400380e700a6226405484b1082a2fcc155845310e221f40128bf080a70494173803903822e7c9da8bd505ba2fb41d08bc711f6014c14f84bd080217bc1624053824a0b9c5ef8039276a2f5447d94350fd22edc16b82bd00a6052c90d405385ce04741f3403985ce00e2023c2e7008d014603a96dc803700040ee40198032006a026c00d0469012e0038d9a808b0b9c12d40438282067c02981bc8083172c244403f801a1bca01dcc85030e3752011c007013d006e00d804b03e5005e01181ca8007005c0014027857231a2012c29d0bb5008e1218601033e060c288818103a9000e001800d0de619ac1738289004604e40d981c7004a05b40288083116e025c5fc402590a64782011c00d05ce0a240b78139036608fc0e38023005617fc3df957f1056009c7f18fb6804729340b691e28007008c012800300da0f5c00682e7017205b409c808b038e4ed409440238006008c019c2e703690096001802305ce4edc0da400387ae009401183cd019612dc006800102de01d406b83d7004a008c1e680cb096e0034000816f00ea1bcc001817f007e22840b297bd2c2e19fc26e827080070f5c0128023079a032c25b800d03ea01b40019435024e022a011c3d7025e0b9c00680250de600cc20080b929ca0c7c0208f7d0cde00ec01197e90486) (ReplayFast.packedGroup 4 0x3416e80e700de0004001800f06ce01440698249048613742778df9009e00bc1c38e3900d600da007c009000a04c400682dd01ce01bc001800f00820854041802a801f003c00282dd006e0024098800d0006004400b803100ee002c00a88530039002e196800b0195005e00282dd006e04c400680e700de000c82e80b9022e104401088d11bad004616e8075001a090c0248191035e01a4065802d008e0974c1c80b8801f001416e803702620034073806f000201d4001823f000e05544ae807d002e045c13381670366006472e4009800a04c400682dd01ce01bc00181630012003c1e68011006220c41bb840102320092008c131001a0b74073806f000237e402880b8801f002400180050262058c16e800100c6014405c800500020b7403180510012000c0988163001a039c03a80311062003c30d860d003614e4aeb8b51002204ac08c85130086054402384b30366059c0e2808a8023001409882dd001e55fc00680e700de01dc0f88006801f0bec004c00502620b74a874007847e00949da8032800b0474002821f01c20782002c2dd000e15f400480050b2629140018b47030a00f4009800f0361002600386130c2a0024080400f80b6009c64297df03150026001826d02c601c2003c2dd00060f5c5a3814c8007062416e811d0006))) (q (ReplayFast.packedGroup 3 0x1cd4030893b127e24f49ab89d3133e01747c2826900aa070c29e8499009a05f400483510021002600180a50011004631e8194801f0b7400580e7008a008c013400785ba002c07380450046001a006c00b0046023416e80e7008a001a005c00b001a092c08e806f05ba001a005c00d0496003c0fe80030002047401f82dd002200c403b80130016016c0d84011823a000c000803f003d003e08e8003000204ec037803f05ba058c5a388eb04de410cbe9803a801b04740018001027601bc01f82dd001a31e463a82670601003608e8003000200fc01a4009800604fa002c05b000605549f9805f1b51000600480050262) (q (ReplayFast.packedGroup 1 0x1140038065009604740018591001e36a4002881f2ed1001e0058023000e08fca23824c800f0b7400985190ea2003c27d8007001a0b7400580e7023a) (ReplayFast.packedGroup 0 0x100da002c01182dd01ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40256 : (runProg 6 (evenMask 217) (s40256,get4 s40256 0) p40256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h60 h64 h80 h103 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z2675 u120 120) u124 124),Z6668,(R u1 Z3 1)⟩,⟨Z568,Z3774,(R (R Z7401 u16 16) u80 80),Z568⟩,⟨Z1238,Z4911,Z1238,Z1238⟩,⟨(R u104 Z1963 104),Z5978,(R u104 Z1963 104),(R u104 Z1963 104)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z2994 u124 124) u126 126),Z6809,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4112 u60 60) u124 124),Z7495,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1395,(R (R Z5184 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2188,Z6130,Z2188,Z2188⟩⟩,⟨⟨Z291,Z3351,(R (R Z6944 u16 16) u80 80),Z291⟩,⟨Z1006,Z4431,Z7694,Z1006⟩,⟨(R u29 Z1507 29),Z5422,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2307 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z465,Z3574,Z7134,Z465⟩,⟨Z1143,(R Z4730 u126 126),Z1143,Z1143⟩,⟨(R Z1786 u39 39),(R (R Z5669 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2506 113),Z6466,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u56 Z2749 56),(R (R Z6733 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z599,Z3848,(R (R Z7420 u16 16) u80 80),Z599⟩,⟨Z1307,Z4974,Z1307,Z1307⟩,⟨(R u103 Z2019 103),Z6010,(R u103 Z2019 103),(R u103 Z2019 103)⟩⟩,⟨⟨Z164,(R Z3048 u124 124),Z6834,Z164⟩,⟨Z921,(R (R Z4178 u60 60) u124 124),Z7536,Z921⟩,⟨Z1419,(R (R Z5265 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2222,(R (R Z6176 u16 16) u80 80),Z2222,Z2222⟩⟩,⟨⟨(R Z322 u39 39),Z3399,Z6979,(R Z322 u39 39)⟩,⟨Z1028,(R (R Z4542 u60 60) u124 124),Z7760,Z1028⟩,⟨(R u29 Z1568 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2328 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z495,Z3620,(R (R Z7191 u16 16) u80 80),Z495⟩,⟨Z1172,Z4768,Z1172,Z1172⟩,⟨Z1826,Z5742,Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z6510,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u103 Z2832 103),Z6755,(R u1 Z41 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z3886,(R (R Z7440 u16 16) u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1336,(R Z5049 u126 126),Z1336,Z1336⟩,⟨(R u109 Z2115 109),Z6054,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨Z188,(R u64 Z3216 64),Z6865,Z188⟩,⟨Z957,Z4251,Z7618,Z957⟩,⟨Z1453,Z5322,Z1453,Z1453⟩,⟨Z2244,Z6216,Z2244,Z2244⟩⟩,⟨⟨Z353,Z3455,Z7023,Z353⟩,⟨(R u93 Z1070 93),Z4593,Z7843,(R u93 Z1070 93)⟩,⟨Z1643,Z5532,Z1643,Z1643⟩,⟨(R u109 Z2362 109),Z6378,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z511,Z3656,Z7239,Z511⟩,⟨Z1195,Z4803,Z1195,Z1195⟩,⟨(R u104 Z1851 104),(R (R Z5799 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2555 113),Z6556,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨Z88,(R u49 Z2902 49),(R (R Z6786 u16 16) u80 80),Z88⟩,⟨(R Z721 u80 80),(R (R Z4039 u60 60) u124 124),(R (R Z7468 u16 16) u80 80),(R Z721 u80 80)⟩,⟨Z1368,Z5118,Z1368,Z1368⟩,⟨Z2170,Z6092,Z2170,Z2170⟩⟩,⟨⟨Z261,(R u64 Z3280 64),Z6907,Z261⟩,⟨Z990,Z4318,Z7649,Z990⟩,⟨(R u93 Z1489 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2273,Z6256,Z2273,Z2273⟩⟩,⟨⟨Z391,Z3500,(R (R Z7076 u16 16) u80 80),Z391⟩,⟨Z1119,(R Z4687 u126 126),Z1119,Z1119⟩,⟨Z1723,Z5592,Z1723,Z1723⟩,⟨(R u109 Z2421 109),Z6426,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z545,Z3725,(R (R Z7301 u16 16) u80 80),Z545⟩,⟨(R u56 Z1211 56),Z4849,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z1906 109),(R (R Z5867 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),Z6596,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2679 u120 120) u124 124),Z6680,(R u1 Z9 1)⟩,⟨Z575,Z3799,(R (R Z7406 u16 16) u80 80),Z575⟩,⟨(R Z1249 u120 120),Z4921,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1975,Z5983,Z1975,Z1975⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z2998 u124 124) u126 126),Z6815,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4126,Z7503,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1403,Z5193,Z1403,Z1403⟩,⟨Z2198,Z6142,Z2198,Z2198⟩⟩,⟨⟨Z295,Z3357,Z6954,Z295⟩,⟨Z1016,(R (R Z4459 u60 60) u124 124),Z7713,Z1016⟩,⟨(R u93 Z1527 93),Z5436,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z475,Z3581,Z7154,Z475⟩,⟨Z1147,Z4735,Z1147,Z1147⟩,⟨(R Z1791 u39 39),(R (R Z5695 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2510 113),Z6474,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2779,Z6739,(R u65 Z28 65)⟩,⟨Z606,Z3861,(R (R Z7425 u16 16) u80 80),Z606⟩,⟨Z1316,(R (R Z4988 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6018,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩⟩,⟨⟨Z172,(R u45 (R u29 Z3115 29) 45),Z6842,Z172⟩,⟨Z926,Z4187,Z7567,Z926⟩,⟨Z1427,Z5292,Z1427,Z1427⟩,⟨Z2229,Z6186,Z2229,Z2229⟩⟩,⟨⟨Z332,Z3417,Z6992,Z332⟩,⟨Z1032,Z4555,Z7778,Z1032⟩,⟨(R u93 Z1582 93),(R Z5497 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2332 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z499,Z3637,(R (R Z7196 u16 16) u80 80),Z499⟩,⟨Z1178,Z4784,Z1178,Z1178⟩,⟨Z1833,(R (R (R Z5750 u60 60) u124 124) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z6520,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u56 Z2842 56) 64),(R (R Z6764 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z3980,(R (R Z7446 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1347,(R Z5056 u126 126),Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z6064,(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z192,(R Z3259 u128 128),Z6870,Z192⟩,⟨Z962,Z4265,Z7633,Z962⟩,⟨(R Z1464 u124 124),Z5329,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2251,Z6224,Z2251,Z2251⟩⟩,⟨⟨Z365,Z3462,(R (R Z7038 u16 16) u80 80),Z365⟩,⟨Z1091,(R Z4614 u126 126),Z1091,Z1091⟩,⟨(R (R Z1656 u80 80) u128 128),Z5553,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2383 45),Z6390,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z522,Z3675,Z7260,Z522⟩,⟨Z1199,(R Z4811 u126 126),Z1199,Z1199⟩,⟨(R u104 Z1855 104),(R (R (R Z5814 u60 60) u124 124) u126 126),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2574,Z6564,Z2574,Z2574⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u113 Z2933 113),(R (R Z6790 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z747 u16 16),Z4051,(R (R Z7472 u16 16) u80 80),(R Z747 u16 16)⟩,⟨Z1380,(R (R Z5145 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2175,Z6104,Z2175,Z2175⟩⟩,⟨⟨Z268,Z3319,(R (R Z6917 u16 16) u80 80),Z268⟩,⟨Z994,Z4336,Z7655,Z994⟩,⟨(R u93 Z1493 93),(R Z5380 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2281,Z6268,Z2281,Z2281⟩⟩,⟨⟨(R Z400 u80 80),Z3506,(R (R Z7080 u16 16) u80 80),(R Z400 u80 80)⟩,⟨Z1124,(R (R Z4699 u60 60) u124 124),Z1124,Z1124⟩,⟨Z1736,Z5611,Z1736,Z1736⟩,⟨Z2435,Z6434,Z2435,Z2435⟩⟩,⟨⟨Z551,Z3733,Z7320,Z551⟩,⟨Z1215,(R (R Z4865 u60 60) u124 124),Z1215,Z1215⟩,⟨Z1941,Z5954,Z1941,Z1941⟩,⟨(R u113 Z2612 113),Z6638,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u113 Z2708 113),Z6696,(R u1 Z14 1)⟩,⟨Z585,Z3827,(R (R Z7411 u16 16) u80 80),Z585⟩,⟨(R Z1253 u120 120),Z4942,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5990,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩⟩,⟨⟨Z147,Z3037,Z6822,Z147⟩,⟨Z900,Z4136,Z7512,Z900⟩,⟨Z1409,(R (R Z5205 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2211,Z6150,Z2211,Z2211⟩⟩,⟨⟨Z299,Z3378,Z6964,Z299⟩,⟨Z1020,Z4475,Z7734,Z1020⟩,⟨(R u93 Z1532 93),Z5455,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2319 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z482,Z3591,Z7163,Z482⟩,⟨Z1158,Z4741,Z1158,Z1158⟩,⟨(R u103 Z1808 103),(R Z5700 u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2514 113),Z6484,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2784 u120 120) u126 126),Z6744,(R u65 Z32 65)⟩,⟨(R Z613 u80 80),Z3874,(R (R Z7430 u16 16) u80 80),(R Z613 u80 80)⟩,⟨Z1322,Z5014,Z1322,Z1322⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6030,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩⟩,⟨⟨Z176,(R u109 (R u93 Z3147 93) 109),Z6849,Z176⟩,⟨Z930,Z4215,Z7573,Z930⟩,⟨Z1440,(R Z5305 u126 126),Z1440,Z1440⟩,⟨Z2235,Z6196,Z2235,Z2235⟩⟩,⟨⟨Z340,Z3427,Z6997,Z340⟩,⟨Z1036,Z4567,Z7788,Z1036⟩,⟨(R u93 Z1592 93),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2336 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z503,Z3644,(R (R Z7200 u16 16) u80 80),Z503⟩,⟨Z1182,Z4789,Z1182,Z1182⟩,⟨(R Z1840 u40 40),Z5768,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2531 49),Z6536,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u56 Z2849 56) 64),Z6774,(R u65 Z65 65)⟩,⟨(R Z694 u16 16),Z3992,(R (R Z7450 u16 16) u80 80),(R Z694 u16 16)⟩,⟨Z1354,Z5075,Z1354,Z1354⟩,⟨Z2151,Z6076,Z2151,Z2151⟩⟩,⟨⟨(R u1 Z206 1),(R u64 (R u56 Z3266 56) 64),Z6875,(R u1 Z206 1)⟩,⟨Z972,Z4278,Z7638,Z972⟩,⟨(R u29 Z1474 29),Z5342,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2260,(R (R Z6236 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3467,Z7059,(R (R Z378 u16 16) u40 40)⟩,⟨Z1107,Z4649,Z1107,Z1107⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5572,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2395 45),Z6406,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z531,Z3708,Z7280,Z531⟩,⟨Z1203,Z4819,Z1203,Z1203⟩,⟨Z1859,Z5842,Z1859,Z1859⟩,⟨(R u49 Z2578 49),Z6580,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2946,Z6797,(R u1 Z102 1)⟩,⟨Z768,Z4075,(R (R Z7477 u16 16) u80 80),Z768⟩,⟨Z1384,(R (R Z5154 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2179,(R (R Z6111 u16 16) u80 80),Z2179,Z2179⟩⟩,⟨⟨Z277,Z3324,(R (R Z6935 u16 16) u80 80),Z277⟩,⟨Z998,(R (R Z4360 u60 60) u124 124),Z7669,Z998⟩,⟨(R u93 Z1497 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2291 u124 124),Z6278,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3533,Z7108,(R u65 Z434 65)⟩,⟨Z1133,Z4706,Z1133,Z1133⟩,⟨Z1756,(R Z5623 u126 126),Z1756,Z1756⟩,⟨(R u104 Z2472 104),Z6442,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z559,Z3758,Z7333,Z559⟩,⟨(R u56 Z1219 56),(R (R Z4886 u60 60) u124 124),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z1947 u40 40),Z5962,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2616 113),Z6648,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2734,Z6720,(R u65 Z20 65)⟩,⟨(R Z591 u16 16),Z3842,(R (R Z7416 u16 16) u80 80),(R Z591 u16 16)⟩,⟨(R u93 Z1287 93),(R (R Z4963 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6002,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩⟩,⟨⟨Z160,Z3044,Z6826,Z160⟩,⟨Z906,Z4156,Z7517,Z906⟩,⟨Z1413,(R Z5233 u126 126),Z1413,Z1413⟩,⟨Z2217,Z6160,Z2217,Z2217⟩⟩,⟨⟨Z305,Z3392,Z6973,Z305⟩,⟨Z1024,(R (R Z4504 u60 60) u124 124),Z7748,Z1024⟩,⟨(R u29 Z1556 29),Z5466,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2323 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z488,Z3596,(R (R Z7173 u16 16) u80 80),Z488⟩,⟨Z1167,Z4755,Z1167,Z1167⟩,⟨Z1818,(R (R Z5714 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z6498,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 Z2796 56),Z6750,(R u1 Z37 1)⟩,⟨(R Z617 u80 80),Z3878,(R (R Z7435 u16 16) u80 80),(R Z617 u80 80)⟩,⟨Z1327,Z5036,Z1327,Z1327⟩,⟨(R u104 Z2074 104),(R (R Z6042 u16 16) u80 80),(R u104 Z2074 104),(R u104 Z2074 104)⟩⟩,⟨⟨Z183,(R u64 Z3170 64),Z6853,Z183⟩,⟨Z934,(R (R Z4242 u60 60) u124 124),Z7583,Z934⟩,⟨Z1445,Z5313,Z1445,Z1445⟩,⟨Z2239,Z6208,Z2239,Z2239⟩⟩,⟨⟨(R u103 Z344 103),Z3436,Z7016,(R u103 Z344 103)⟩,⟨Z1040,(R (R Z4580 u60 60) u124 124),Z7824,Z1040⟩,⟨Z1606,(R Z5519 u126 126),Z1606,Z1606⟩,⟨(R u109 Z2356 109),Z6362,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z507,Z3651,Z7210,Z507⟩,⟨Z1190,(R Z4797 u126 126),Z1190,Z1190⟩,⟨Z1847,(R (R Z5776 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z6548,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 (R u56 Z2858 56) 64),(R (R Z6781 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z715,Z4012,(R (R Z7456 u16 16) u80 80),Z715⟩,⟨Z1358,Z5097,Z1358,Z1358⟩,⟨Z2158,Z6084,Z2158,Z2158⟩⟩,⟨⟨(R u65 Z232 65),(R u64 (R u56 Z3273 56) 64),Z6891,(R u65 Z232 65)⟩,⟨Z985,(R (R Z4304 u60 60) u124 124),Z7645,Z985⟩,⟨(R u93 Z1485 93),Z5357,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2268 u60 60),Z6246,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u104 Z383 104),Z3493,(R (R Z7071 u16 16) u80 80),(R u104 Z383 104)⟩,⟨Z1114,(R Z4667 u126 126),Z1114,Z1114⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5579 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2411 109),Z6414,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z541,Z3716,(R (R Z7296 u16 16) u80 80),Z541⟩,⟨Z1207,Z4831,Z1207,Z1207⟩,⟨(R u104 Z1863 104),(R (R Z5854 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2588 49),Z6588,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2970 u60 60),Z6802,(R u65 Z116 65)⟩,⟨(R Z774 u80 80),Z4095,(R (R Z7484 u16 16) u80 80),(R Z774 u80 80)⟩,⟨Z1390,(R (R Z5175 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2184,Z6120,Z2184,Z2184⟩⟩,⟨⟨Z285,Z3328,(R (R Z6940 u16 16) u80 80),Z285⟩,⟨Z1002,Z4384,Z7674,Z1002⟩,⟨(R u29 Z1501 29),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),Z6286,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3540,Z7115,(R u65 Z447 65)⟩,⟨Z1138,(R (R (R Z4724 u60 60) u124 124) u126 126),Z1138,Z1138⟩,⟨Z1762,(R (R (R Z5650 u60 60) u124 124) u126 126),Z1762,Z1762⟩,⟨(R u49 Z2496 49),Z6454,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z563,Z3763,Z7341,Z563⟩,⟨Z1229,(R (R (R Z4901 u60 60) u124 124) u126 126),Z1229,Z1229⟩,⟨(R u104 Z1954 104),(R (R Z5970 u16 16) u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u56 Z2647 56),Z6660,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2676 u120 120) u124 124),Z6674,(R u1 Z4 1)⟩,⟨Z569,Z3793,(R (R Z7402 u16 16) u80 80),Z569⟩,⟨Z1241,Z4916,Z1241,Z1241⟩,⟨(R u104 Z1966 104),Z5980,(R u104 Z1966 104),(R u104 Z1966 104)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z2995 u124 124) u126 126),Z6811,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4115 u126 126),Z7496,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1396,(R Z5185 u126 126),Z1396,Z1396⟩,⟨Z2189,Z6132,Z2189,Z2189⟩⟩,⟨⟨Z292,Z3352,Z6947,Z292⟩,⟨Z1007,Z4432,Z7698,Z1007⟩,⟨(R u29 Z1508 29),Z5426,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2312 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z466,Z3575,Z7140,Z466⟩,⟨Z1144,(R Z4731 u126 126),Z1144,Z1144⟩,⟨(R Z1787 u39 39),(R (R Z5677 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2507 113),Z6468,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z2750 56),Z6734,(R u65 Z25 65)⟩,⟨Z600,Z3849,(R (R Z7421 u16 16) u80 80),Z600⟩,⟨Z1309,(R (R Z4976 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u103 Z2021 103),Z6012,(R u103 Z2021 103),(R u103 Z2021 103)⟩⟩,⟨⟨Z165,(R Z3049 u124 124),Z6836,Z165⟩,⟨Z922,(R (R Z4179 u60 60) u124 124),Z7547,Z922⟩,⟨Z1421,(R (R Z5274 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2223,Z6178,Z2223,Z2223⟩⟩,⟨⟨(R Z323 u39 39),Z3401,Z6982,(R Z323 u39 39)⟩,⟨Z1029,(R (R Z4543 u60 60) u124 124),Z7763,Z1029⟩,⟨(R u29 Z1569 29),(R Z5479 u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2329,(R (R Z6334 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z496,Z3632,(R (R Z7192 u16 16) u80 80),Z496⟩,⟨Z1173,Z4770,Z1173,Z1173⟩,⟨Z1827,(R (R Z5744 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6512,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u103 Z2833 103),Z6757,(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z3922,(R (R Z7441 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1341,Z5050,Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6056,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z189,Z3237,Z6866,Z189⟩,⟨Z958,Z4254,Z7620,Z958⟩,⟨Z1456,(R (R Z5324 u60 60) u124 124),Z1456,Z1456⟩,⟨Z2246,Z6218,Z2246,Z2246⟩⟩,⟨⟨Z354,Z3456,Z7027,Z354⟩,⟨(R u93 Z1076 93),Z4599,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1653 u80 80),Z5537,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2364 109),Z6381,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z512,Z3671,Z7241,Z512⟩,⟨Z1196,Z4804,Z1196,Z1196⟩,⟨Z1852,(R Z5800 u126 126),Z1852,Z1852⟩,⟨(R u113 Z2556 113),Z6558,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2916,(R (R Z6787 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z722,(R (R Z4040 u60 60) u124 124),(R (R Z7469 u16 16) u80 80),Z722⟩,⟨Z1369,(R (R Z5124 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2171,Z6094,Z2171,Z2171⟩⟩,⟨⟨Z262,(R u64 (R u56 Z3284 56) 64),Z6908,Z262⟩,⟨Z991,Z4326,Z7650,Z991⟩,⟨(R u93 Z1490 93),Z5375,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2275,Z6258,Z2275,Z2275⟩⟩,⟨⟨(R u104 Z392 104),Z3501,(R (R Z7077 u16 16) u80 80),(R u104 Z392 104)⟩,⟨Z1120,Z4689,Z1120,Z1120⟩,⟨Z1733,(R (R Z5595 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6428,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z547,Z3726,(R (R Z7302 u16 16) u80 80),Z547⟩,⟨Z1212,(R (R Z4856 u60 60) u124 124),Z1212,Z1212⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5868 u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2603 113),Z6630,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2680 u120 120) u124 124),Z6690,(R u1 Z10 1)⟩,⟨Z579,Z3800,(R (R Z7407 u16 16) u80 80),Z579⟩,⟨(R Z1250 u120 120),(R (R Z4934 u60 60) u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5984,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩⟩,⟨⟨Z139,Z2999,Z6818,Z139⟩,⟨(R u113 (R u65 Z876 65) 113),Z4128,Z7505,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1406,Z5196,Z1406,Z1406⟩,⟨Z2199,Z6144,Z2199,Z2199⟩⟩,⟨⟨Z296,Z3359,Z6956,Z296⟩,⟨Z1017,(R Z4462 u126 126),Z7715,Z1017⟩,⟨(R u93 Z1528 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2316 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z476,Z3582,Z7155,Z476⟩,⟨Z1148,Z4736,Z1148,Z1148⟩,⟨(R u103 Z1796 103),(R Z5696 u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2511 113),Z6476,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2781 u120 120) u126 126),Z6741,(R u65 Z29 65)⟩,⟨Z607,Z3866,(R (R Z7427 u16 16) u80 80),Z607⟩,⟨Z1317,Z4997,Z1317,Z1317⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6020,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩⟩,⟨⟨Z173,(R u45 (R u29 Z3121 29) 45),Z6843,Z173⟩,⟨Z927,Z4194,Z7568,Z927⟩,⟨Z1430,(R (R Z5295 u60 60) u124 124),Z1430,Z1430⟩,⟨Z2230,Z6190,Z2230,Z2230⟩⟩,⟨⟨Z334,Z3420,Z6994,Z334⟩,⟨Z1033,Z4556,Z7779,Z1033⟩,⟨(R u93 Z1583 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2333 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z500,Z3639,(R (R Z7197 u16 16) u80 80),Z500⟩,⟨Z1179,Z4785,Z1179,Z1179⟩,⟨Z1834,(R (R Z5751 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2528 49),Z6524,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 Z2844 56),Z6766,(R u65 Z62 65)⟩,⟨Z671,Z3986,(R (R Z7447 u16 16) u80 80),Z671⟩,⟨Z1348,Z5068,Z1348,Z1348⟩,⟨Z2133,Z6066,Z2133,Z2133⟩⟩,⟨⟨Z193,(R Z3260 u128 128),Z6871,Z193⟩,⟨Z967,Z4272,Z7634,Z967⟩,⟨(R Z1465 u124 124),Z5330,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2253,Z6226,Z2253,Z2253⟩⟩,⟨⟨(R Z374 u16 16),Z3463,(R (R Z7053 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1095,(R Z4615 u126 126),Z1095,Z1095⟩,⟨(R (R Z1657 u80 80) u128 128),Z5554,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2385 45),Z6394,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z524,Z3677,Z7272,Z524⟩,⟨Z1200,Z4815,Z1200,Z1200⟩,⟨(R u104 Z1856 104),(R (R Z5815 u60 60) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2575,Z6574,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u113 Z2934 113),(R (R Z6791 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z748 u16 16),Z4055,(R (R Z7474 u16 16) u80 80),(R Z748 u16 16)⟩,⟨Z1381,(R Z5146 u126 126),Z1381,Z1381⟩,⟨Z2176,Z6106,Z2176,Z2176⟩⟩,⟨⟨Z270,Z3320,(R (R Z6932 u16 16) u80 80),Z270⟩,⟨Z995,Z4345,Z7657,Z995⟩,⟨(R u93 Z1494 93),Z5381,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2283,Z6270,Z2283,Z2283⟩⟩,⟨⟨Z406,Z3527,Z7095,Z406⟩,⟨Z1125,(R (R Z4700 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1737,(R (R Z5614 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u64 Z2441 64),Z6436,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z555,Z3735,Z7323,Z555⟩,⟨(R u56 Z1216 56),Z4871,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1943,Z5956,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6640,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u113 Z2713 113),Z6704,(R u1 Z16 1)⟩,⟨(R Z587 u16 16),Z3829,(R (R Z7412 u16 16) u80 80),(R Z587 u16 16)⟩,⟨(R u29 Z1255 29),Z4947,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5992,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩⟩,⟨⟨Z148,Z3038,Z6823,Z148⟩,⟨Z901,Z4139,Z7513,Z901⟩,⟨Z1410,Z5213,Z1410,Z1410⟩,⟨Z2212,Z6154,Z2212,Z2212⟩⟩,⟨⟨Z300,Z3382,Z6965,Z300⟩,⟨Z1021,Z4476,Z7735,Z1021⟩,⟨(R u93 Z1534 93),Z5459,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2320 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z483,Z3593,Z7164,Z483⟩,⟨Z1160,Z4744,Z1160,Z1160⟩,⟨(R u103 Z1809 103),Z5701,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2515 113),Z6488,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2785 u126 126),Z6745,(R u65 Z34 65)⟩,⟨(R Z614 u80 80),Z3875,(R (R Z7431 u16 16) u80 80),(R Z614 u80 80)⟩,⟨Z1323,Z5016,Z1323,Z1323⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6034,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩⟩,⟨⟨Z177,(R u109 (R u93 Z3150 93) 109),Z6850,Z177⟩,⟨Z931,Z4219,Z7575,Z931⟩,⟨Z1441,Z5306,Z1441,Z1441⟩,⟨Z2236,Z6198,Z2236,Z2236⟩⟩,⟨⟨(R u103 Z341 103),Z3430,Z7002,(R u103 Z341 103)⟩,⟨Z1037,Z4568,Z7818,Z1037⟩,⟨(R u93 Z1593 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2337 45),Z6350,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z504,Z3645,Z7205,Z504⟩,⟨Z1183,Z4793,Z1183,Z1183⟩,⟨(R Z1844 u40 40),(R (R Z5771 u60 60) u124 124),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2532 49),Z6542,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u56 Z2851 56) 64),Z6775,(R u65 Z66 65)⟩,⟨(R Z695 u16 16),Z4006,(R (R Z7451 u16 16) u80 80),(R Z695 u16 16)⟩,⟨Z1355,Z5079,Z1355,Z1355⟩,⟨Z2152,Z6078,Z2152,Z2152⟩⟩,⟨⟨(R u65 Z221 65),(R u64 Z3267 64),Z6878,(R u65 Z221 65)⟩,⟨Z979,Z4280,Z7640,Z979⟩,⟨(R u29 Z1476 29),Z5345,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2263 u60 60),Z6238,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3488,(R (R Z7068 u16 16) u80 80),(R (R Z379 u16 16) u40 40)⟩,⟨Z1108,(R (R Z4662 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5574 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2398 45),Z6408,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z534,Z3710,(R (R Z7293 u16 16) u80 80),Z534⟩,⟨Z1204,Z4820,Z1204,Z1204⟩,⟨Z1860,(R (R Z5844 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u49 Z2579 49),Z6582,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2953,Z6799,(R u1 Z103 1)⟩,⟨(R Z771 u80 80),Z4083,(R (R Z7480 u16 16) u80 80),(R Z771 u80 80)⟩,⟨Z1385,Z5158,Z1385,Z1385⟩,⟨Z2180,(R (R Z6112 u16 16) u80 80),Z2180,Z2180⟩⟩,⟨⟨Z281,Z3325,(R (R Z6936 u16 16) u80 80),Z281⟩,⟨Z999,(R Z4362 u126 126),Z7670,Z999⟩,⟨(R u93 Z1498 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2292 u124 124),Z6280,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3536,Z7111,(R u65 Z440 65)⟩,⟨Z1134,Z4708,Z1134,Z1134⟩,⟨Z1759,(R (R Z5635 u60 60) u124 124),Z1759,Z1759⟩,⟨(R (R Z2484 u80 80) u128 128),Z6444,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z560,Z3759,Z7336,Z560⟩,⟨(R u56 Z1220 56),(R (R Z4891 u60 60) u124 124),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z1948 u40 40),Z5964,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2617 113),Z6654,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2742,Z6726,(R u65 Z21 65)⟩,⟨Z593,Z3843,(R (R Z7417 u16 16) u80 80),Z593⟩,⟨(R u93 Z1292 93),Z4965,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6004,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩⟩,⟨⟨Z161,Z3045,Z6827,Z161⟩,⟨Z907,Z4163,Z7526,Z907⟩,⟨Z1414,(R (R Z5244 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2218,Z6170,Z2218,Z2218⟩⟩,⟨⟨Z306,Z3393,Z6975,Z306⟩,⟨Z1025,Z4511,Z7750,Z1025⟩,⟨(R u29 Z1564 29),Z5467,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z489,Z3613,(R (R Z7188 u16 16) u80 80),Z489⟩,⟨Z1169,Z4758,Z1169,Z1169⟩,⟨Z1820,(R (R Z5722 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2519 113),Z6500,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2813 u39 39),Z6751,(R u1 Z38 1)⟩,⟨Z618,Z3879,(R (R Z7437 u16 16) u80 80),Z618⟩,⟨Z1328,(R (R Z5039 u60 60) u124 124),Z1328,Z1328⟩,⟨(R (R u104 Z2082 104) u120 120),Z6046,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩⟩,⟨⟨Z184,(R u64 Z3171 64),Z6854,Z184⟩,⟨Z936,(R (R Z4243 u60 60) u124 124),Z7598,Z936⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨Z2240,Z6210,Z2240,Z2240⟩⟩,⟨⟨(R u103 Z345 103),Z3451,Z7017,(R u103 Z345 103)⟩,⟨Z1041,(R Z4584 u126 126),Z7833,Z1041⟩,⟨(R u64 Z1624 64),Z5526,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2357 109),Z6366,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z508,Z3652,Z7227,Z508⟩,⟨Z1191,Z4799,Z1191,Z1191⟩,⟨Z1848,(R (R Z5780 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u113 Z2552 113),Z6550,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u56 (R Z2863 u40 40) 56),(R (R Z6782 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z718 u80 80),Z4016,(R (R Z7457 u16 16) u80 80),(R Z718 u80 80)⟩,⟨Z1359,(R (R Z5099 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2159,Z6086,Z2159,Z2159⟩⟩,⟨⟨(R u65 Z233 65),(R u64 Z3274 64),Z6894,(R u65 Z233 65)⟩,⟨Z986,(R Z4308 u126 126),Z7646,Z986⟩,⟨(R u93 Z1486 93),Z5358,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2269,Z6248,Z2269,Z2269⟩⟩,⟨⟨Z385,Z3495,(R (R Z7072 u16 16) u80 80),Z385⟩,⟨Z1116,(R (R Z4681 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5580,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2412 109),Z6416,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z542,Z3718,(R (R Z7297 u16 16) u80 80),Z542⟩,⟨(R u56 Z1208 56),(R (R Z4835 u60 60) u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1864,(R (R (R Z5860 u60 60) u124 124) u126 126),Z1864,Z1864⟩,⟨(R u49 Z2589 49),Z6590,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2971,Z6803,(R u65 Z117 65)⟩,⟨Z776,Z4099,(R (R Z7486 u16 16) u80 80),Z776⟩,⟨Z1391,(R Z5176 u126 126),Z1391,Z1391⟩,⟨Z2185,Z6122,Z2185,Z2185⟩⟩,⟨⟨Z286,Z3333,(R (R Z6941 u16 16) u80 80),Z286⟩,⟨Z1003,Z4388,Z7678,Z1003⟩,⟨(R u29 Z1503 29),(R (R Z5416 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2299 45),Z6288,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z455,Z3542,Z7118,Z455⟩,⟨Z1139,(R (R Z4726 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1763,(R (R Z5651 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u49 Z2497 49),Z6456,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z564,Z3765,(R (R Z7398 u16 16) u80 80),Z564⟩,⟨Z1230,(R (R Z4902 u60 60) u124 124),Z1230,Z1230⟩,⟨Z1957,(R (R Z5972 u16 16) u80 80),Z1957,Z1957⟩,⟨(R Z2652 u60 60),Z6662,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2677 u120 120),Z6676,(R u1 Z5 1)⟩,⟨Z573,Z3794,(R (R Z7404 u16 16) u80 80),Z573⟩,⟨Z1244,(R (R Z4918 u60 60) u124 124),Z1244,Z1244⟩,⟨Z1967,Z5981,Z1967,Z1967⟩⟩,⟨⟨(R u65 Z128 65),(R Z2996 u124 124),Z6812,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4119,Z7498,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1400,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1400,Z1400⟩,⟨Z2191,Z6134,Z2191,Z2191⟩⟩,⟨⟨Z293,Z3353,Z6950,Z293⟩,⟨Z1008,Z4447,Z7700,Z1008⟩,⟨(R u29 Z1509 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2313 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z471,Z3577,Z7142,Z471⟩,⟨Z1145,(R Z4732 u126 126),Z1145,Z1145⟩,⟨(R Z1788 u39 39),(R Z5678 u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2508 113),Z6470,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2754,Z6735,(R u65 Z26 65)⟩,⟨Z601,Z3854,(R (R Z7423 u16 16) u80 80),Z601⟩,⟨Z1311,Z4978,Z1311,Z1311⟩,⟨(R u103 Z2022 103),Z6014,(R u103 Z2022 103),(R u103 Z2022 103)⟩⟩,⟨⟨Z166,(R Z3050 u124 124),Z6839,Z166⟩,⟨Z923,(R Z4182 u126 126),Z7552,Z923⟩,⟨Z1424,(R (R Z5282 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2224,Z6182,Z2224,Z2224⟩⟩,⟨⟨Z329,Z3412,Z6983,Z329⟩,⟨Z1030,(R (R Z4544 u60 60) u124 124),Z7776,Z1030⟩,⟨(R u93 Z1580 93),Z5480,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2330 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z497,Z3633,(R (R Z7193 u16 16) u80 80),Z497⟩,⟨Z1175,Z4774,Z1175,Z1175⟩,⟨Z1828,(R Z5745 u126 126),Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z6516,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2835 u120 120),Z6759,(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z3976,(R (R Z7442 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1344,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1344,Z1344⟩,⟨(R u109 Z2121 109),Z6058,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z190,Z3255,Z6867,Z190⟩,⟨Z959,Z4256,Z7623,Z959⟩,⟨(R Z1461 u124 124),(R Z5325 u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2247,Z6220,Z2247,Z2247⟩⟩,⟨⟨Z356,Z3458,Z7031,Z356⟩,⟨(R u93 Z1077 93),(R (R Z4611 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1654 u128 128),(R (R Z5539 u60 60) u124 124),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2381 u126 126),Z6382,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z518,Z3672,Z7242,Z518⟩,⟨Z1197,Z4808,Z1197,Z1197⟩,⟨Z1853,(R (R Z5804 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6560,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u113 Z2921 113),(R (R Z6788 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z741,(R Z4043 u126 126),(R (R Z7470 u16 16) u80 80),Z741⟩,⟨Z1370,Z5133,Z1370,Z1370⟩,⟨Z2172,Z6096,Z2172,Z2172⟩⟩,⟨⟨Z263,Z3317,Z6910,Z263⟩,⟨Z992,Z4332,Z7653,Z992⟩,⟨(R u93 Z1491 93),Z5376,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2277,Z6260,Z2277,Z2277⟩⟩,⟨⟨(R u104 Z395 104),Z3503,(R (R Z7078 u16 16) u80 80),(R u104 Z395 104)⟩,⟨Z1121,Z4691,Z1121,Z1121⟩,⟨Z1734,(R (R Z5605 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6430,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z548,Z3729,(R (R Z7304 u16 16) u80 80),Z548⟩,⟨Z1213,Z4859,Z1213,Z1213⟩,⟨Z1924,(R (R (R Z5872 u60 60) u124 124) u126 126),Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z6632,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2681,Z6692,(R u1 Z11 1)⟩,⟨Z580,Z3821,(R (R Z7408 u16 16) u80 80),Z580⟩,⟨(R Z1251 u120 120),Z4936,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5986,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩⟩,⟨⟨Z141,Z3018,Z6819,Z141⟩,⟨Z883,Z4130,Z7506,Z883⟩,⟨Z1407,Z5198,Z1407,Z1407⟩,⟨Z2209,Z6146,Z2209,Z2209⟩⟩,⟨⟨Z297,Z3373,Z6959,Z297⟩,⟨Z1018,(R Z4463 u126 126),Z7718,Z1018⟩,⟨(R u93 Z1529 93),(R Z5441 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2317 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z478,Z3585,Z7158,Z478⟩,⟨Z1154,Z4737,Z1154,Z1154⟩,⟨(R u103 Z1798 103),Z5697,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2512 113),Z6478,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2782 u120 120) u126 126),Z6742,(R u65 Z30 65)⟩,⟨Z611,Z3868,(R (R Z7428 u16 16) u80 80),Z611⟩,⟨Z1318,(R (R Z4999 u60 60) u124 124),Z1318,Z1318⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6022,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩⟩,⟨⟨Z174,(R u45 (R u29 Z3124 29) 45),Z6844,Z174⟩,⟨Z928,Z4203,Z7571,Z928⟩,⟨(R Z1437 u60 60),(R (R Z5300 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2231,Z6192,Z2231,Z2231⟩⟩,⟨⟨(R u103 Z335 103),Z3422,Z6995,(R u103 Z335 103)⟩,⟨Z1034,Z4563,Z7780,Z1034⟩,⟨(R u93 Z1590 93),(R Z5501 u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z501,Z3641,(R (R Z7198 u16 16) u80 80),Z501⟩,⟨Z1180,Z4787,Z1180,Z1180⟩,⟨Z1838,Z5754,Z1838,Z1838⟩,⟨(R u49 Z2529 49),Z6528,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u56 Z2845 56) 64),Z6767,(R u65 Z63 65)⟩,⟨(R Z692 u16 16),Z3988,(R (R Z7448 u16 16) u80 80),(R Z692 u16 16)⟩,⟨Z1349,(R (R Z5070 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2136,Z6068,Z2136,Z2136⟩⟩,⟨⟨Z194,(R Z3261 u128 128),Z6872,Z194⟩,⟨Z968,Z4275,Z7636,Z968⟩,⟨(R u29 Z1470 29),Z5335,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2255,Z6228,Z2255,Z2255⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3464,Z7056,(R (R Z375 u16 16) u40 40)⟩,⟨Z1096,(R Z4616 u126 126),Z1096,Z1096⟩,⟨(R (R Z1658 u80 80) u128 128),Z5566,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2386 45),Z6402,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z525,Z3679,Z7273,Z525⟩,⟨Z1201,Z4816,Z1201,Z1201⟩,⟨(R u104 Z1857 104),(R Z5816 u126 126),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2576 49),Z6576,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u113 Z2939 113),Z6793,(R u1 Z100 1)⟩,⟨Z750,Z4062,(R (R Z7475 u16 16) u80 80),Z750⟩,⟨Z1382,Z5148,Z1382,Z1382⟩,⟨Z2177,Z6108,Z2177,Z2177⟩⟩,⟨⟨Z275,Z3321,(R (R Z6933 u16 16) u80 80),Z275⟩,⟨Z996,Z4350,Z7667,Z996⟩,⟨(R u93 Z1495 93),(R (R Z5387 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2286,Z6272,Z2286,Z2286⟩⟩,⟨⟨(R u1 Z408 1),Z3528,Z7100,(R u1 Z408 1)⟩,⟨Z1128,(R Z4702 u126 126),Z1128,Z1128⟩,⟨Z1749,Z5618,Z1749,Z1749⟩,⟨(R (R Z2457 u16 16) u40 40),Z6438,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z556,Z3738,Z7327,Z556⟩,⟨(R u56 Z1217 56),(R (R Z4873 u60 60) u124 124),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z1945 u40 40),Z5958,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2614 113),Z6642,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u113 Z2714 113),(R (R Z6716 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z588 u16 16),Z3830,(R (R Z7413 u16 16) u80 80),(R Z588 u16 16)⟩,⟨(R u93 Z1281 93),(R (R Z4949 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5994,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩⟩,⟨⟨Z158,Z3042,Z6824,Z158⟩,⟨Z904,Z4151,Z7515,Z904⟩,⟨Z1411,(R Z5220 u126 126),Z1411,Z1411⟩,⟨Z2213,Z6156,Z2213,Z2213⟩⟩,⟨⟨Z302,Z3384,Z6966,Z302⟩,⟨Z1022,Z4492,Z7737,Z1022⟩,⟨Z1553,(R (R Z5461 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2321 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z485,Z3594,Z7167,Z485⟩,⟨Z1165,(R (R Z4748 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u103 Z1810 103),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2516 113),Z6494,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z2786 u120 120) u126 126),Z6746,Z35⟩,⟨Z615,Z3876,(R (R Z7432 u16 16) u80 80),Z615⟩,⟨Z1324,(R (R Z5018 u60 60) u124 124),Z1324,Z1324⟩,⟨(R u104 Z2067 104),Z6036,(R u104 Z2067 104),(R u104 Z2067 104)⟩⟩,⟨⟨Z181,(R u109 (R u93 Z3151 93) 109),Z6851,Z181⟩,⟨Z932,Z4229,Z7576,Z932⟩,⟨Z1442,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1442,Z1442⟩,⟨Z2237,Z6200,Z2237,Z2237⟩⟩,⟨⟨(R u103 Z342 103),Z3433,Z7003,(R u103 Z342 103)⟩,⟨Z1038,(R (R Z4578 u60 60) u124 124),Z7821,Z1038⟩,⟨(R u93 Z1594 93),(R Z5508 u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2338 45),Z6354,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z505,Z3647,Z7208,Z505⟩,⟨Z1184,Z4794,Z1184,Z1184⟩,⟨(R u104 Z1845 104),(R Z5772 u126 126),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2549 113),Z6544,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u56 Z2853 56),(R (R Z6779 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z696,Z4008,(R (R Z7454 u16 16) u80 80),Z696⟩,⟨Z1356,Z5081,Z1356,Z1356⟩,⟨Z2156,Z6080,Z2156,Z2156⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3268 64),Z6879,(R u65 Z226 65)⟩,⟨Z983,Z4291,Z7641,Z983⟩,⟨(R u29 Z1483 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2265 u60 60),Z6242,(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨Z380,Z3489,(R (R Z7069 u16 16) u80 80),Z380⟩,⟨Z1111,(R (R Z4663 u60 60) u124 124),Z1111,Z1111⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5575 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2409 109),Z6410,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z536,Z3712,(R (R Z7294 u16 16) u80 80),Z536⟩,⟨(R u56 Z1205 56),(R (R Z4823 u60 60) u124 124),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u104 Z1861 104),(R (R (R Z5850 u60 60) u124 124) u126 126),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2586 49),Z6584,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2956,Z6800,(R u1 Z104 1)⟩,⟨(R Z772 u80 80),Z4084,(R (R Z7481 u16 16) u80 80),(R Z772 u80 80)⟩,⟨Z1388,(R (R Z5162 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2182,Z6114,Z2182,Z2182⟩⟩,⟨⟨Z282,Z3326,(R (R Z6937 u16 16) u80 80),Z282⟩,⟨Z1000,(R Z4364 u126 126),Z7671,Z1000⟩,⟨(R u93 Z1499 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2293 u124 124),Z6282,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3538,Z7112,(R u65 Z441 65)⟩,⟨Z1135,(R (R (R Z4722 u60 60) u124 124) u126 126),Z1135,Z1135⟩,⟨Z1760,(R (R Z5640 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2490 49),Z6450,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z561,Z3760,Z7338,Z561⟩,⟨(R u56 Z1221 56),(R (R Z4895 u60 60) u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z1950 u40 40),Z5966,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2626,Z6656,Z2626,Z2626⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2744,Z6731,(R u65 Z22 65)⟩,⟨Z594,Z3845,(R (R Z7418 u16 16) u80 80),Z594⟩,⟨(R u93 Z1293 93),Z4969,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2015 103),Z6006,(R u103 Z2015 103),(R u103 Z2015 103)⟩⟩,⟨⟨Z162,(R Z3046 u124 124),Z6829,Z162⟩,⟨Z908,Z4165,Z7532,Z908⟩,⟨Z1415,Z5253,Z1415,Z1415⟩,⟨Z2219,Z6172,Z2219,Z2219⟩⟩,⟨⟨Z308,Z3394,Z6976,Z308⟩,⟨Z1026,Z4516,Z7751,Z1026⟩,⟨(R u29 Z1565 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2325 109),(R (R Z6329 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z491,Z3614,(R (R Z7189 u16 16) u80 80),Z491⟩,⟨Z1170,Z4761,Z1170,Z1170⟩,⟨Z1821,(R (R Z5735 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2521 113),Z6506,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u103 Z2827 103),Z6752,(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z3881,(R (R Z7438 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1329,(R (R Z5044 u60 60) u124 124),Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z6050,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨Z186,Z3183,Z6863,Z186⟩,⟨Z941,(R (R Z4244 u60 60) u124 124),Z7613,Z941⟩,⟨Z1450,Z5317,Z1450,Z1450⟩,⟨Z2241,Z6212,Z2241,Z2241⟩⟩,⟨⟨(R u103 Z346 103),Z3452,Z7018,(R u103 Z346 103)⟩,⟨Z1042,Z4587,Z7834,Z1042⟩,⟨(R Z1627 u16 16),Z5527,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2359 109),Z6368,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z509,Z3653,Z7235,Z509⟩,⟨Z1192,Z4800,Z1192,Z1192⟩,⟨(R u104 Z1849 104),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2553 113),Z6552,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2893,(R (R Z6783 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z719 u80 80),Z4023,(R (R Z7458 u16 16) u80 80),(R Z719 u80 80)⟩,⟨Z1360,(R (R Z5112 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2164,Z6088,Z2164,Z2164⟩⟩,⟨⟨Z244,(R u64 (R u56 Z3278 56) 64),Z6895,Z244⟩,⟨Z988,Z4314,Z7647,Z988⟩,⟨(R u93 Z1487 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2270,Z6252,Z2270,Z2270⟩⟩,⟨⟨(R u104 Z386 104),Z3496,(R (R Z7073 u16 16) u80 80),(R u104 Z386 104)⟩,⟨Z1117,(R (R Z4683 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6422,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z543,Z3719,(R (R Z7298 u16 16) u80 80),Z543⟩,⟨Z1209,Z4839,Z1209,Z1209⟩,⟨Z1868,(R (R Z5861 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u49 Z2590 49),Z6592,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2992,Z6806,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4110 u60 60) u124 124),Z7489,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1392,(R (R Z5180 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2186,Z6124,Z2186,Z2186⟩⟩,⟨⟨Z288,Z3335,(R (R Z6942 u16 16) u80 80),Z288⟩,⟨Z1004,(R (R Z4410 u60 60) u124 124),Z7679,Z1004⟩,⟨(R u29 Z1505 29),Z5420,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z459,Z3566,Z7123,Z459⟩,⟨Z1140,(R (R Z4727 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1765,(R (R Z5660 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2498 49),Z6458,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z565,Z3767,(R (R Z7399 u16 16) u80 80),Z565⟩,⟨Z1232,(R Z4903 u126 126),Z1232,Z1232⟩,⟨(R u104 Z1961 104),Z5974,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2664,Z6664,Z2664,Z2664⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2678 u124 124),Z6678,(R u1 Z8 1)⟩,⟨Z574,Z3797,(R (R Z7405 u16 16) u80 80),Z574⟩,⟨Z1248,Z4920,Z1248,Z1248⟩,⟨Z1969,Z5982,Z1969,Z1969⟩⟩,⟨⟨(R u65 Z129 65),(R Z2997 u126 126),Z6813,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4123,Z7501,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1402,(R (R Z5191 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2197,Z6136,Z2197,Z2197⟩⟩,⟨⟨Z294,Z3355,Z6952,Z294⟩,⟨Z1009,(R (R Z4458 u60 60) u124 124),Z7702,Z1009⟩,⟨(R u29 Z1510 29),Z5434,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2314 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z472,Z3578,Z7153,Z472⟩,⟨Z1146,Z4733,Z1146,Z1146⟩,⟨Z1789,(R (R Z5690 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2509 113),Z6472,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2770,Z6736,(R u65 Z27 65)⟩,⟨Z605,Z3855,(R (R Z7424 u16 16) u80 80),Z605⟩,⟨Z1315,Z4981,Z1315,Z1315⟩,⟨(R u103 Z2029 103),Z6016,(R u103 Z2029 103),(R u103 Z2029 103)⟩⟩,⟨⟨Z167,Z3051,Z6841,Z167⟩,⟨Z924,(R Z4183 u126 126),Z7554,Z924⟩,⟨Z1425,(R Z5283 u126 126),Z1425,Z1425⟩,⟨Z2225,Z6184,Z2225,Z2225⟩⟩,⟨⟨(R u103 Z330 103),Z3413,Z6987,(R u103 Z330 103)⟩,⟨Z1031,(R Z4548 u126 126),Z7777,Z1031⟩,⟨(R u93 Z1581 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2331 45),(R (R Z6338 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z498,Z3635,(R (R Z7195 u16 16) u80 80),Z498⟩,⟨Z1177,(R (R Z4781 u60 60) u124 124),Z1177,Z1177⟩,⟨Z1832,Z5746,Z1832,Z1832⟩,⟨(R u49 Z2526 49),Z6518,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z2841 56),Z6760,(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z3979,(R (R Z7444 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1345,(R (R Z5055 u60 60) u124 124),Z1345,Z1345⟩,⟨(R u109 Z2122 109),Z6062,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z191,(R Z3258 u128 128),Z6869,Z191⟩,⟨Z960,Z4258,Z7624,Z960⟩,⟨(R Z1463 u124 124),Z5328,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2249,Z6222,Z2249,Z2249⟩⟩,⟨⟨Z359,Z3460,Z7034,Z359⟩,⟨(R u93 Z1082 93),(R (R Z4612 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5548 u60 60) u124 124),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2382,Z6386,Z2382,Z2382⟩⟩,⟨⟨Z519,Z3674,Z7258,Z519⟩,⟨Z1198,(R (R Z4810 u60 60) u124 124),Z1198,Z1198⟩,⟨Z1854,(R (R Z5808 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2558 113),Z6562,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u113 Z2927 113),(R (R Z6789 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z745 u16 16),Z4047,(R (R Z7471 u16 16) u80 80),(R Z745 u16 16)⟩,⟨Z1374,(R (R Z5135 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2173,Z6102,Z2173,Z2173⟩⟩,⟨⟨Z267,Z3318,Z6912,Z267⟩,⟨Z993,Z4334,Z7654,Z993⟩,⟨(R u93 Z1492 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2279,Z6266,Z2279,Z2279⟩⟩,⟨⟨(R u104 Z398 104),Z3505,(R (R Z7079 u16 16) u80 80),(R u104 Z398 104)⟩,⟨Z1122,(R (R Z4698 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1735,Z5610,Z1735,Z1735⟩,⟨(R u109 Z2424 109),Z6432,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z550,Z3732,(R (R Z7305 u16 16) u80 80),Z550⟩,⟨(R u56 Z1214 56),Z4862,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1931,Z5915,Z1931,Z1931⟩,⟨(R u113 Z2605 113),Z6636,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u49 Z2682 49),Z6694,(R u1 Z12 1)⟩,⟨Z581,Z3823,(R (R Z7409 u16 16) u80 80),Z581⟩,⟨(R Z1252 u120 120),Z4939,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5988,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩⟩,⟨⟨Z146,(R Z3023 u60 60),Z6820,Z146⟩,⟨Z894,Z4132,Z7509,Z894⟩,⟨Z1408,Z5203,Z1408,Z1408⟩,⟨Z2210,Z6148,Z2210,Z2210⟩⟩,⟨⟨Z298,Z3375,Z6961,Z298⟩,⟨Z1019,Z4467,Z7724,Z1019⟩,⟨(R u93 Z1531 93),(R Z5452 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2318 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z481,Z3589,Z7159,Z481⟩,⟨Z1155,Z4738,Z1155,Z1155⟩,⟨Z1799,(R (R Z5699 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z6480,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2783 u120 120),Z6743,(R u65 Z31 65)⟩,⟨(R Z612 u80 80),Z3873,(R (R Z7429 u16 16) u80 80),(R Z612 u80 80)⟩,⟨Z1321,(R (R Z5009 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6024,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩⟩,⟨⟨Z175,(R u45 (R u29 Z3125 29) 45),Z6845,Z175⟩,⟨Z929,Z4207,Z7572,Z929⟩,⟨(R Z1438 u60 60),(R (R Z5304 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2232,Z6194,Z2232,Z2232⟩⟩,⟨⟨(R u103 Z336 103),Z3424,Z6996,(R u103 Z336 103)⟩,⟨Z1035,Z4564,Z7785,Z1035⟩,⟨(R u93 Z1591 93),Z5502,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2335 45),(R (R Z6343 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z502,Z3642,(R (R Z7199 u16 16) u80 80),Z502⟩,⟨Z1181,Z4788,Z1181,Z1181⟩,⟨(R Z1839 u40 40),(R (R Z5758 u60 60) u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2530 49),Z6534,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u56 Z2847 56),Z6770,(R u65 Z64 65)⟩,⟨(R Z693 u16 16),Z3990,(R (R Z7449 u16 16) u80 80),(R Z693 u16 16)⟩,⟨Z1353,Z5073,Z1353,Z1353⟩,⟨Z2150,Z6074,Z2150,Z2150⟩⟩,⟨⟨(R u1 Z195 1),Z3263,Z6874,(R u1 Z195 1)⟩,⟨Z970,Z4276,Z7637,Z970⟩,⟨(R u29 Z1473 29),(R (R Z5337 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2257,(R (R Z6234 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3465,Z7058,(R (R Z377 u16 16) u40 40)⟩,⟨Z1102,Z4619,Z1102,Z1102⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5569 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2394 45),Z6404,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z530,Z3707,Z7278,Z530⟩,⟨Z1202,Z4817,Z1202,Z1202⟩,⟨Z1858,(R (R Z5840 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2577 49),Z6578,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2942,Z6795,(R u1 Z101 1)⟩,⟨Z767,Z4071,(R (R Z7476 u16 16) u80 80),Z767⟩,⟨Z1383,Z5150,Z1383,Z1383⟩,⟨Z2178,(R (R Z6110 u16 16) u80 80),Z2178,Z2178⟩⟩,⟨⟨Z276,Z3323,(R (R Z6934 u16 16) u80 80),Z276⟩,⟨Z997,(R (R Z4358 u60 60) u124 124),Z7668,Z997⟩,⟨(R u93 Z1496 93),(R Z5388 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2290,Z6276,Z2290,Z2290⟩⟩,⟨⟨Z429,Z3531,Z7101,Z429⟩,⟨Z1132,(R Z4704 u126 126),Z1132,Z1132⟩,⟨Z1750,(R (R Z5622 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u104 Z2466 104),Z6440,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z557,Z3756,Z7332,Z557⟩,⟨Z1218,(R Z4874 u126 126),Z1218,Z1218⟩,⟨(R Z1946 u40 40),Z5960,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2615 113),Z6644,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2720 113),Z6719,(R u65 Z19 65)⟩,⟨(R Z590 u16 16),Z3841,(R (R Z7414 u16 16) u80 80),(R Z590 u16 16)⟩,⟨(R u93 Z1286 93),Z4959,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5996,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩⟩,⟨⟨Z159,Z3043,Z6825,Z159⟩,⟨Z905,Z4155,Z7516,Z905⟩,⟨Z1412,Z5230,Z1412,Z1412⟩,⟨Z2215,Z6158,Z2215,Z2215⟩⟩,⟨⟨Z303,Z3385,Z6971,Z303⟩,⟨Z1023,(R (R Z4502 u60 60) u124 124),Z7738,Z1023⟩,⟨(R u29 Z1555 29),Z5464,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z486,Z3595,Z7170,Z486⟩,⟨Z1166,Z4750,Z1166,Z1166⟩,⟨Z1815,(R (R Z5706 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2517 113),Z6496,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2787,(R (R Z6749 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z616 u80 80),Z3877,(R (R Z7434 u16 16) u80 80),(R Z616 u80 80)⟩,⟨Z1325,(R (R Z5026 u60 60) u124 124),Z1325,Z1325⟩,⟨(R u104 Z2069 104),Z6038,(R u104 Z2069 104),(R u104 Z2069 104)⟩⟩,⟨⟨Z182,(R u64 Z3169 64),Z6852,Z182⟩,⟨Z933,Z4231,Z7582,Z933⟩,⟨Z1444,(R (R Z5311 u60 60) u124 124),Z1444,Z1444⟩,⟨Z2238,Z6206,Z2238,Z2238⟩⟩,⟨⟨Z343,Z3434,Z7004,Z343⟩,⟨Z1039,(R (R Z4579 u60 60) u124 124),Z7823,Z1039⟩,⟨(R u93 Z1595 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2339 45),Z6358,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z506,Z3649,Z7209,Z506⟩,⟨Z1187,(R (R Z4796 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1846,Z5773,Z1846,Z1846⟩,⟨(R u113 Z2550 113),Z6546,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 (R u56 Z2855 56) 64),(R (R Z6780 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z714,Z4010,(R (R Z7455 u16 16) u80 80),Z714⟩,⟨Z1357,Z5093,Z1357,Z1357⟩,⟨Z2157,Z6082,Z2157,Z2157⟩⟩,⟨⟨(R u65 Z227 65),(R u64 (R u56 Z3272 56) 64),(R (R Z6886 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z984,(R (R Z4302 u60 60) u124 124),Z7643,Z984⟩,⟨(R u93 Z1484 93),Z5353,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2266 u60 60),Z6244,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z382,Z3491,(R (R Z7070 u16 16) u80 80),Z382⟩,⟨Z1113,(R (R Z4664 u60 60) u124 124),Z1113,Z1113⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5578 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6412,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z539,Z3715,(R (R Z7295 u16 16) u80 80),Z539⟩,⟨Z1206,Z4829,Z1206,Z1206⟩,⟨(R u104 Z1862 104),(R (R Z5851 u60 60) u124 124),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2587 49),Z6586,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2965,Z6801,(R u65 Z115 65)⟩,⟨(R Z773 u80 80),Z4087,(R (R Z7483 u16 16) u80 80),(R Z773 u80 80)⟩,⟨Z1389,(R Z5163 u126 126),Z1389,Z1389⟩,⟨Z2183,Z6118,Z2183,Z2183⟩⟩,⟨⟨Z283,Z3327,(R (R Z6939 u16 16) u80 80),Z283⟩,⟨Z1001,Z4370,Z7673,Z1001⟩,⟨Z1500,(R Z5410 u126 126),Z1500,Z1500⟩,⟨(R Z2294 u124 124),Z6284,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3539,Z7113,(R u65 Z446 65)⟩,⟨Z1137,(R (R (R Z4723 u60 60) u124 124) u126 126),Z1137,Z1137⟩,⟨Z1761,(R (R Z5644 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2494 49),Z6452,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z562,Z3761,Z7340,Z562⟩,⟨Z1228,(R Z4896 u126 126),Z1228,Z1228⟩,⟨(R u104 Z1951 104),Z5968,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2628,Z6658,Z2628,Z2628⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z2748 56),Z6732,(R u65 Z23 65)⟩,⟨Z595,Z3847,(R (R Z7419 u16 16) u80 80),Z595⟩,⟨Z1304,Z4972,Z1304,Z1304⟩,⟨(R u103 Z2016 103),Z6008,(R u103 Z2016 103),(R u103 Z2016 103)⟩⟩,⟨⟨Z163,(R Z3047 u124 124),Z6833,Z163⟩,⟨Z920,Z4167,Z7534,Z920⟩,⟨Z1416,(R (R Z5255 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2220,(R (R Z6174 u16 16) u80 80),Z2220,Z2220⟩⟩,⟨⟨Z321,Z3395,Z6977,Z321⟩,⟨Z1027,Z4534,Z7754,Z1027⟩,⟨(R u29 Z1567 29),Z5474,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2326 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z492,Z3615,(R (R Z7190 u16 16) u80 80),Z492⟩,⟨Z1171,(R (R Z4765 u60 60) u124 124),Z1171,Z1171⟩,⟨Z1822,(R (R Z5740 u60 60) u124 124),Z1822,Z1822⟩,⟨Z2522,Z6508,Z2522,Z2522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u103 Z2830 103),Z6753,(R u1 Z40 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z3885,(R (R Z7439 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1335,(R (R Z5048 u60 60) u124 124),Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z6052,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z187,Z3211,Z6864,Z187⟩,⟨Z954,(R Z4247 u126 126),Z7614,Z954⟩,⟨Z1451,Z5318,Z1451,Z1451⟩,⟨Z2242,Z6214,Z2242,Z2242⟩⟩,⟨⟨Z347,Z3454,Z7022,Z347⟩,⟨(R u29 Z1044 29),Z4588,Z7837,(R u29 Z1044 29)⟩,⟨Z1637,(R (R Z5529 u60 60) u124 124),Z1637,Z1637⟩,⟨(R u109 Z2360 109),Z6374,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z510,Z3654,Z7238,Z510⟩,⟨Z1193,Z4802,Z1193,Z1193⟩,⟨(R u104 Z1850 104),(R (R Z5787 u60 60) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2554 113),Z6554,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨Z87,(R u49 Z2895 49),(R (R Z6784 u16 16) u80 80),Z87⟩,⟨(R Z720 u80 80),(R (R Z4038 u60 60) u124 124),(R (R Z7459 u16 16) u80 80),(R Z720 u80 80)⟩,⟨Z1362,Z5117,Z1362,Z1362⟩,⟨Z2166,Z6090,Z2166,Z2166⟩⟩,⟨⟨Z247,(R u64 (R u56 Z3279 56) 64),(R (R Z6902 u16 16) u80 80),Z247⟩,⟨Z989,Z4316,Z7648,Z989⟩,⟨(R u93 Z1488 93),Z5363,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2272,Z6254,Z2272,Z2272⟩⟩,⟨⟨(R u104 Z389 104),Z3498,(R (R Z7075 u16 16) u80 80),(R u104 Z389 104)⟩,⟨Z1118,(R (R Z4684 u60 60) u124 124),Z1118,Z1118⟩,⟨Z1712,(R (R Z5585 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u109 Z2420 109),Z6424,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z544,Z3724,(R (R Z7300 u16 16) u80 80),Z544⟩,⟨(R u56 Z1210 56),(R (R Z4846 u60 60) u124 124),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2591 49),Z6594,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2993 u124 124) u126 126),Z6807,(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4111 u60 60) u124 124),Z7490,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1394,(R Z5181 u126 126),Z1394,Z1394⟩,⟨Z2187,Z6126,Z2187,Z2187⟩⟩,⟨⟨Z290,Z3337,(R (R Z6943 u16 16) u80 80),Z290⟩,⟨Z1005,(R (R Z4412 u60 60) u124 124),Z7692,Z1005⟩,⟨(R u29 Z1506 29),Z5421,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2304 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z460,Z3572,Z7132,Z460⟩,⟨Z1142,(R (R Z4728 u60 60) u124 124),Z1142,Z1142⟩,⟨Z1774,Z5666,Z1774,Z1774⟩,⟨(R u49 Z2505 49),Z6460,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z567,Z3773,(R (R Z7400 u16 16) u80 80),Z567⟩,⟨Z1235,Z4906,Z1235,Z1235⟩,⟨(R u104 Z1962 104),Z5976,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2670,Z6666,Z2670,Z2670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40256 ok40256)
