import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s29274 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117653516083216) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 6715389547731715719196) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827885064449117683724) (lf 918834387058524214) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826572574767) (lf 127552879132686) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 4899086345) (lf 92369916395560) (lf 4899086345) (lf 4899086345)) (node (lf 11142328842320922066958) (lf 7895981169550786134046) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 990910679371776148) (lf 972862741059141644) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1040507) (lf 9002902910864219226148) (lf 1040507) (lf 1040507))) (node (node (lf 44531361898505) (lf 112163273179212) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655849) (lf 810740300359565352) (lf 3825655849) (lf 3825655849)) (node (lf 8389369933) (lf 16846274670) (lf 8389369933) (lf 8389369933)) (node (lf 3162407) (lf 9002947964452679057476) (lf 3162407) (lf 3162407))) (node (node (lf 253979) (lf 94564442800144) (lf 253979) (lf 253979)) (node (lf 14430036103) (lf 7379508373079091216430) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 8559964864919107715080) (lf 7986815079) (lf 7986815079)) (lf 3473761))) (node (node (node (lf 1335435) (lf 878297595318222876) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 783712105525526556) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040730823) (lf 963880278936961096) (lf 16040730823) (lf 16040730823)) (node (lf 7986896979) (lf 7969885233938512265236) (lf 7986896979) (lf 7986896979))) (node (node (lf 13624254603) (lf 878300895061114926) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 7527082316872943042590) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881991) (lf 1130533258775068692) (lf 122610110881991) (lf 122610110881991)) (node (lf 115457101795695841518534718) (lf 8560226090190170095654) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1220629) (lf 7516979267) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 963862687556223016) (lf 2056347) (lf 2056347)) (node (lf 12986944728738600517712) (lf 1130517868833275972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359031)) (node (node (lf 1302559) (lf 98962489376784) (lf 1302559) (lf 1302559)) (node (lf 57730333745221) (lf 900815591307804718) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 972852292208754696) (lf 15503777959) (lf 15503777959)) (lf 3178861))) (node (node (node (lf 11074084997) (lf 85770363232284) (lf 11074084997) (lf 11074084997)) (node (lf 127554691563656) (lf 900805694897848348) (lf 127554691563656) (lf 127554691563656)) (node (lf 1712209) (lf 112158508449868) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 129752439291926) (lf 2007221) (lf 2007221))) (node (node (lf 112711552835723) (lf 98966986260532) (lf 112711552835723) (lf 112711552835723)) (node (lf 99517816152213) (lf 918821191845249054) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401673) (lf 1130494776941264932) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 129755660517446) (lf 3211529) (lf 3211529))) (node (node (lf 5838725143) (lf 774704900767711248) (lf 5838725143) (lf 5838725143)) (node (lf 614467) (lf 6715425585324827770924) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1130533262130511942) (lf 1990887) (lf 1990887)) (lf 3227975)) (node (node (lf 1400995) (lf 112156629106704) (lf 1400995) (lf 1400995)) (node (lf 119310502125705) (lf 95665968349230) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638012073) (lf 6051198665889813790732) (lf 15638012073) (lf 15638012073)) (lf 3211639))) (node (node (node (lf 4764917767) (lf 86868935073822) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 85770363600924) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1728659) (lf 1130485978969063432) (lf 1728659) (lf 1728659)) (node (lf 135805995245751) (lf 127554355527716) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 25840603750407) (lf 963880284506996808) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424633258007) (lf 7379472340983537303592) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810635) (lf 1130517866820010022) (lf 1810635) (lf 1810635)) (node (lf 3391773) (lf 135255903092846) (lf 3391773) (lf 3391773))) (node (node (lf 1543675913) (lf 963857187447488528) (lf 1543675913) (lf 1543675913)) (node (lf 15369576645) (lf 7896125292435443646508) (lf 15369576645) (lf 15369576645)) (node (lf 7852564549) (lf 1130534363923857512) (lf 7852564549) (lf 7852564549)) (lf 3244369)) (node (node (lf 6641602578041397330052) (lf 6641539521041959993372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262142083443753096) (lf 918833288486420532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 6051198666989325418510) (lf 62129722466349) (lf 62129722466349)) (lf 3441023)))) (node (node (node (node (lf 548875) (lf 7516741648) (lf 548875) (lf 548875)) (node (lf 127005338427527) (lf 774704904257503260) (lf 127005338427527) (lf 127005338427527)) (node (lf 121510062301381) (lf 963870383332311094) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503521126143666995246) (lf 82473304375316) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 110512261111943) (lf 810742501865848876) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384971431) (lf 774706005782396958) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269854576788) (lf 1130531059349127182) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 68727329366077) (lf 11140530214) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1225023080250851340) (lf 112158642372675) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 499755) (lf 7527172394363048755240) (lf 499755) (lf 499755)) (node (lf 1810589) (lf 138001997414456) (lf 1810589) (lf 1810589)) (node (lf 3326247) (lf 9002983993249698086980) (lf 3326247) (lf 3326247))) (node (node (lf 1269907) (lf 810743593928343568) (lf 1269907) (lf 1269907)) (node (lf 48933166964805) (lf 810743597954924590) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 91268592222216) (lf 7449927751) (lf 7449927751)) (lf 3162467))) (node (node (node (lf 1089541) (lf 900827138327379996) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 7896017197248293535772) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040730767) (lf 109959485063240) (lf 16040730767) (lf 16040730767)) (node (lf 16577880275) (lf 7231862349700968775702) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 107214061436974) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 810734802667208734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 1130494776001740822) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 14496235576) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626131) (lf 8322285635) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107765) (lf 92367433236520) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457315920) (lf 1044942876092203076) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391803)) (node (node (lf 10551960982613777399822) (lf 963870381587218448) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933703852041) (lf 918829989012013102) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129453998121) (lf 7969876220142187741192) (lf 62129453998121) (lf 62129453998121)) (lf 3211631))) (node (node (node (lf 13221601413) (lf 774706001822973982) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 918820092333621276) (lf 11745468587) (lf 11745468587)) (node (lf 53331750395921) (lf 117656066457686) (lf 53331750395921) (lf 53331750395921)) (node (lf 65428660084791) (lf 7969876227838769135638) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 112711552966797) (lf 900819985864613942) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517749035156) (lf 963857188119035934) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777879) (lf 891802896575283236) (lf 1777879) (lf 1777879)) (node (lf 3211535) (lf 127557308317776) (lf 3211535) (lf 3211535))) (node (node (lf 118208171532435) (lf 900805692213133328) (lf 118208171532435) (lf 118208171532435)) (node (lf 1663171) (lf 810742497369554988) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1130522267685158992) (lf 1925315) (lf 1925315)) (lf 3375433)) (node (node (lf 88255274414894044227608610) (lf 117654187327504) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 114912455598217) (lf 819754096549871668) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 6125057699778824273932) (lf 15906726091) (lf 15906726091)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 107212987924510) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 6641584558137745408030) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564352149) (lf 137997836550152) (lf 14564352149) (lf 14564352149)) (node (lf 16577896681) (lf 135250937036836) (lf 16577896681) (lf 16577896681))) (node (node (lf 9961448981879765196806) (lf 109964249923656) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93696104703966975552176150) (lf 6641611585233067819048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 1130534359494672422) (lf 1827019) (lf 1827019)) (node (lf 3522845) (lf 1062957271447273528) (lf 3522845) (lf 3522845))) (node (node (lf 5972877321) (lf 86869874556944) (lf 5972877321) (lf 5972877321)) (node (lf 13758931077) (lf 918828890439909420) (lf 13758931077) (lf 13758931077)) (node (lf 16443580645) (lf 1130538762373087342) (lf 16443580645) (lf 16443580645)) (lf 3490135)) (node (node (lf 8412526040113556504708) (lf 711654510547943452) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679563) (lf 963869284760207412) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 90169483231246) (lf 130307900154029) (lf 130307900154029)) (lf 85766403489808)))) (node (node (node (node (lf 1204357) (lf 8456265744) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 6641611578635998052380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886822541) (lf 100063880413238) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 7305649324896429572116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900812293645844612) (lf 94564442800163) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130853629149326) (lf 7527055295275178770462) (lf 130853629149326) (lf 130853629149326)) (node (lf 48934106488855) (lf 1130493676355878932) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050138345532) (lf 129753513033766) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1543675923) (lf 117655261069379) (lf 1543675923) (lf 1543675923)) (node (lf 1007679) (lf 900812292772921384) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 138004547862584) (lf 8523620447) (lf 8523620447)) (node (lf 3457325) (lf 9002947965552190685254) (lf 3457325) (lf 3457325))) (node (node (lf 10478164980977407000588) (lf 963865983540641808) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874311) (lf 7527091332868290822190) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 107761266884616) (lf 16040927463) (lf 16040927463)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 89620667432988) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 810733703289798684) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966907023) (lf 109959619510344) (lf 14966907023) (lf 14966907023)) (node (lf 2007157) (lf 9002749780780306956310) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 107214061682734) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 819742001116659742) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 1130512368188047382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326211) (lf 16375513144) (lf 3326211) (lf 3326211))) (node (node (lf 10537312389) (lf 8322416675) (lf 10537312389) (lf 10537312389)) (node (lf 4228309039) (lf 6641611587432091074604) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 1130538759554515012) (lf 942183) (lf 942183)) (lf 3547567)) (node (node (lf 1302685) (lf 100064014286864) (lf 1302685) (lf 1302685)) (node (lf 99135754527523827993837576) (lf 963865985285799982) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13282128667113555558440) (lf 7969885227341442498568) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457393))) (node (node (node (lf 1105927) (lf 819741998096760862) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 963856088607408156) (lf 15772016811) (lf 15772016811)) (node (lf 62127843385361) (lf 117656200904790) (lf 62127843385361) (lf 62127843385361)) (node (lf 65427854778423) (lf 7231871364596804927524) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 918828892453707914) (lf 100062001127478) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134152566636692) (lf 86868935573534) (lf 134152566636692) (lf 134152566636692)) (node (lf 761939) (lf 1130531060825522212) (lf 761939) (lf 761939)) (node (lf 3375377) (lf 129756868477016) (lf 3375377) (lf 3375377))) (node (node (lf 118209782210711) (lf 85769423388688) (lf 118209782210711) (lf 118209782210711)) (node (lf 42336097181701) (lf 7527091331768779194412) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 1130537660848177232) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 95119098552453) (lf 7516979216) (lf 95119098552453) (lf 95119098552453)) (node (lf 119311039013001) (lf 900818887963639860) (lf 119311039013001) (lf 119311039013001)) (node (lf 9224444023324234301610) (lf 7305649320498383061004) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 783718705078321192) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 756691606333358110) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832836757) (lf 1130522262853320712) (lf 14832836757) (lf 14832836757)) (node (lf 16577798361) (lf 1044925280483213348) (lf 16577798361) (lf 16577798361))) (node (node (lf 11745222795) (lf 109959619084355) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 783718700582027304) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 2056248) (lf 2056403) (lf 2056403)) (node (lf 3473695) (lf 7674737355146901635140) (lf 3473695) (lf 3473695))) (node (node (lf 5973155861) (lf 92366493253648) (lf 5973155861) (lf 5973155861)) (node (lf 12027664485213765386246) (lf 963864886713696300) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 81372987424776) (lf 15906676933) (lf 15906676933)) (lf 3359067)) (node (node (lf 56628540203047) (lf 6641584557038233780252) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772246155) (lf 98964368916532) (lf 15772246155) (lf 15772246155)) (node (lf 1067481769849749676) (lf 8560027918612425900046) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 92369915805712)))) (node (node (node (node (lf 1204359) (lf 756694358065217564) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 7895990175650529263644) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 100064014860342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171728) (lf 118757188632596) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1138699) (lf 107213927350316) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 783713204902936606) (lf 3691421747) (lf 3691421747)) (node (lf 103366625961301253300994070) (lf 1130511268542185492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14093884496544902529118) (lf 7674728331454972461094) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161191059) (lf 117656200593475) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 918826691282436136) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 891820483057057819) (lf 8523603999) (lf 8523603999)) (node (lf 3506479) (lf 9076770970644182138950) (lf 3506479) (lf 3506479))) (node (node (lf 14832345237) (lf 95665967710224) (lf 14832345237) (lf 14832345237)) (node (lf 57729259986953) (lf 819750798014988334) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 129751499767816) (lf 16040911047) (lf 16040911047)) (lf 3228009))) (node (node (node (lf 4630683653) (lf 85769423708188) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580068) (lf 819740901605031964) (lf 127554691580068) (lf 127554691580068)) (node (lf 1071971074081079438) (lf 963882478899740748) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2007283) (lf 108861718052886) (lf 2007283) (lf 2007283))) (node (node (lf 81000833945388945089052676) (lf 107214464090164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325255864341) (lf 900806794409476126) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 1130533258909286422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 129755526299716) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 13087260784) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 783720899605282860) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 972886381565771846) (lf 1990885) (lf 1990885)) (lf 3293509)) (node (node (lf 352291) (lf 109958679560208) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 95665833902126) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257833) (lf 8560226073697495678984) (lf 15638257833) (lf 15638257833)) (lf 3228021))) (node (node (node (lf 1543626759) (lf 918841536971112478) (lf 1543626759) (lf 1543626759)) (node (lf 11068316684945203691532) (lf 85769423945756) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027423944) (lf 8456732784) (lf 14027423944) (lf 14027423944)) (node (lf 16577880247) (lf 107763145932836) (lf 16577880247) (lf 16577880247))) (node (node (lf 17043571204103) (lf 107214598438966) (lf 17043571204103) (lf 17043571204103)) (node (lf 65424767508519) (lf 86869875228702) (lf 65424767508519) (lf 65424767508519)) (node (lf 778267) (lf 16845684774) (lf 778267) (lf 778267)) (node (lf 3375385) (lf 130857453863016) (lf 3375385) (lf 3375385))) (node (node (lf 963870386419851410) (lf 783713199668314128) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11953940559313576148996) (lf 819749698503360556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258149) (lf 1130534362850115672) (lf 7047258149) (lf 7047258149)) (lf 3457357)) (node (node (lf 125905424130181) (lf 8456634384) (lf 125905424130181) (lf 125905424130181)) (node (lf 7969930299079227113608) (lf 7896125296833490157620) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 59930564993069) (lf 9395699724) (lf 59930564993069) (lf 59930564993069)) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 918841537642201128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 6641602572536254922782) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832672917) (lf 1130537656016338952) (lf 14832672917) (lf 14832672917)) (node (lf 1908953) (lf 8560172045895129923620) (lf 1908953) (lf 1908953))) (node (node (lf 11745353871) (lf 112161125564492) (lf 11745353871) (lf 11745353871)) (node (lf 135252212596902) (lf 7896017203845363302440) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810525) (lf 16846094424) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 9002902928456405270596) (lf 3195173) (lf 3195173))) (node (node (lf 1261056277933637652) (lf 810742494416699408) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 14430052551) (lf 94566322405420) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 675614714654539784) (lf 15369543845) (lf 15369543845)) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 756690507627036700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162573) (lf 900819988549009462) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 91268994875406) (lf 1957999) (lf 1957999)) (lf 109964249595920))))) (node (node (node (node (node (lf 90119) (lf 117660831105040) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 7379472334386467536924) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947084) (lf 918834387863830582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324271) (lf 129751902421006) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 40134926016521) (lf 92369916493864) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594852366) (lf 774706003769131038) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1098999269854691476) (lf 1130522263121756172) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2056435) (lf 8560262117887677497380) (lf 2056435) (lf 2056435))) (node (node (lf 44531361882121) (lf 112158508154947) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639465) (lf 7379517376979811090472) (lf 3825639465) (lf 3825639465)) (node (lf 6241755165) (lf 16846323828) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 9076734940747651481668) (lf 3227943) (lf 3227943))) (node (node (lf 221203) (lf 94565516541968) (lf 221203) (lf 221203)) (node (lf 8486466154191170060422) (lf 7527082325669036064814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 90169080578056) (lf 7047274567) (lf 7047274567)) (lf 3490145))) (node (node (node (lf 1597579) (lf 810733699330375708) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 6715425576528734748700) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027382927) (lf 963880279742267464) (lf 14027382927) (lf 14027382927)) (node (lf 7986896947) (lf 6125057705276382412822) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476787339) (lf 963877534318641198) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 7896017198347805163550) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 1130537656821645332) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 13153894456) (lf 3162371) (lf 3162371))) (node (node (lf 1946329107) (lf 13087146080) (lf 1946329107) (lf 1946329107)) (node (lf 137450900242586) (lf 963862687690440744) (lf 137450900242586) (lf 137450900242586)) (node (lf 12986944728738600517712) (lf 972885277557686299) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424567)) (node (node (lf 10551816850382935736334) (lf 98963563118608) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933166948361) (lf 900815591442022446) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 1044909887320424456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195245))) (node (node (node (lf 13221568645) (lf 107212853723164) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 900805695703154716) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 112158642667596) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 130851950936086) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 98964368547892) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573477) (lf 918821192918990878) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 11007123492) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 130855172161606) (lf 3178765) (lf 3178765))) (node (node (lf 5838921751) (lf 783712100156669968) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 7379508371979579588652) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1130534361642156102) (lf 1892547) (lf 1892547)) (lf 3260743)) (node (node (lf 1466531) (lf 112157702848528) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 7379517383576880857140) (lf 128106595147913) (lf 128106595147913)) (node (lf 1049465172316979368) (lf 81373255860236) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 86868935335966) (lf 4765048839) (lf 4765048839)) (node (lf 95119232770189) (lf 85770363699228) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309215443) (lf 1130493675550572552) (lf 16309215443) (lf 16309215443)) (node (lf 135805189939383) (lf 129753378816036) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9961376916589078724614) (lf 109957605818435) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 65424633159703) (lf 7895981175048344272936) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 1130522264866586662) (lf 2056413) (lf 2056413)) (node (lf 3440925) (lf 891820483057057848) (lf 3440925) (lf 3440925))) (node (node (lf 3825393685) (lf 86867861291024) (lf 3825393685) (lf 3825393685)) (node (lf 13490495621) (lf 918828888426643500) (lf 13490495621) (lf 13490495621)) (node (lf 7852564517) (lf 1130537662458789992) (lf 7852564517) (lf 7852564517)) (lf 3359063)) (node (node (lf 8412526040113757855906) (lf 6715326497336932417564) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 963869282746941492) (lf 1663051) (lf 1663051)) (node (lf 68726792429613) (lf 6051207674188580175886) (lf 68726792429613) (lf 68726792429613)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087146000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 774704905331245084) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130306155323589) (lf 963870384137617462) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 7674521155976508391444) (lf 16040943791) (lf 16040943791))) (node (node (lf 110512261111941) (lf 878300894926897196) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384938639) (lf 6641611579735509680158) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1130533258372415502) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347548) (lf 114360350015526) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1225023080250851336) (lf 112163273293900) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516147) (lf 7896107275837910876200) (lf 516147) (lf 516147)) (node (lf 14832738461) (lf 138002668585016) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 9076770969544670511172) (lf 3457321) (lf 3457321))) (node (node (lf 1269899) (lf 819750793317302288) (lf 1269899) (lf 1269899)) (node (lf 57729259987013) (lf 810743598760230958) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 747672308692598792) (lf 7986798663) (lf 7986798663)) (lf 3195235))) (node (node (node (lf 872488965) (lf 918820090991370268) (lf 872488965) (lf 872488965)) (node (lf 10920724715757726105608) (lf 810733701276532764) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16040681671) (lf 109959619280968) (lf 16040681671) (lf 16040681671)) (node (lf 16577880243) (lf 7305649325995941199894) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559947) (lf 95665028186147) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 810734802801426462) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 16845553686) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227907) (lf 15570108472) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 13087244384) (lf 10537312403) (lf 10537312403)) (node (lf 4094009373) (lf 92367299149864) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401323098192) (lf 1130531062973005892) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3506491)) (node (node (lf 10671546511) (lf 100062001020944) (lf 10671546511) (lf 10671546511)) (node (lf 57729796874249) (lf 918829989817319470) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 8560172030501967134728) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 878296495940796446) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 918820093407363100) (lf 11611234443) (lf 11611234443)) (node (lf 62127843418129) (lf 117656200675414) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826975162455) (lf 8560226081394077073430) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 774704907278172292) (lf 900827140072210486) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134152566751396) (lf 963857189192777758) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564384969) (lf 1130512369127571492) (lf 14564384969) (lf 14564384969)) (node (lf 3244303) (lf 129756331606096) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 918820090991050768) (lf 118209782145171) (lf 118209782145171)) (node (lf 1728707) (lf 810742498443296812) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1044949473161969744) (lf 1925283) (lf 1925283)) (lf 3457353)) (node (node (lf 88255274378863047984037892) (lf 117655261069328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 819754096684089396) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 90169349013516) (lf 15906726059) (lf 15906726059)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 86869874860062) (lf 13355786375) (lf 13355786375)) (node (lf 95119165653132) (lf 7379454321087469649950) (lf 95119165653132) (lf 95119165653132)) (node (lf 14161584277) (lf 1130511267736879112) (lf 14161584277) (lf 14161584277)) (node (lf 16577896665) (lf 882795691481956388) (lf 16577896665) (lf 16577896665))) (node (node (lf 9961448981879698046982) (lf 109959484866627) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123407757334) (lf 6715398561528040243240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 1130537658029604902) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 936857579513495608) (lf 3359007) (lf 3359007))) (node (node (lf 5973155863) (lf 783718697226534928) (lf 5973155863) (lf 5973155863)) (node (lf 8412634141899923931268) (lf 963864884700430380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 76974940848136) (lf 15638241477) (lf 15638241477)) (lf 3539287)) (node (node (lf 1368103) (lf 711654511353249820) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 98963563479092) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 738668407972724750) (lf 130307497500845) (lf 130307497500845)) (lf 107212852920336)))) (node (node (node (node (lf 1335429) (lf 13087260688) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 6715398554930970476572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132676) (lf 100064014630966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946257) (lf 8560027921910960783380) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 900812293645844612) (lf 94568939520044) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130853629116558) (lf 7895990176750040891422) (lf 130853629116558) (lf 130853629116558)) (node (lf 65426915254295) (lf 1130494775867523092) (lf 65426915254295) (lf 65426915254295)) (node (lf 114852565098911132447113276) (lf 135251071254566) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3422724115) (lf 117660831318102) (lf 3422724115) (lf 3422724115)) (node (lf 417835) (lf 900812292907139112) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 138004682096696) (lf 6510338079) (lf 6510338079)) (node (lf 3359023) (lf 9076734941847163109446) (lf 3359023) (lf 3359023))) (node (node (lf 10478164998020038606868) (lf 95663954444304) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 44535120453641) (lf 7896026214343152943150) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 114358336749576) (lf 15638257863) (lf 15638257863)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 85768349966364) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 7527091322972686172188) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040648847) (lf 963882476886474828) (lf 16040648847) (lf 16040648847)) (node (lf 68727329415221) (lf 9076536757075279380502) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42333143965709) (lf 918833285130903604) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538930286629) (lf 819742001921966110) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 1130517865746268182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3350935) (lf 16509747256) (lf 3350935) (lf 3350935))) (node (node (lf 12147990677) (lf 13087244400) (lf 12147990677) (lf 12147990677)) (node (lf 4228309023) (lf 6715398563727063498796) (lf 4228309023) (lf 4228309023)) (node (lf 106994141370981130044981282) (lf 936857584546742342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821)) (node (node (lf 1294492) (lf 918844280247222288) (lf 1294492) (lf 1294492)) (node (lf 99135754527527676485861384) (lf 963865986091106350) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960348811304) (lf 8560181037701221892104) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3482023))) (node (node (node (lf 1006706695) (lf 900806791725080606) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 963856089681149980) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 8322416736) (lf 62128917192721) (lf 62128917192721)) (node (lf 13798732086116386390070) (lf 7969741127546529169444) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 918828892453707908) (lf 107214598307894) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 86869740879902) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 1130533259848810532) (lf 761931) (lf 761931)) (node (lf 3408145) (lf 130856380121176) (lf 3408145) (lf 3408145))) (node (node (lf 118209782145159) (lf 85770228695056) (lf 118209782145159) (lf 118209782145159)) (node (lf 11953940561512800755778) (lf 7896026213243641315372) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7315726437) (lf 1130538760359821392) (lf 7315726437) (lf 7315726437)) (lf 3342667)) (node (node (lf 125905692598437) (lf 8322285584) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035209) (lf 900818889037381684) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 7969732107153134878732) (lf 1941613) (lf 1941613)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 900812289282998307) (lf 11208417415) (lf 11208417415)) (node (lf 129753983254668) (lf 756691607138664478) (lf 129753983254668) (lf 129753983254668)) (node (lf 16443449541) (lf 1130531058946473992) (lf 16443449541) (lf 16443449541)) (node (lf 2007273) (lf 1107975676205924388) (lf 2007273) (lf 2007273))) (node (node (lf 96217938911367) (lf 109964250038344) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418967) (lf 783718701655769128) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 16845930564) (lf 2056395) (lf 2056395)) (node (lf 3490079) (lf 7969885260326791331908) (lf 3490079) (lf 3490079))) (node (node (lf 5973155849) (lf 92367298560016) (lf 5973155849) (lf 5973155849)) (node (lf 12027736542807803314182) (lf 94565516967980) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 666607515399782408) (lf 15906676901) (lf 15906676901)) (lf 3391835)) (node (node (lf 88859811120685952419553314) (lf 7379454319987958022172) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1679437) (lf 98964503134260) (lf 1679437) (lf 1679437)) (node (lf 130307833036972) (lf 8781388847497343172622) (lf 130307833036972) (lf 130307833036972)) (lf 107214061027344)))) (node (node (node (node (lf 1335431) (lf 878294296783290396) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 783712103512260636) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 918844281589432392) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792527921232) (lf 129752305074196) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1006739467) (lf 107213927448620) (lf 1006739467) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 783713205037154334) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 1130512368053829652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529086) (lf 7969876236634862157862) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013723795) (lf 117660831432790) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 918826691416653864) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 891820488761327684) (lf 1827031) (lf 1827031)) (node (lf 3277107) (lf 8707908152260916215888) (lf 3277107) (lf 3277107))) (node (node (lf 14832345229) (lf 900818886352863248) (lf 14832345229) (lf 14832345229)) (node (lf 48933703852101) (lf 819750798149206062) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 130851011411976) (lf 16040911015) (lf 16040911015)) (lf 3260777))) (node (node (node (lf 4630814725) (lf 107212853608476) (lf 4630814725) (lf 4630814725)) (node (lf 1044928033423917192) (lf 819740902410338332) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071978771065159822) (lf 112157703012428) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16443662517) (lf 114359276273686) (lf 16443662517) (lf 16443662517))) (node (node (lf 81000834017446539126980612) (lf 98966986162228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 900806795214782494) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 1130534358420930582) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 130855037943876) (lf 3514795) (lf 3514795))) (node (node (lf 2080563219) (lf 8456732739) (lf 2080563219) (lf 2080563219)) (node (lf 8523341855) (lf 783720900679024684) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 1130522267014070342) (lf 1876163) (lf 1876163)) (lf 3342661)) (node (node (lf 417827) (lf 109959484866576) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 95665968119854) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 8560262102494514708488) (lf 15638241481) (lf 15638241481)) (lf 3277173))) (node (node (node (lf 2617368583) (lf 963857187447791646) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059428) (lf 85770229252124) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1728595) (lf 138004279394331) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 108862657576996) (lf 16577781975) (lf 16577781975))) (node (node (lf 25839664226311) (lf 100063880175670) (lf 25839664226311) (lf 25839664226311)) (node (lf 65424767508503) (lf 86869875327006) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 137999849816102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408153) (lf 130857722298476) (lf 3408153) (lf 3408153))) (node (node (lf 963870385950048390) (lf 810734797835190288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940561512599404548) (lf 819749698637578284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852630117) (lf 1130537661385048152) (lf 7852630117) (lf 7852630117)) (lf 3490125)) (node (node (lf 99517413499013) (lf 8456732688) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560226109437932765320) (lf 918833286473154612) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930661) (lf 114358605185036) (lf 68727060930661) (lf 68727060930661)) (lf 3359103))) (node (node (node (lf 1122313) (lf 92369916264488) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 6715389548831227346974) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482261) (lf 1130538755527983112) (lf 16443482261) (lf 16443482261)) (node (lf 135256306680024) (lf 9076680879959936892964) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 783713206178758790) (lf 112156629106755) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135252212596886) (lf 810740298346299432) (lf 135252212596886) (lf 135252212596886)) (node (lf 6510321741) (lf 16846225512) (lf 6510321741) (lf 6510321741)) (node (lf 3260709) (lf 9076689904751377694788) (lf 3260709) (lf 3260709))) (node (node (lf 1261056277933637640) (lf 819749693805658128) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 15503794375) (lf 94566456623148) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 7231799291609604079624) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375457)) (node (node (lf 100617059377319) (lf 756690507761254428) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 900819989354315830) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574827) (lf 9529917454) (lf 69826572574827) (lf 69826572574827)) (lf 112155286855696))))) (node (node (node (node (node (lf 286727) (lf 6442999824) (lf 286727) (lf 286727)) (node (lf 100617059360903) (lf 7527046286976412385308) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939109294114897932) (lf 918834387998048310) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438291503) (lf 135249460641806) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 4899282953) (lf 92367432777763) (lf 4899282953) (lf 4899282953)) (node (lf 11142328850567594819598) (lf 774706004842872862) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1098997070428668052) (lf 1130493675953225742) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056427) (lf 9076770951952484466724) (lf 2056427) (lf 2056427))) (node (node (lf 1224988445433233416) (lf 112163273277516) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1405154423445291048) (lf 819747497601056808) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8389369885) (lf 16846340214) (lf 8389369885) (lf 8389369885)) (node (lf 3260711) (lf 8560262135479863541828) (lf 3260711) (lf 3260711))) (node (node (lf 1286299) (lf 94566321848336) (lf 1286299) (lf 1286299)) (node (lf 1646665) (lf 7896017207143898185774) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 738665109437841416) (lf 7047274535) (lf 7047274535)) (lf 3514795))) (node (node (node (lf 1597587) (lf 819740898585133084) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 7379508363183486566428) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040845521) (lf 963880279876485192) (lf 16040845521) (lf 16040845521)) (node (lf 16577896691) (lf 90170020102166) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 95668451147822) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 810734800788160542) (lf 16308953267) (lf 16308953267)) (node (lf 119311441649815) (lf 1130538756333289492) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 13288128568) (lf 3187075) (lf 3187075))) (node (node (lf 1946329093) (lf 8322285603) (lf 1946329093) (lf 1946329093)) (node (lf 4094074925) (lf 92366493712424) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 972885282054144068) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277113)) (node (node (lf 10551960965571011592206) (lf 98964368424976) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259970569) (lf 7896125293534955274286) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841)) (lf 3244397))) (node (node (node (lf 10000375941) (lf 756694358199435294) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 900805695837372444) (lf 3154485291) (lf 3154485291)) (node (lf 44535388905489) (lf 112158642765900) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975260759) (lf 135249997512726) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 112710479093893) (lf 98964502642723) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 918821193724297246) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549291054346977352) (lf 16845668388) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3244301) (lf 135253218738246) (lf 3244301) (lf 3244301))) (node (node (lf 47832447049751) (lf 810733698323546128) (lf 47832447049751) (lf 47832447049751)) (node (lf 1614019) (lf 7527082324569524437036) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1130537660177088582) (lf 1892515) (lf 1892515)) (lf 3293511)) (node (node (lf 1351717) (lf 112158508154896) (lf 1351717) (lf 1351717)) (node (lf 119311039013061) (lf 7896026217641687826484) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449976939) (lf 6051207673089068548108) (lf 7449976939) (lf 7449976939)) (lf 3277175))) (node (node (node (lf 9597689991) (lf 107212987826206) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 6346436652957855711262) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 130852890460196) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9961448974183116652550) (lf 109964249792584) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93694038668630720082395158) (lf 774711501327269928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 1130531060959739942) (lf 1810587) (lf 1810587)) (node (lf 3473693) (lf 936856480001851448) (lf 3473693) (lf 3473693))) (node (node (lf 5972877333) (lf 86868935032848) (lf 5972877333) (lf 5972877333)) (node (lf 125907571875973) (lf 918828889500385324) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 1130538761970434152) (lf 6778560549) (lf 6778560549)) (lf 3408215)) (node (node (lf 8412490009117514285188) (lf 7526983236581629083676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5167996939) (lf 963869283820683316) (lf 5167996939) (lf 5167996939)) (node (lf 68726792233005) (lf 82472901722126) (lf 68726792233005) (lf 68726792233005)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 8322048016) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 774704906136551452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912724033677) (lf 963870384271835190) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 90169885884436) (lf 16040911023) (lf 16040911023))) (node (node (lf 92368171745412) (lf 900827139401121836) (lf 92368171745412) (lf 92368171745412)) (node (lf 96218677297294) (lf 6715398556030482104350) (lf 96218677297294) (lf 96218677297294)) (node (lf 52232775720983) (lf 1130537656418992142) (lf 52232775720983) (lf 52232775720983)) (node (lf 14020088513050675347516) (lf 118758396592166) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1225023080250834952) (lf 117654187327555) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516139) (lf 900812290893873192) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 138003205521464) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 7969930297422576746566) (lf 3375405) (lf 3375405))) (node (node (lf 1286173) (lf 900815587817930768) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 810743598894448686) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 7969741112153366380552) (lf 7986798631) (lf 7986798631)) (lf 3228003))) (node (node (node (lf 2483101701) (lf 918841536836894748) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378424328) (lf 810733702350274588) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13624729743) (lf 109959485194312) (lf 13624729743) (lf 13624729743)) (node (lf 16309182643) (lf 8560027923010472411158) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740152582155) (lf 107214061568046) (lf 24740152582155) (lf 24740152582155)) (node (lf 31339638579237) (lf 7527091324072197799966) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 137998776074262) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 15838576696) (lf 3293443) (lf 3293443))) (node (node (lf 12147925139) (lf 8456503363) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 92367433367592) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1130533261996294212) (lf 843877) (lf 843877)) (lf 3522875)) (node (node (lf 14966579351) (lf 100063074762768) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745161) (lf 918829989951537198) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040680) (lf 9076680864566774104072) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375473))) (node (node (node (lf 13221666949) (lf 878297595452440606) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 918820094212669468) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192777) (lf 117656066588758) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826975162423) (lf 91270471270436) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 918820095354028164) (lf 918834384642531382) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134152566751380) (lf 963857189998084126) (lf 134152566751380) (lf 134152566751380)) (node (lf 1777865) (lf 1130522264732368932) (lf 1777865) (lf 1777865)) (node (lf 3293455) (lf 130855843250256) (lf 3293455) (lf 3293455))) (node (node (lf 100615985488007) (lf 963856087935844368) (lf 100615985488007) (lf 100615985488007)) (node (lf 1613893) (lf 810742499248603180) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1130531063778312272) (lf 1990851) (lf 1990851)) (lf 3162443)) (node (node (lf 88255274414891845003001860) (lf 117656066375696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119310502109321) (lf 7527172400960118521908) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 738667308461096972) (lf 16040943819) (lf 16040943819)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 107212987940894) (lf 10134610055) (lf 10134610055)) (node (lf 129753983303844) (lf 7527028273677414498334) (lf 129753983303844) (lf 129753983303844)) (node (lf 16443400341) (lf 1130512367248523272) (lf 16443400341) (lf 16443400341)) (node (lf 2023657) (lf 891802890870915108) (lf 2023657) (lf 2023657))) (node (node (lf 96217938911371) (lf 109964250021960) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730988573316399126) (lf 7379481348182792060968) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826971) (lf 1130538757541249062) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 972886377069330488) (lf 3408159) (lf 3408159))) (node (node (lf 3825377289) (lf 900812289282998288) (lf 3825377289) (lf 3825377289)) (node (lf 1630279) (lf 963864885774172204) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 5534662808028219293704) (lf 15638241445) (lf 15638241445)) (lf 3211609)) (node (node (lf 30239724216359) (lf 711654511487467548) (lf 30239724216359) (lf 30239724216359)) (node (lf 1925323) (lf 98964368785460) (lf 1925323) (lf 1925323)) (node (lf 130307833233612) (lf 7231862345302922264590) (lf 130307833233612) (lf 130307833233612)) (lf 86865915133968)))) (node (node (node (node (lf 1597573) (lf 711654507528044572) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 7379481341585722294300) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 100063880544310) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 7969741118750436147220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 109962438189190) (lf 94564442988588) (lf 109962438189190) (lf 109962438189190)) (node (lf 1071952929991475342) (lf 783713203023888414) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 16845537300) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975227999) (lf 972868784883171366) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10134659219) (lf 117656066375747) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 918826689403387944) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 138005084799032) (lf 8523604055) (lf 8523604055)) (node (lf 3408175) (lf 8560262136579375169606) (lf 3408175) (lf 3408175))) (node (node (lf 10478164998020038606860) (lf 95665028186128) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57730333745223) (lf 819750796135940142) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 118756383326216) (lf 15638257831) (lf 15638257831)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 107212853477404) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 7896026204447548293148) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978771065159878) (lf 963882477960216652) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 68727329300533) (lf 91269531746326) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 42334217707533) (lf 918841538447507508) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638464533) (lf 819742002056183838) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1130522263792844822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3416479) (lf 114362363281476) (lf 3416479) (lf 3416479))) (node (node (lf 12147925125) (lf 8456634403) (lf 12147925125) (lf 12147925125)) (node (lf 8523341879) (lf 7527055302971760164908) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1130517868967493702) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 303139) (lf 963880277192015888) (lf 303139) (lf 303139)) (node (lf 114912455614661) (lf 963865986225324078) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960214593576) (lf 8707754990291166740488) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3178869))) (node (node (node (lf 2617319431) (lf 900827138461597726) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 963856090486456348) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078755400) (lf 8456634464) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13798700558169410289718) (lf 8560036937906308562980) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1171471) (lf 100063074762787) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 86869875097630) (lf 31339772796967) (lf 31339772796967)) (node (lf 778315) (lf 1130537657895387172) (lf 778315) (lf 778315)) (node (lf 3457297) (lf 135254426697816) (lf 3457297) (lf 3457297))) (node (node (lf 819742003734659206) (lf 85770362912784) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11953832472922519257092) (lf 819749696624312364) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852597349) (lf 1130531064315183192) (lf 7852597349) (lf 7852597349)) (lf 3375437)) (node (node (lf 99517145063557) (lf 8456503312) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668906121) (lf 900818889842688052) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930667) (lf 8560027917512914272268) (lf 68727060930667) (lf 68727060930667)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 918826688060915747) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 756691607272882206) (lf 1433647) (lf 1433647)) (node (lf 14564237461) (lf 1130533257969762312) (lf 14564237461) (lf 14564237461)) (node (lf 2007257) (lf 7305793448880598712356) (lf 2007257) (lf 2007257))) (node (node (lf 10671480967) (lf 963882476215304259) (lf 10671480967) (lf 10671480967)) (node (lf 135801968320663) (lf 6715425583125804515368) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 16845946950) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 8560181070686570725444) (lf 3522847) (lf 3522847))) (node (node (lf 1261038683465875464) (lf 92367432777744) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 98531217821732469624815622) (lf 94566322274348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 7674512142180183867400) (lf 16443547845) (lf 16443547845)) (lf 3490139)) (node (node (lf 88859811084653856798556166) (lf 756690505747988508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 98964503232564) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 9002749776382260445198) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 100060054863888)))) (node (node (node (node (lf 1597575) (lf 878296495806578716) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 783712104586002460) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027415751) (lf 918844282663174216) (lf 14027415751) (lf 14027415751)) (node (lf 7986913395) (lf 936830091722686484) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033271307) (lf 94566456066083) (lf 5033271307) (lf 5033271307)) (node (lf 12282405043) (lf 6715425577628246376478) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 1130522263658627092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093884496544902398014) (lf 7674737338654227218470) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161207443) (lf 7516979235) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 963862685677174824) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 1130512371275055172) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 9003056057440805912656) (lf 3391797) (lf 3391797))) (node (node (lf 121506572181645) (lf 918833285130780688) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874309) (lf 900815589428756526) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 891787497708126216) (lf 16577781959) (lf 16577781959)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 85770229014556) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 819740902544556060) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071978771065127054) (lf 112158508318796) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2007269) (lf 118757322850326) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049483) (lf 98963563241524) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 900806795349000222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332287348809) (lf 1130537656955863062) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 114362497499206) (lf 3383707) (lf 3383707))) (node (node (lf 5838659603) (lf 13087260796) (lf 5838659603) (lf 5838659603)) (node (lf 565315) (lf 783720901484331052) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 1044943975603830854) (lf 1876131) (lf 1876131)) (lf 3162439)) (node (node (lf 1351843) (lf 109959619084304) (lf 1351843) (lf 1351843)) (node (lf 119311039013063) (lf 95665834033198) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241449) (lf 8707836055084459556872) (lf 15638241449) (lf 15638241449)) (lf 3309941))) (node (node (node (lf 4764852231) (lf 86867861594142) (lf 4764852231) (lf 4764852231)) (node (lf 11068532857727317475340) (lf 85770363469852) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1761491) (lf 1130480481410842632) (lf 1761491) (lf 1761491)) (node (lf 16577781943) (lf 114360215797796) (lf 16577781943) (lf 16577781943))) (node (node (lf 25840603766799) (lf 918844288233209928) (lf 25840603766799) (lf 25840603766799)) (node (lf 30239992635415) (lf 6641602578033813061672) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827037) (lf 1130511269750145062) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 134156257230956) (lf 3424537) (lf 3424537))) (node (node (lf 963870386419851398) (lf 900806791724777488) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13758963909) (lf 900814489917128748) (lf 13758963909) (lf 13758963909)) (node (lf 7315693637) (lf 1130538760896692312) (lf 7315693637) (lf 7315693637)) (lf 3178833)) (node (node (lf 125906229502117) (lf 6346391615862070296604) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262138234951729288) (lf 918833287546896436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 118756651761676) (lf 68727060930637) (lf 68727060930637)) (lf 3383707))) (node (node (node (lf 1140924423) (lf 92365419733032) (lf 1140924423) (lf 1140924423)) (node (lf 11142112669538808283150) (lf 7379472335485979164702) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443285653) (lf 16845471756) (lf 16443285653) (lf 16443285653)) (node (lf 2056315) (lf 7969885242734605287460) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 112163273048140) (lf 9346855575561) (lf 9346855575561)) (node (lf 135252212498582) (lf 810740299420041256) (lf 135252212498582) (lf 135252212498582)) (node (lf 8389402717) (lf 15838576667) (lf 8389402717) (lf 8389402717)) (node (lf 3309861) (lf 7969930296323065118788) (lf 3309861) (lf 3309861))) (node (node (lf 1261056277933621256) (lf 918828887084204048) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 13490512007) (lf 94566456721452) (lf 13490512007) (lf 13490512007)) (node (lf 1892455) (lf 7305586267904576503816) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 96218610196615) (lf 6420241642551826022428) (lf 96218610196615) (lf 96218610196615)) (node (lf 100344827939109294114947140) (lf 900819989488533558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574823) (lf 114358739402766) (lf 69826572574823) (lf 69826572574823)) (lf 112163272884240))))) (node (node (node (node (node (lf 548871) (lf 13087014928) (lf 548871) (lf 548871)) (node (lf 127005875364007) (lf 7895981168451274506268) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724082885) (lf 963870382258569270) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332567834670) (lf 8560172033800502018062) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 79791760605864921497911300) (lf 92369916510248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218744414351) (lf 774706005648179230) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269451923604) (lf 16845488142) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727329366109) (lf 9076870031144286797860) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10035389073414974177288) (lf 112158642372643) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 516157) (lf 819747499614322728) (lf 516157) (lf 516157)) (node (lf 1810637) (lf 138001863180344) (lf 1810637) (lf 1810637)) (node (lf 3309863) (lf 8707836088069808390212) (lf 3309863) (lf 3309863))) (node (node (lf 1302683) (lf 94566456066064) (lf 1302683) (lf 1302683)) (node (lf 44535120453701) (lf 810743596881182766) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 7969732104954111623176) (lf 7986864231) (lf 7986864231)) (lf 3539297))) (node (node (node (lf 7158066364012550996100) (lf 900805692213452828) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 7527082315773431414812) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966988943) (lf 109958679756872) (lf 14966988943) (lf 14966988943)) (node (lf 16443662515) (lf 738672806019235862) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 95663954616366) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 810734801861902366) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415255) (lf 1130493676490096662) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 13959299128) (lf 3195139) (lf 3195139))) (node (node (lf 3557007381) (lf 10939760736) (lf 3557007381) (lf 3557007381)) (node (lf 4094074909) (lf 92367299018792) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 1130522266879852612) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359035)) (node (node (lf 10551960982613777399830) (lf 98964502642704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333810761) (lf 918829987938271278) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454227497) (lf 7674728314962298044424) (lf 62129454227497) (lf 62129454227497)) (lf 3162479))) (node (node (node (lf 11074117765) (lf 756691603313459230) (lf 11074117765) (lf 11074117765)) (node (lf 7181033515) (lf 7896125283639350624284) (lf 7181033515) (lf 7181033515)) (node (lf 62128917192781) (lf 117655261151318) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826975260727) (lf 936831191234314262) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 112711552835717) (lf 107214464335924) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 918821193858514974) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384969) (lf 137999715598372) (lf 14564384969) (lf 14564384969)) (node (lf 3162383) (lf 118761215164496) (lf 3162383) (lf 3162383))) (node (node (lf 100615985488019) (lf 819740897712504848) (lf 100615985488019) (lf 100615985488019)) (node (lf 1630403) (lf 7896017206044386557996) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130538759688732742) (lf 1990891) (lf 1990891)) (lf 3342663)) (node (node (lf 29140078370853) (lf 112158642372624) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035269) (lf 819754094670823476) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 82472767504396) (lf 16040960235) (lf 16040960235)) (lf 3342711))) (node (node (node (lf 10134560903) (lf 86869740642334) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 6420223629252828135454) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564352197) (lf 16845438984) (lf 14564352197) (lf 14564352197)) (node (lf 2023669) (lf 134151425392676) (lf 2023669) (lf 2023669))) (node (node (lf 9961448981879765196810) (lf 109958679560259) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93696104730989123407855638) (lf 774711503340535848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 1130533259983028262) (lf 1827027) (lf 1827027)) (node (lf 3490077) (lf 972885277557686328) (lf 3490077) (lf 3490077))) (node (node (lf 3825393673) (lf 86869740339216) (lf 3825393673) (lf 3825393673)) (node (lf 15369609413) (lf 918828890305691692) (lf 15369609413) (lf 15369609413)) (node (lf 15906709733) (lf 1130537662727225452) (lf 15906709733) (lf 15906709733)) (lf 3424599)) (node (node (lf 8412526037914533249156) (lf 711654509474201628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12175328511995280900106) (lf 963869284625989684) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 110016382146554406048989228) (lf 6125057700878335901710) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 13087244304) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 774704906270769180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323533) (lf 100063075106870) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 7231862348601457147924) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 109960357789828) (lf 918841537910636588) (lf 109960357789828) (lf 109960357789828)) (node (lf 130853629149350) (lf 7379481342685233922078) (lf 130853629149350) (lf 130853629149350)) (node (lf 65426915254343) (lf 1130485979774369812) (lf 65426915254343) (lf 65426915254343)) (node (lf 14020088513050675216444) (lf 127554489745446) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1204243) (lf 117660831187030) (lf 1204243) (lf 1204243)) (node (lf 516123) (lf 900812291967615016) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 138004279394360) (lf 6510338135) (lf 6510338135)) (node (lf 3391789) (lf 8560226107782356140102) (lf 3391789) (lf 3391789))) (node (node (lf 10478020865789331144716) (lf 918829986595848208) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 48933703852103) (lf 7379517380278345973806) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 9127264264) (lf 6912794663) (lf 6912794663)) (lf 3260771))) (node (node (node (lf 4630585349) (lf 963856087936163868) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 810733703155580956) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040845511) (lf 109959619412040) (lf 16040845511) (lf 16040845511)) (node (lf 9224480056519836713138) (lf 8781388851895389683734) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740152582149) (lf 107214061666350) (lf 24740152582149) (lf 24740152582149)) (node (lf 64325255864371) (lf 819742000042917918) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571270) (lf 1130511268676403222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3318163) (lf 15972810808) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626117) (lf 13087260768) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107741) (lf 92367433465896) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 1130537660042870852) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 999886538786652302) (lf 100063880069136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99135164195684672269221896) (lf 963865984212058158) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 7674737322161552801800) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408241))) (node (node (node (lf 13221798021) (lf 810734798842003486) (lf 13221798021) (lf 13221798021)) (node (lf 11745452171) (lf 918820094346887196) (lf 11745452171) (lf 11745452171)) (node (lf 53331750363153) (lf 117656200806486) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975031351) (lf 747687701855387684) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918828891447050372) (lf 100066497658934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 963857190132301854) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778333) (lf 1044925283906158628) (lf 778333) (lf 778333)) (node (lf 3326223) (lf 127557845188696) (lf 3326223) (lf 3326223))) (node (node (lf 118208171532423) (lf 85768349646864) (lf 118208171532423) (lf 118208171532423)) (node (lf 55530505183301) (lf 810742499382820908) (lf 55530505183301) (lf 55530505183301)) (node (lf 8929278100447367282850) (lf 1130533262801600592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244363)) (node (node (lf 99517413531813) (lf 117656200593424) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 7896107282434980642868) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 7231862344203410636812) (lf 16040943787) (lf 16040943787)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 774711505823563816) (lf 11208351879) (lf 11208351879)) (node (lf 129753983303820) (lf 756691605259616286) (lf 129753983303820) (lf 129753983303820)) (node (lf 14832836805) (lf 1130517864806744072) (lf 14832836805) (lf 14832836805)) (node (lf 2023641) (lf 972867685371543588) (lf 2023641) (lf 2023641))) (node (node (lf 10671480971) (lf 109959619084323) (lf 10671480971) (lf 10671480971)) (node (lf 100617327796375) (lf 7895990182247599030312) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728715) (lf 458779) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 1044949469739221048) (lf 3440927) (lf 3440927))) (node (node (lf 5972860937) (lf 92365419511824) (lf 5972860937) (lf 5972860937)) (node (lf 12027736550504451858498) (lf 963864886579478572) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443613413) (lf 78074452492296) (lf 16443613413) (lf 16443613413)) (lf 3277145)) (node (node (lf 30239724199943) (lf 6346436651858344083484) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663115) (lf 98964503003188) (lf 1663115) (lf 1663115)) (node (lf 130307833233580) (lf 7305649321597894688782) (lf 130307833233580) (lf 130307833233580)) (lf 107212987154448)))) (node (node (node (node (lf 1138823) (lf 878288799225069596) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 7527055294175667142684) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132620) (lf 100064014762038) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722695761) (lf 9932570644) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 109962438189188) (lf 107213927219244) (lf 109962438189188) (lf 109962438189188)) (node (lf 1466419) (lf 783713204097630238) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 137998641856532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975227967) (lf 7305793449980110340134) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12013707411) (lf 117660831416406) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 918826690477129768) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 138005219033144) (lf 6376054815) (lf 6376054815)) (node (lf 3457327) (lf 9002983994349209714758) (lf 3457327) (lf 3457327))) (node (node (lf 10537312397) (lf 95665833492496) (lf 10537312397) (lf 10537312397)) (node (lf 48933166964745) (lf 819750797209681966) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 127552476479496) (lf 16577847527) (lf 16577847527)) (lf 3211625))) (node (node (node (lf 2483200005) (lf 85769423446044) (lf 2483200005) (lf 2483200005)) (node (lf 92919873962120) (lf 819740900531290140) (lf 92919873962120) (lf 92919873962120)) (node (lf 999913480043151502) (lf 963882478765523020) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1675403390463279156) (lf 10066788374) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 42334217805837) (lf 98962489499700) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864357) (lf 900806793335734302) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 1130531059885998102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3449251) (lf 118760409858116) (lf 3449251) (lf 3449251))) (node (node (lf 810733704834072708) (lf 8456634435) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228243487) (lf 7895990184446622285868) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 972886377069330459) (lf 1925349) (lf 1925349)) (lf 3227973)) (node (node (lf 319523) (lf 109957605818384) (lf 319523) (lf 319523)) (node (lf 119310502125765) (lf 95665028595758) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257865) (lf 7969930263337716285448) (lf 15638257865) (lf 15638257865)) (lf 3195253))) (node (node (node (lf 4764803079) (lf 918821190502998046) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 963856090620674076) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432137) (lf 8456732768) (lf 14027432137) (lf 14027432137)) (node (lf 16577880279) (lf 11006312484) (lf 16577880279) (lf 16577880279))) (node (node (lf 17043571204107) (lf 100063074869302) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339772698647) (lf 86869741010974) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007711) (lf 1130538757407031332) (lf 1007711) (lf 1007711)) (node (lf 3522833) (lf 129757942218856) (lf 3522833) (lf 3522833))) (node (node (lf 963857191810515078) (lf 774706000279355408) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681079912863791333380) (lf 819749697698054188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1130533263338471512) (lf 7047258181) (lf 7047258181)) (lf 3391821)) (node (node (lf 125906229469349) (lf 8322416656) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443769540) (lf 900818889976905780) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792478765) (lf 9076536751577721241612) (lf 68726792478765) (lf 68726792478765)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 918826693899681832) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 6420241643651337650206) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443449493) (lf 1130534357481406472) (lf 16443449493) (lf 16443449493)) (node (lf 16443580633) (lf 7969876235535350530084) (lf 16443580633) (lf 16443580633))) (node (node (lf 11745222791) (lf 963882483530252364) (lf 11745222791) (lf 11745222791)) (node (lf 100617260679318) (lf 7379508369780556333096) (lf 100617260679318) (lf 100617260679318)) (node (lf 9224371956932425629850) (lf 16846028880) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178789) (lf 8707755023276515573828) (lf 3178789) (lf 3178789))) (node (node (lf 1261056275651919880) (lf 783720896249823248) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12027736550504384708614) (lf 94566456492076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 82472499068936) (lf 16443547813) (lf 16443547813)) (lf 3539291)) (node (node (lf 88859811120682653817520134) (lf 756690506821730332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 900819987475267638) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307430383788) (lf 9076536752677232869390) (lf 130307430383788) (lf 130307430383788)) (lf 109955995164688)))) (node (node (node (node (lf 1204363) (lf 783712101566103580) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 783712105391308828) (lf 57728185999399) (lf 57728185999399)) (node (lf 14966988999) (lf 963880277863219272) (lf 14966988999) (lf 14966988999)) (node (lf 7852679251) (lf 7969876226739257507860) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 107213927465004) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 7379508364282998194206) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1130531059751780372) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544365527102) (lf 7969885243834116915238) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7748434236364146507923) (lf 10939662432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 963862686750916648) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 936856485035114564) (lf 1826975) (lf 1826975)) (node (lf 3424565) (lf 9076843033735778336848) (lf 3424565) (lf 3424565))) (node (node (lf 990878240020267148) (lf 963869282075574288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120437257) (lf 900815590502498350) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 936823494652919816) (lf 16577781927) (lf 16577781927)) (lf 3342697))) (node (node (node (lf 10000343173) (lf 107212853706780) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580040) (lf 900805693824106524) (lf 127554691580040) (lf 127554691580040)) (node (lf 1071978770662473870) (lf 112158642536524) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443547829) (lf 127553416003606) (lf 16443547829) (lf 16443547829))) (node (node (lf 112710479093899) (lf 107214464221236) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337364) (lf 7896125284738862252062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 1130538756467507222) (lf 6510288983) (lf 6510288983)) (node (lf 3178761) (lf 118760544075846) (lf 3178761) (lf 3178761))) (node (node (lf 3691241495) (lf 711654505045000208) (lf 3691241495) (lf 3691241495)) (node (lf 581699) (lf 783720901618548780) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1130531063107223622) (lf 1925351) (lf 1925351)) (lf 3211591)) (node (node (lf 1368227) (lf 963882476215304208) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 95665968250926) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 78074720927756) (lf 128108474212521) (lf 128108474212521)) (lf 3342709))) (node (node (node (lf 2617434119) (lf 107212987695134) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 85770229383196) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1990867) (lf 1130484879457419272) (lf 1990867) (lf 1990867)) (node (lf 16577650871) (lf 118758262374436) (lf 16577650871) (lf 16577650871))) (node (node (lf 25840603750411) (lf 963880277192015939) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633258023) (lf 6715389554328785485864) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810643) (lf 1130512369261789222) (lf 1810643) (lf 1810643)) (node (lf 3375389) (lf 135255768875116) (lf 3375389) (lf 3375389))) (node (node (lf 7896026205551422750854) (lf 918821190502694928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 112713432342661) (lf 900814491930394668) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1130533264412213352) (lf 7315693605) (lf 7315693605)) (lf 3211601)) (node (node (lf 125906229436549) (lf 6420178592157042720796) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262142083443769480) (lf 918833288352202804) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930605) (lf 129751768203276) (lf 68727060930605) (lf 68727060930605)) (lf 3408255))) (node (node (node (lf 2751602697) (lf 107213658783784) (lf 2751602697) (lf 2751602697)) (node (lf 11142328850567594852390) (lf 7527046288075924013086) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1098999269854691524) (lf 137998104985612) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1024123) (lf 8560181053094384680996) (lf 1024123) (lf 1024123))) (node (node (lf 44531361898509) (lf 112157702848579) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655861) (lf 810740300225347624) (lf 3825655861) (lf 3825655861)) (node (lf 6510321693) (lf 16846258284) (lf 6510321693) (lf 6510321693)) (node (lf 3326245) (lf 8560226106682844512324) (lf 3326245) (lf 3326245))) (node (node (lf 237595) (lf 963864884028997648) (lf 237595) (lf 237595)) (node (lf 15503909063) (lf 6715425586424339398702) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 7674521149379438624776) (lf 7449944167) (lf 7449944167)) (lf 3440993)) (node (node (lf 127005338443943) (lf 6641602571436743295004) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344237589254090412032012) (lf 918834385984782390) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856897071) (lf 118756785979406) (lf 62129856897071) (lf 62129856897071)) (lf 117653515821072))))))
set_option maxRecDepth 524288 in
private def p29274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41b62aa8feaa0d7160c80a50698b9213da7bec33d005e3df23e6c7090a661cbc3c9446988d213da218c43109ed1e2e1a38075095a0e0a304c6090a661ea43e6878aa0cf141c241458d843a01542c64f9b8a223e6a3d1c7cd0f4541961f484f6887b010c1198092887310e4274843ca0c7158431b50618086024a363c7cb0d8d417e01f80928f7f1c2431b872f0f7d41760d58156a0b7010c04747278fba1c9c18a441b8a0e106a82cc5bd0a9d415e296837282bb06fc0ae47c7807e023a2c6c58d1f8a187432a87c70e11122632f82fc890b121426f8488a09f026c827503d80c640f282ac65f0969414e01f808ca09f413c80e505186e6413e072904d8d961d02825c4ef09d212ba824c215208f00f40465045807a023a821c2d703ed410627784aea06b0d140249034a07f09d4304503da03a406c7e2503b87d210ea7e2c1b71f8940e62e285e6a06f150c2a28026a037406c3a2503588220daa819c1ab02b140c628d84f6a05f0cf41ac502d8b120dca815c05720390bc617883228f8f1cbc3e347398f9a1e2c2994211837e0842357c6af0e7140a60db80551f8b16347e25027867a00bc1ac50258dc21bb2811c2510645408601784b6a03f06dc2c781f6a03b0cfc2c5848f06e9403680687088e6b1f3439a501b8ef21c1a39ec73d0e6540662a3860e86af00bc1ab50178aa616c2809d0130b6140561b990139f561e5225bc33d0ac20d621b8c33f06e112d625a84e7096d404622e84b28c4b18942ba854e8e6b1cd41ac500f808a065c7e5500d8e5e1e7c2d6500b8b1612541ba5009835a3f82803c067012540162ce806b0705400e01e8fd69f3f06d47cf4ff7836e3fda800c0411fff01ac0494ffd836e0b6410f81f71f7216ca365c7c30d953fee008800d02a93fe600681569fef161402f81f69feb075409a82d09fe70604340851106761a7479281a69eb7146c1bc84ae82bb01dc7ad415982ba00640ac4ff1837a011c0f045f787d210da2f9c115026d14de2fb85370be53fbe33f8501016a10142f2825f1fdb1f54388c7b30e213fae2c185b09fd309141414fe78af207a27f2c2f5047111ae23584f69fc7027c0654fe1822a055a7efc5350a6e183a7eec571082217da799c2830d023cca39ec7cb0e7a0dca0e5c5830b0a3a72019c1b50066095c0e54fdb82660b327ecc09f01f53f5e04f80ce9fab027c0134ec99d963b343088ec89fa706fc109c59f04251f9e3f3872d862a1cc43964fd185ce3f3e3f087238f921c8a7e6c26d04e6092c0664fcb813e03327e4c45f0c5d1ede3e687b69f8f070412580268d7f015c35f4fc585b207da7e1c01b0a9d3f062c78373867e0dca7dfc6fb0f771eac3dd4fbd837e166c2a74fbb80ca028a7dcc7010f291d767d5875c8d7f0cfc1b980870e7a1f2c35f4fb787560e446364fb584920a323e8cd15056a328a314c54f0d0618a427b46b58fa21ad47d9c77d0a493ec627e868a9f5f0cf41ab4fad867e0dba7d5c7cb0e793ea60da81ca8d1b19fc3464fa780ce023a7d2c239048207f4047468b8cfe1a2a7d1c67f06521a327d0c33d0aae0e741ab4f9f856a156401b81cc81a7155c1d085b08147092405180fa81a3034400780d29f3b11240844f3b8a0e0d7420a4f2d86220c1c79d44d383020ccc09f81a6880b0cb42f286908803100426984048d5314042ee8f2c812f126c35b86ee812b025c00680948d4f002c35486a68957007c050815b095613da7cdc5270d3e3e66791877a9f2f1dfc36ec7c90db93e562b682310b853e061a38f809eff028c14380fa88df11bc27b4007800e00047bf4f93854a0c8a7c8c507082d3e3e320867a9f1b0a7417c4f8b835603ec00f8156833f06140cf4f89822a056a392c7ab0e493e1e1a281bd009e009a3dec50709ed1e9e3e587a68d5f1abc3de44a9883a107c25484f69f0b1be43cb4f838af2013c1b546f98f9a1be27c0c4a5077a0e0a37fc11706451ace35986fe814f062c0534f7f8aae16c47becf5506b11dbe3d5876e9dc315fc2c08ee09ef707440134f7788463dda7b5c50509fe2dd2375cf6b0dd53de62fc82908d7b1bac35e877b0a4d3dde21082909eeb167c1084f73837e084a7b8c11b02a93dbe08a81549edb03e41484f6b8fba1dea7b4c1310256009a7b3c0f91ecb09241484f638a0e12027b0c7690a4d3d7e0df85a104251b163e186c48f4b1f0c3d24f5d8f9a1cd27adc5a104211d8e3ee87629eb31b843be470f8fa61c3a3b4cf290ef91d9e3c287688d6f1adc3b346fd8e721de437e476d8e6a1f343b64f578e3e1f243714f558e6a1f343cb4f538b8e17ba3d8c7b10c313d46124828e88db11b427b4f4f8d761f5a3edc0a90ba63d223d8c7db0fba1eb235cc6b90f613cf61958f3c9e9b3c8c3e74f4b8382070c1914f49849209ba3c4c67f0f113d1e35c86d502111b863e986e09e8b073c135471d8fa61c727a1c349069613da795cf2b0c353d06090863109053cfe2ef825e9e7b141479dc5df0d213ce614e8f3784920c8a79ac17f0a0a064a3c4c5050d1d1c063e587008d4b1a943c485329e671a7c3f187178f661c5a389c7dd0e253cc608a80269e5f11742414f2d8c321a44795c7af1e531f4c3e84f278fba1baa792c7e50de71e143794f238fba1f6a373c0a904dd1aee35d86e69e4305fc0588195021214ae37087d30da514a629584cf0a51) (ReplayFast.packedGroup 6 0x5ac33c8e5e9bab429c72b47d39ca2396a3cfc23901291b3e367879e887b147c0d740299cba00a43e98de700d21f2c6f6843d21251f4e05c80291bc6397473987d31ca237b423a8de102c637aa3e9d0931be2423c0359005212a161402184731bee37cc0498df505c6185410a8555201a3fda014c0290fa6372611980948fa700a403487cb1ce602e43e98e5c8feb010c2b5836a805300a433c8e72805339740148e7301721f4e719907d08ea39b40b187d28053397405c8e73012a401403587c9212a0e0c2be8dc905fa0854822808f0f8e00a40218e551baa03fc04d87f50222384c1ce8e0e9b93389c84e8e2d1c4638bc6e48473043e016c30a827b03f238c438085550f2a16b2739ce5d214a39cc855c04300d6023a854c039096d429e16b9088a14b397c1c78e5aa14708cc84fc06901213cb67968e56a13b38b41ce8e28a0ef120427784149d070fa420a473d806a420c2c1873c9ce71f7403587c9213a39dc1ce8e828b6b0dac2ba84828b6716d429685b29ca301ac3e44ccb87d6029a664ccc9199613da719ce2d072238aa3fac05b1c661fd471382e31ce538ce02d87f51b930b5c16c8e328feb06dc3fa90770d5a1c1a05cc0b901291cde02e87030e6e3dd42ca820f04ea03a436486cb1eba1d041b9852d0b1639ec6eb83f71f5d1cde02e8dc91ca21cdc04d80e320af1b243658f5d0e82415c7d740b9817208cc7d3821500ce00440ad82d302ae427c3e4803d0086397472d90891bce428439b89b30a3e17da84fc06701721f247d380431cba19e43ee4e118cee121a6f6cdef070e37b205cc0b9012937462238b0e8e0701746e88fc0817337a484f8e5d00ce3e9c021803d042a00440ab81a102b60b4c381803f01723844850c0ff1b95384610a806705a61c0c02e8e610b060dcc6e8c7410d96038c04d8dca8e6f37241fb8e50817300a473f8dd11cea384407f809b07ee420c39b86c50172049c4cd86411fe9427e03387cb04711c0e8478dd501fe026c381907da0fa39fc1ce8e748e070e0c3e5857d1caa016c83b87030d96038a6eacdd5073a373a84ec3a7073639e284dd0970aae00e43cb90999eba40ba804c1152012009c1f7843aa12f155c2d750958b320e0a736ce71072239b2849cdf1072237ba847cdf1073a37b272ace55073a3942844cfc12037406c80f508387ee3e8283ec391070e39e279ecf3d1f811a9e01886a6a0db05c4709500b82e238327fec5bd0ce219dc317854e9fdf139c27784369f171f7c79fcf290e613cf63a3870903e93cb6730821f1c993c862cd820e8fbb1f7473e83871ced1f761cd838f1ce91f1626e87c48fa7384c1c88e108f9716841c147c98b260e0a3e2c4e1086d12ae00b84aa8f8716147fe46a98cfe1aa23d9c32b1e411eae02290888f27161483e4791865a3fba3c7c06d1f151e361968f3e8f0b0d14847478380e6420a3bcc39520d9163616c858c8c4b0d143124777867e402a202c67f08091a4e27e8f2c832705fc0c941a38302068a0d4c1810351072633f8692836b06d40e441cd836a07320cac17f0329063e0bf818e832305fc0c84353867a0d4a1aac33d06a90d6e19e835a834f06040d341a5830206920fcc1b703f10dd619f837483eb06dc0fa41f3836e07ca34dc6810d351a8634086a08d3b1a0434e46998d021a62398c67f1e791a3e33f868e86ef0cfc1bb46918cfe1a4234fc6810d3d0d661d083588deb1cc437a46e98e621ba236bc7310dad1d3e3c2874e8eb71e143c1472f8f0a1d6a358c72f0d611b3e39786ce8e371de438d46ad8ef21ab23a2c7790e891b363bc86cc8eb31ecc3ac474b8f661d2a385c7b30e151b563d986d48e3f1f2438f474d8fa61d32355c7d30d551d5e3e987568ea31f743a847218fba1c8214dc7ab05351dd63d587c48e571f0c39547618f861d82394c7cb0e511a8e3e586a28a671e4c29947738f2214ca3b8c78f0a651d4e3c6853289b71ddc26d47518ee2136a3a7c77509b51d363b984da87cf1d4c1f3472b8e9e0f9a394c74d07cd1c6e3a883e6862b1cac18a46ab8e520c5214dc71b0535002e355800a8d471a8c00546ad8d5a002a358c6b1001542462a385eea05b0174816502b80ce411a80fc063203d40161a390049fcf0e5c8154fc9837a3f9a2afc6831f9100ce2af80329f83018c7e04f9f844a3e7a7c0c0751f013e562ca8f949eff01bc7bf411f8312047a317c6830c5d083e0df820e841b06fc10641e9837a07a20f3c1bd03cd078e0de81e283cb06f40f2420b837e082a2e8c6850ba10e0e1a383828553070c15441e1837a07820d7c187035d1e26197878886d70d141b54f7580e63dd23c5c59d0f153d7e03b8f5e9f070d147c1508f881a0daa846c31705f10dbe2c1833f20260dba83dc6c70e651cd61d0873483ef16140db907b03ed422e04d80e486b300e41ac5089832e04dc00f80caa10f0f041a384a3200942162e385eca06b15c481a5083822a420a384c72f0e11410e10f9042a1070bd40ad508187d2105a83fc065011d1cd601c873501a541f610f8fc520f73ee42d84f75837e0bd47ba507989de12e2837c51f07d210d21acc33d0aae0d6223cc33f20dd11ae23c846a8e6b1e5c19e85570e6941de0db81f6a08706dc2c29042842701cc0df82f5042541d62c18372a0e7065c09b507181e2009a837c49106e90d5e19e855706ad)) (q (ReplayFast.packedGroup 6 0x1f2c17c50d58c02434e19d85190d3d43461f780a6a14b048485250198a824062867c5010d2139ce1228e72a19b18ac08b4f7981aa3de20f1c57303c51c663798718a197100c26a8520a193091412f50c78a021012862c1fd004d430e10282f68d5b1ab43b947678ece126a845c7b10c32135484587aea183180434f50bf853a0b3285ec20105ed42ee24184ef082d1cbe39783fca1731ce439f50b79e461a7a85ac2a308c2047a859c57303cd42c619785050ba61a42857c1cf059542b622e84b0a14f0dfc2a750a58c620b32850c06f004d427630087b0a127112c354508f8fae1d6c29047b18f621a7a845c7570805420e19d869d20fb3c940d4507b824e064a836c31704d9415e2fc8b9701aa3d92828c5e514bd413e327869ca09341241ff504d83d60a3a809d01302e941263ac86e48ecf1d9c3f2472f8e5e1f5a821c57703c540c63ea901d8eb2100a809c6e10db54036135900b849a17b2804c5470bd9401602581e09fef04e432182fa9f5307ec1464f9d8ada078a7c2c1e303c214d4006820e9e6302d406e81a91f3a394636a86f08dfb0f0c72844b78076395437e84b69e4301b47984117822e0aa2072c06f01c93a1e2bc83c50e8102e603780b89d0b16140694e7b86f2056a739c7270e1a097a1b8c56506e139c619186278c4e0aa2736c04b0aee0b1c0f347858eca125a360d0990d81128625283b70f95127e250849f09ed043e13d810e8e8301243c2443184621d02216c42d086139ae0cb8fe29cab0adc2b181cc9c9f0e341b94e338b1200ac08186be9c63164c2e14e2f87720daa714c5a1041d1a8e35186c30175383e7d78f550b5d37d61e890449bdb01a40474de78a6218da6f0c03b071607347c28fea9baf0a7417d4dd389ba12ca6e7c56d03c9373622e90309b8b141c8404dc18082384a668c041011d333e2b28fa90dfa40ba3a0c5950ada1cf6108820f03ce3ce40f247378af2079a381c7e70d351b2e1e880948a5f15e40f2447980820782238c51b207507de16b81f688d3146c257442f808202321b8c03b205d043e2c2822103e9039614580e38b363dca05cc28b1e41026e013814701f5016623884688053018423c40039bd2043c0348e5d017208cc82390a1021e02e41198069208e1654107827500520f3c1e183d5070a3974217805d000601640718dd301360fdc01a873c81c701a41198595041e09d4823805901c637140b58dcc81c7017404d803501ca378436584910e820dc202cc05d01c60164236d04d06e1000e217805d1cba043c05c823300d2411c2ca820f04ea00a41e783d5070a3dd40018dd31d0a026c2c5905080070174297846d1fc2068400187370d9600d43a0901d1bad11b62368dcd02e23702236c05d08d914be02e8dcf209e39ea217c0b900520f0c72d40e39cee124471440b981c63974087806900520e1421783cd0172398223dc5250e9a1df2236c09b006a0fdc6f340b980ba396405c90491b9110be071805d1cba0db4087806900520e141eb8043085e398472f858306e61d0c7d5876f0f2a023410a85b30ef2114c6f6848f098910be73080e306da00a41eb8e5f085e043c2cd8e5d01c6017401483850b060dcc7d587950e861dd4021834500d206fc04682151bea3fac3bc852f0aa237b472b8e631cce123c2e386550a9e0bfc31d899e885f0db421c442b8c2a3992074c59f041d038e01480e30782396a071ce5b01c6397a02cce291b9e016484540e381c603a21acc2510a9d03a6087806920a6402c72b40e789ce13bc21d40e38052022c087806907760e1472f8703042a0d1c0df8e5d01c642847308e59198a330c2ab80e7085610bc1ac8e690b021cd40698e0d0f2e045407481970f6e399c09b861d055618da073d0091cca38342bf873481c708542d0834701ce10ac217835901c633446678e7120da19ec074c47b08d9038e0df80e91fc204540d0802701323964734858101a61e54363800701c50d662d082f50426056c144818902361994341832281d3383c71885811cd1039e0df90091c5e39747198f7302b6056413a8291003e06840d6824908760fa40678e5906b21ccc363800381d2000c0734e33842a0bd47078e310afe16047434e318e6a3832707ce0f1cd538be8368e709c5b13b427a84369c1f05c47074df39eaa16aa087cde9021e3932353c64108fd043e7168e5d00520e146f9810f0d4e0f5472f87039c4a05ac72b46a780520e147168e5d1cc237cc0878e25070a3f0402e87470e12410c72b410f9f821cfc0db805d067e019c81590a10e06372c0d0809b1fc2055c706810f0d4d38b67268e5d005237cc72d83c1078601ac1dd90471cbe398472c8dcb0b0a39843e98f5d0f2e3cb40694e2b80d60232713c3f51f41388e1f484129c27019c0464df58aa6185c2d5405f80be410a1acc3591be937de3a886de9beb1f4c6e04df38052170411c4ded9cd2199c7334deb832e029a6e4c58306e6155c809479f87d23cea014cde90f3e37240144de781ca41ec1aa4de19c5638a46e2805d01360fdc39ed05701c900a601480948173398472c873d1b9500a672e80b900521e7c712805900d21f2c10a8e5b1cae05ac6f04de3825a047a6f0ce611cbe160c82283731b961cfc7d58f5d0f2a1f4c72c84731cce37562aa85b08fa700d4841479f8f3e00a405c8095042a1f4c7128dd51c9e) (ReplayFast.packedGroup 6 0x3cda912c505065e487c0c9520d81e64832911c12f21f948866fd90d91d11473606e83372399487e7a78788a43b1c44372521b86ba44428d6c5091e85098e13191aca43301cc1075217825204bc01351dd8a0e47722e8c5d10a9d485618b82c104d5484e0778026a337132c8cd521184860c8a18ec317063a0d62907c317059548360768026a417301c0a08aaea4130a8431752078d5e42a2902c2cb059a012c0f252039126225c2a75201923e248c2a751ff8bbe2d8a8fec5010a0a29228fdc1330a12067c13482d0a3f30fb42e851f7853e009a8e0cf371e960a842a742dd8a0e0d748e0847e834709f416e81a2a2ef0cb42829177237547d6285819ea3e702a40cf51f1849e009a8f7c1fd01e60a4a8a8c507082513d614791ef0521139627284f522a2105a1accf4b06b20c8a8f7c06f042147b61508322a3d7140447c51e981ba06a2167d1b3059d479e284819ea3cb0c8c7a5824d0a9d478e58a917313e9478606a81390879477e034820aa3bb0d7420951db898e42b28ecc1db04e5475e31b87bb0ee14756099819ea35f17948d751d388ae106a8e8c1210c6246e626691b8a39f1e2409086310909473628b81a8a3971b848b951c988ae3cea8e3c45721014716064826e9b8b03246e251c3828a145c0d34f2b8bba112c79590cea38313bc20951bf826603240cf50cf8bba433a8dec4cd026646e28ddc50521e546e61ae8484a36f1cc42828f4f21e546d62a791b1040e0be28d9c31704e146c632c865d0a9d46be05a825ea35b065c16451ab839e09028d4c51b0875469e05a910aa3370de425a4f31866e3cc284ec33921393e6e3408f9a85d70e2c1755065875a41928a6c3d3214537862c2914c8acb15946f04dc9871637228c8c6412335430619c90c0a2a714248c847c9a2a61f22694c5552281346e68d8d28a24b145c892507b864e41ea742c21f1d094176036905c821f01540874ccf8076333a14dc1bb05351cae1a0872a87cf0d041f3471b86821c6a394c3410e5146961959122a33314648cc504f866a413a8bec32f22f945762cb915ca0430e8c81051a380ce3f82250c07509411dde0308776a327147c8c94f7d8ae63df28a9c34722a514be027852e8feb0f3c3fa47cb80ee1f2a7e4c04f1f91468619d8f271e4614648cc81a70c8604e4259519f89f6111c29351238a06448a8cec131033d466e14e8fdaa3330cec34e50a5865e14143708f29032642943c4519783f60bda827c515209d465628c8f271e46069c16d869ca2e7140c8b9519381f206ba8c8c1330c82120a8c7c29f2141320e28784ff0a4932066418c8109ed46360a8843c812f025c0d344d99e461a7c34d84d905be1c9a728c1a91ca2042a8c5c5170282069a8c4c4bf0a51461e28986810a4e3e6c3bd85f91e4e3d9406a81a8a30b14947cc869ca3070c5c0e7826ca1430a3c148809f2141460683682caa2ff073c83690aea2fb14140ca517b889604228bcc19522ef1ba43ec8690a2eb1af40d45173816606528b8c63b0a9d45be16481291f8d3df6023826903d10bae2ab8f7d1fd50ba6175830b05d1181e2e28606a0cb155c6f9902086e33d741b84e2f8dfa146c1e187f50a0e117483247c98ad60ee471780770f9245b628383e91b993e260338f88a2d73d748af516986ba0f8284cc03b2131459e22b85f69a67102c2f64d1f85f63d7a68dcd1b1a660e2c68f516580ca10da79ec0631e793f0e00e8fc29e7b163c79e51638bda031c2f75161a02a37528afc5571f5d45762e3860ea2b70ed46a551598b8e16643074f619ec21a426a5c40b1f0534f60238d3c8d5f1abc8314d299a52352a69ec57304d20792694cd291a7945260329148a2af0e1481746c1870a1b02727c0570e663eac7275155807a02428a9c189031606fc03b8026a2a313d40c284e50316034406580490825453e28c81a8a29b154c11085aea297141419786909c5301dc714514980d610da719c3931c6544ee393877aa10715c402183c92275346e1c8839d1a3534a61c38d289a7314648414d259a720e5c1c68d249a73346c1d18d38858f012c1635147809a17ca8a2c05706e9450e2e38fbca28316042d8513f83b609aa89ec571078a44ee205836aa273159c2f750378312062c81b51378e0e1d141bb513585b22bd2899c6110b5944c62bb8486a25f0614896c187036544ae2b585c2a1f7144c87d51298b2a083a893c4a305f544960a081a4a24702dc0ca512186960d1c258511f8ae215bc23f511d8a3a197c0a884b2a2371a142e684f6a23313fc83d51178c82121288ac149029e009a889c5110d0205fc27f874ca22311742638480858f0b1c876510f849e0a42886c3450692104a885c07f0219442627f90f2a20f13fc8798f590a49441627f90f322073d6429351018dd614a287fc52902121b5e36b8786a1fb03140cf44e989de13a425950fb83520986375852484bb0984184825ca1f33c8c793833b21a606a42fc90f781aa10fa83cc51b20f210fa87ac45d0a360de42638f5b09623fce32181391fe543ce19580b1032943c61f484189b733bfc6dc838d1e1d43be10082fc893f127c21b50ed8aee07a2875c51b070210fa202c4fb211e1012874c1fb05f9439e0fd90e5a11a0a3a871c56d03d143863f0869ca09b090c82650df8b3e083286ec2450f21436e232811ea1b301bc10550d78f16))) (q (q (ReplayFast.packedGroup 6 0xbe43218667059649040de929684ef12ac9558df904ee4a9c13b870325210b560518fd904dd09de6fc82d5003600740c38277160a01fc6c48d8f042e087c6c18d9703ba19e46078c131b2a18040b88d9b1ae240642c882c1247a153a13bc1b101ea09da16ac2d51bf32bc45ca88cf80fe0c046c742d58362061c749827711a6233c582807f1b1e36246b78217043e09ec6c18d971b36077433c8591203236542a78171247a0b046b842778e0619fc4fa8b2523c62ca40bf832f0c0209dc6c78dfb0102040458684571d4d09de6fc82771b1202040808b0d08ae3a2a13bc2d504ed37e66b78df902e60b646ff866f1c093a4e0d881ab1d262c1403f8d8f1b1235dc10f816b1b2e19e46ca4e93a3ee07b46c48e891c6a08a416d8e8f0cda3a4a8fbc33101aa21fc43d89f5164a2ca4320832f0c0203bc8fb81211e6a1b7c79187130d360a1416c82e31c6d47de16882cd03b647da955d2bd2572019c9558af1172a2a5418092bb827e38da955d291254e4aac95d52c186f24afe28d8434a57b4ae40339272a5770c0474452b9a0a6411c04681db05924ade18b826aa4ef073c01f803d24ed4ad691e9297853a4a5a959c26323a94ac600780faa55f4a9c5ca52ad8de61f948cc52ab83da4a9a954cb95175e2eec54a81458a2e0cec8278145248d4a9e6078aaf18264a9619b9288a5232bc45928b0514de2ca41989288a48324bc4878835067214549485013865e404c79a51e3865e06348f18f4f24814a8e1608322a54311440854d8b8e421b7a381c07f1b1509de19882d904ee1c0a933c06724ce023294fc6bb22f94a7617d859f041e01bc21e526783b6499a94dc20b21b24a66039843ca52f48ec8d852918d3a42943ef51df83b604bc1644d8b83da0c046c54ee181863b8285cc06702b53e9601e826a924b03e414644ab9f4a24ac49384ab124a42e4190925ca17344bc79c492595a62ee419b91de8b4f01b405144ab89562c9c60883010b4d17ee0ed826d22c609aa2d3c4ab1f4a2b4c60883332522315c792815d164e314c1248929124a3a9494b84f51d5e15f42cf85950bf63acc755864f0c8e16a42d390b91f594a5e60885f9252b434c3f286f324dd3c96124828d1ea203542fc8f25229d4a4e0ee9180a52330441998bb923bf315c89fd28918a53e960c384ab1256249c89f925d164e01fc0c3829d247a24ac4938bb918ae48ec8d88c5305f60be4300814d041e166c6808d9b053a061c0a681471f4944fe2558b271256249c608807f0602477c1248d8f19e2489c89f8291051a166c945c069042144fe12480f3241a411c89f51dfa3be363a7d2d053246912ae7d284ab039e4a0614e82c9026606ca7d2c4ab15a624ac4938c110666315c6299289177209247a281cf25023e949495281839e0924136912f04723d442de85b90b8e4a2c8e0c68323813e961248f45007a073c03481b31dc3065c05e91f7059112ae4958927030e49442554ec39bba365407e8dfe895706c40e7892b124e12ac11b82410b2a16f433990af241e0b448c082a1053e3d14022928b0a9e42842f48f731d77005c06644ab9822315c19a81b114b624ac4938ebb04923d1401e9281039e08e47d281fd252207fc0fe82491e8a02a40c381cf0c86199c85782d106360a8414f918f0242199490680270bf214740d784ab0d3613e476187de9d77304462b833518a606c452d81cf04a60aac5dc86011d7617043398c29241e0b448c084511e8a04842e986190f6202a43d784cf1d871b840c84ebb842a08e47af806901c64a347618ed91cca3b842b285591d7606d402186f9011e1e5c1c285b0a4a30a74857923b0c764942949c2410ce642bc16882a1053e011494590a0a50317041199281011d4a468c9926302b6132c7c7528f848208e4946c0691fa54a2e0e785bd0b7219cc2a785c72301038e03480e2a51318048f48f259e4a434a928d23d0a9e46c410182f8a17b053485e51dfa4a2477c74452878a2a43028fdc67323f645fa942c5e90a9d46fe28591bea5073fec709528181e60a3293fc65f24fb054417d527b827e0b9a93cc0a923a949de7a29275862e0b228eac50923a949ce032843ca3b70de48ed5271899249a2937c51909a50fe628083f90d2149b6264845d22a549ae7f784b0a4d3437c7af820b00e612d292ec29d24763ce4341925ca177141c85d5267807e0b22932cfbf0c6d498e14f8115059149469288c10a4c31c443784263830a098c191525fa2e643cc5b1525d853a3ce434291b4a4b702c492d8259038a1904168525b82fe1c34393829724b319041665171a46645c416851b3a3660b228fcc63f03ae0b4226bc25123f1068e79380dd0346135c0d4525783aa0b2292ac1d505a1494e0e282caa4a32c9c0f68bb8a49f2bc406e8a6ea49b2a0c56891b713cd492e60791b7146d49261bc8438a31f0c5c8c752479e4a069a7fbd1991fee069a922c4df09de1062921c1c323ed490659290cf16293de68698f79229d48fe0549178a3e713e48f9523d8d0a0934191523b83ba48e631f82ca83470604793871303461c9a8f4c51923d1136626c827e812301940485237967246dc50d51f5819247d291ac3230592076c7e3523383ba18fc1684f479e8e1bc2909c0f5242548c6318922f8ba61a32916c5050d2148ae14b8726a4530cdc0d4507181ee41c2913c189053e) (ReplayFast.packedGroup 6 0x491e90881f0a46f1f94379918a8e2b07ac17c41ef83de047c38a8a1a9ed715cc7a947159412296c52c85df065a091452e9247067218047b582830e2a1c5c79487e324574a043484f6b8c0219fc196824501aa224479184d9250e28dc8c68a509123177c38687ad2509136619c871309b1187e0a88e04866302a42e98f9085db01b40aa41f186560b2c16681c5024249420f7d2370c82047c0f7829d05960b340e2812103e22dd4919832b253507c619781b31e6a1b7c3728f230e2207c4058824504b107c65b98b7706721804943869b24fa2daa0f7d2370c8207bc12281f118220cc4123868118ad091e058832b02fe496c090818f0dbe1b943938711052e494c12c41f1848a02c4195817f0cfe46ec36f86e50e2209643c681c5181e0b2c198922a83df047c91b8b751ed62dcc0d98b77030e047c197864103de0b44165812106364a7c79a41ef830e047c5aa8331065e19fc448889502fe190494e829706360b049538f3522fa497c09281230156141c95587df0fc23ca435587230d6e1a443c482470bb63cbc5b585150c9e050c17382ed02e207c40f7849b0d62187c2994f2f89923cba955d28722da2daa953c187065e4a7e36f86e91e461f6494390cf16d645b45b1529d8c020cc4197811f1122225415582cd214a04843ef8f350d361ba4323864d0fb21a443c485db0baa475a94dc24524a349440c7529980ca023293ec64324f948de08f9236a52f14740d75237977248dc5db529188a20432942c78d01fe1862940c4cf0d3d068e79381a323d2304a93bc6bb0fc9491e9339235248e49dc52e92a514b149de12280b123761b7c3728f270e2247a43c68c54a4e71f3c2ef868ca27f315c89f8ad2a4cf2ddc54192a516e5487e90f91baa4a3487412c524ba4962d52926c2251d1d072637481c8a48f49345695235866e0ce456a523396ea02c452d520989e2138c24051fb86960d1424351f78eae1b54201810907c643da04bc517012d478e124826ca117112c19c86012115477e2d2823c9d77411c01e8ebaa3831e943cc517980ca01a41465171862e0b0c136516f81fa363a86fc07f04554366709927301193f560ed8fa49f9f166c3074ee1a55a49ba700c0b3032137f61979172919f17e486945fb865e3cd2255c4630cae18ec90441358676146492390d2823f233c0df8135049212ac08f81cf1e8a07f413681b31dc2032429d85490bd9047e2558135119e06fc0d98e01030a436409a84ab0366233c0ae82491bfa061408f821109ea007430585fa9bfb0774919819704d517ee8e08fbc823f06fc12485430c1a167c2fd8f6520e20a7c0949227059a13c42758675023e12bc0ac44ab826a233c6fe81fb036212ac8fb8a37106a09247a281cf04da07fc0fe81bf03d6297419a80f91eca17e42e3917123260454022813902b6445432084c9018242bc2f682970b7a3e3c321869b1f9e0bb26fec135119e38040c381bf049237f41488fd521b3497479c887f00fe319a7eac59b042201cc8c94dfd81f204d22fdc53f0a6a17ea6cdc38b1b5d233e6fe88cf039e08e48fd81b2919f04d46fe8249051a366c86c8fd51652233c6094fd59faa01fc6c78301155e3c9619d8f24a1b3019495c4d9b853a0be46cd8e049fab29bc58283331e49381614e82f69bfb04d4492c249124936fe054929e84ef0cbc282917883931f640e4420da42610f209ac277026a073c1069281039e36fc1208dfd0ce642ba6fec1cf1b7e09048f181b29b7f073c0df806924ee3dcc2a181b31dc23d1418b916e841b12ac09a91f704ee06c410691f7036206fc0c3883524a108360e7820d0482165491a8f72841b3d7c0e781bf00d2038c93b8f730a6a14fc106851f2482098e2f68fcc841b49dc41a81cf041a0b2441a812d2425083618b829f1faa3d1209ac277037e04d470081b3030a083414e923d04c6165486f820e914b35bc6df81031bf9098e09a827703660614700820d053a48f40df88a511522bc49278263064643647bf88a9053a477c714820f0b363812452c1b3030a3804106829d247a06fc45290df803a4366039929705f522960d98e01041a0a748ef81851c52083c2a1859b114a493c13183231efe38167e38129033e35e626e84e1087d22965378b25254a2ca2106c1eb041a437c10590d90b2a01cc4528af1172a2a5403f8301027e35e2452ce05114a03744678aaea49f319c910ccf1045233ea702cb05249e379491082db1c0948d60379298835b35bc6b580ff1b2504d613b929b053a4a7413b929b053a061c7148073035606b40a3820f0a86166c91f9235064604d47e352638c820b2a920c3e9087d48fe279843e8acb08942b24e0180d24ae2452cd6f244208a4700427784ee073c11c91fb114a06ca8fbc1cf065e47dc85782c90c6204843c48f4f1e6947de282832f062e460c7a285d3247d478e18b8f45032e19cc1684e93a4c6019c0aa48a584ee073c11b8239036249dc0e785c10b7216f4339808f215e45fc9078017003a006c1508f45250a0332381c5c1011d09de13b829d05f20bdc3818d9b1152229414e818725691c0e13b829d05ee499c17c84ab0e0606cc74991e31bf337e467851e3853a4aca749c643249e29bc69c8b289bf3336410e8c669b370a7491d865d0cbe196433382cd1fc206cc7e1818524791c0e14e82f7030e06c40a8923d053a)) (q (ReplayFast.packedGroup 6 0x1c343e7825d23e61a42170c11f03e206c40d1864d0c8207542fc82df03de0a7c18b81c30266177c16891d5038a17e405492b31a7a09740f2870f0a761ebc8388619051a4aac70180690202366216fcc0f18aa4a5456841d583e2190432681a30362047c44981c3062e0c6c150829f05220a3c06a806f1ee20b842ef88a509ea04cc2ef81a305220354196811f05a247e40e281d505be1f5434884f923aa47ec85042df8daa1c44853825d0152067c26e84e10a160b7c29b85d0914b14d429f859f0b2a17bc76f8ed71db63ab4720861505b6304c55781670676146472842e1862e0a44147806f1ee20a5c0e1832d0cfe248c6078c5515a20b8419d818124de04fc3e786ed218e1aac61d850b2446463c0cf8dc705820954712489383de07c2350c5730bdd04a62558128820b0c6c18b81c30346047c148828f01aa01bc8538f710d4209040ff807b020a02a40cf84dd0a160b7c29b84d70a9d1a8627a853f0bde3b44756816b1c810b866078c5505c22b42326c1a30362047c44b889315062d545bb813f24de1bcc3f290d3209e17e45b584ab0c8204a457288a50602363c9418e36825304a418b829f052241c40979254825306149338f6d059a0b2c09481d720e2153c0ff8292848f193c35041f18346047c7fa824703663a449198a5b0c9a17e414e81871eda0cac495892724fe3f8c62b8c49059a07c428a8121061a063c811d2770d3d3f8e14e863f0c7646d27b6c68520453a4632685f90366061c123829d1fea068c08f927f0c820b34165804b1d2220d452c85df1eda42f40eb8f5319fe47c27b6d2c5255249f46cc4e91816246dc85281f118aa311c3ef830d1063145434f464d9fea06cc0c38247053a068c08f8641059a0b2c0de804b0c9a20d4887464d859a0b2c02580b1248e0c7c63e8fe305210a1e14382f6848f3fd43268a5b0366047c9198c111256249c0c381a318ae1a0419a8831123e091c12191ed1eda061c07c91930c16183474890b90a9d3db66089205164d247e4958927034618fc31d88cf8c1618342a748319822068c62b83350d02296c320824704863db2326c11f0346492c0d98ff5123e233c3268831106a29642ef92c9030e03e48c9860b0c1a3a4485c8f530a9e377c70182a1095603f41668f891b3142e68fc81d70b7a045490782412172434401f91149d23034492b92b323da0a34065854f03fa007c0eb815b05960c6c8b6464d8bf2047c92582ab2376487c8bb91b70dbe156c2eb891d1242315479183350d36191c32691d6919f068c08f86310c7e18ec33392af243e3d4c2ef88351d5a3b7c16c88cf1d21247e0d1811f2496190448f8831106a29642ef92c923de03e48c992b50522056c18b811505994b264fa83011d5a4b2493e491f8346047c92580b1237646dc36f8923123e3154791904f188e4ad45929205a40a0c046ec52cd88ba131c961c50706ba11fa956c53f0bdd233e3058fbc85c33c8c4678681066606047938f23229e0b8406a872704860a42902d2b325593fd60d1811f16ea3fd496181b3023e061c5728b730346282414e90a50fbe0cbc320927f16ee0b34165920516d60484025856d0a2a3cd437487d9219e2d8c96685f9258a1a64927851f07d2190c02c8f8ea59b224c44b910f81f2464c88792cb829a051c0134ff5823e2dd40d9811f16aa28240d1864116ee4b2c7fa92cd062e0c6c150829f030e224c44b80f92326182c306828d240607f48fc81d70b7a056c120803f222a45b406890d0a59b429416587df03ae413c5b584ab0c1618349014ff59126225c7fa52cb823e2d540d1864115ca22941808d8f258a4b2618b92c781f2464c955807305194b1616682cb00964362961c29d16ea282485287df1126225c14e81fb05f2190c8cb865f0cce19b45bb8b6b059a0b2c11f85150096045403391a30d32009c90685f9221d4af6149910f040a009a8f8cf4b059a0c8c09691f0a573141c7974ff59fea1f7c8278b6b256b03e495a829103aa483a7fac893112e429418b829f05223fd490652b581f2464c887911485c30cd428c919905c2069a8f6c68323d94ace022804705a1495e18b824f0196011492b52af98a6487c52c52aba5560a42956cfe30196005c127910f25570a342cd8210a55301fc4fa4ddba08e00f400b80ca914b01fc57241ad835a229407e81011bb5488e2859222a537414c823819ea50b1b84879527988ca13da933c12f24ad44fe36e8178a14f02d48bd4fdb887610e41f690a691f323e447e802685bf06147a1850b11f907be3208fda834707bc0d881ef023e499c94282df2322068a448c7cf0d21068e0f781a3255d0b7e91a913e8347091491a832d05be2b5462a81a30bbe1c3493c90c885bf0cb433f824505be2b442ef860109b222443e782830d221c5c26787e321810b7e0c080dd23d234e437686f10d561c5c16f827ca50b07bc8c88bb7152a047c9338bb90bbe0cb40f792a925564a14376863125354aae54a8bbb24de2e527fbc51906763fda92fd0c71fda497a7fbcf271e463fda953c2c90aee0b3294fc07502b54a7614e8322a5373ca434884f902663cba942cbb917762edc19685190676177c34687cf1e4e3c8c93781a723322e54940c1390c86375a933d267167149f616585732409497e05a85e504b9496e37786dd02e9494e03f8b26a4a308e412080691ee5) (ReplayFast.packedGroup 6 0x12fc4da4f759eea12ba9acc4ef09c2120a85bd0b70ef54d5e7af918d0f954106820843ea6ab007c00880cea6a719042435351899a0f7a9a7c347086b13ac2798434a69b13f427f8952a69313f427f8a429bc711846f15347810205ea94ec18725393c5692793469e0b4d24782838d1e294d2e9a48da9071636c29a4c399074a3bca9a3ccf518ce33ec1758cf2a68b0cec87d534382ce38f2994d32912ad4d0607c81b2a30b14448c25217a4860b3416581bd242d4cfe2858412a66b06f499a4de3853e378a130c51304c2069299eced101994cee27e84ff09f6293299cc4fd09f6271299bc56b08fd003e007800d01f54cd60df8236a6671b848d253318a2609840d34e8fa6623a2474782291b114cc69988d97043e363a998c221043a3aaa997c4fd09f62b12769c27b1da54cb619b90faa657216442590c710d14ca68638966a63f13bc21f4e19a0fa36540b68e18a62f38f46ca81611c314c063ad8528a0fb3aa46c7816f1c2d0ebe2618081089e0eba24bc50f092d18e631c907c8e1b1c348645123816e178489152f7830e4c7c0d7521d86062c92386d21d0e1948b619786e11e5245f491680a925ed3d368608f4d219d42e628290b90e61482e318930089af135c9054f538ace3d4a178cf7f05e1008601093170a9d4ac603292b1011d4c9e0fd908d1f514c962b981e8a64701cc7b953219f9207a42b98412a63f4c5419142eda6320bb298ec50909014c561799314a63700f47e55319803e006407d53179f86008c07d5315823618ae31582a8a33b1424061919c848f0cd41234e5181ba39428f4c33923d14c4e28e9010a087410c0f18ff11f924014452526788ae025212ac32504aa0adc1569266a4b7496c0d3531188d61062987c2a3232d1f360a89192836f06dc3e681f280f3053c1c080789faf01247eb530d8cae118c257530b8a123732314c59d0c514c26222810ca4f71bbc391927aa60f0ccc19d8c12a60b091419286aaa4f70a6417f927aa60714d42b99250a603048415f4e918a363a448d451ff9e521a3438786ab0562096a38acf530b8e4b6a13ec6ed0de21aac38b82970e2a09f2326c64d187a2dd42f08c528c9b19342ee91fe8c9b19345b952ff83a608e297ec26b0b8e4bee2b985ec8043008400d80fa85cf0bfc17352f98dc241ea97bc5d304e54bd619181c5052e4bce1938127221f443c83d52f183a617ac13951c3865e470a977c045026d18b6316846505514bb614c82bca5d70a9417c52e983f63c92973c1fb1ea11c0e3818236a5cb133404742a78d060a9c19152e3803e00440664f799e4e3c8c7bc52c98bf21a6215ec2ff057945a62e084cd22d1091e28a82469e6b3cd43c4812125914b8619490cea38347042f352b5837a06fc11c4429885210f2189c313052e4ad296fc1d1018e09ca96ec03d01994b6e29a860e9fa3050c7e852d985460bea8efc07b038a477a95ec239257a08fa96bc5f905293d5e7ab818ea5ab164c2a7521d9e464302891d0c9243a448a969c04b04794b462e0823ea59f07ec96786f30fca466486986430bf24392967c33b0a32234c0d380d502724b169628fa8a59318c479752c5862e465a89fd13f0dc5431619790c488bf118422f82a8a57b010487652b585f24abe0f5827ea55317cc242529583f6423487481ab1f5149f639087270486464c07c8139051a07ac1725277810205da7e8c3350c9e3f44827526b8bf2190c34c52678e5a1f6434651f98606071c8fc525785de0a3292ac56d03cd494e152855f8c72157a925cf271e463fdc18b8f78a48f09243ed87df0dda3de2809c12720250a162e9844121010a06142830d050148ce3098690a40b174c20d51fb83e213bc79d51f99b1e11e472b51f3a17a385a8f8c50520f51f6e19785050dc23ca43ed4f7986763de28f7c03f026d470e6fe8f4f219d465619991c28fb745f43ed8690a2df0924963514f8dc2064a39bc04f0e6d443e371871f057943163708f291e6a0ae43c450bda0a600fc00c8136a1731f5c35d907aa14f004400c808ca0fb18f42a741c98a0a0cbc0e4917c9feb0d2c1a2847e9da3011c02282c89d2737648b78dfa9d2310fc1bc84589c07172421f4dc7859a012c1654dc18046005406549278a320cec0d3491f86764652469c33b229d2296283841909de121a449cffb1f4d19362f28c3a8c77093c05f8cca8ba30de427cc51b24d5135e0a1813f15910b0e36e86ee8413131c22e81f186ba3d8a0efc14d218507562b785ee825f04bc0ef82d08347093c868415583f608e2094c1c1037e0a3a082c1f12322041208fd071257904160f881b103aa30445698105023e068c495892718ae49bc37987e521a6413c2fc81291891047e6088ad3027e2c9c92983011b1e38dc6e08e92820b07540f881b1123e068c6088ad318a6047c5ba892b124e18fc31d86670cea19cc62b926f0de21bcc36a87e5209e312428d81050a9e0dfc2d184b5095e08242328154820b06140d18f6d09ae0b1416185d3020913d61f68dcc85c30cb42ef878d1fda1a3216fd0d30676146483e41ef844e363a0eac1a303e206c408f864d0c8207542fc82df0bbe07bc0e1831705420a7c17084f5025e065c27c801d0a76217c4698f711ea604fc72044f9a0e20a3486890c489eb17e416f85df03460b448fc81c509ea3c9c467885f125e49bc46944f5865a)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc2528fe10be603bc6f55361946a33d28b0c02f1c4d44f689e857319fd44f651a8669037a33d480ac6850d060d1c9b0452d8cd208c451a90890afa4eac2968a350d0a13cc19084eb09c606f480a858119ea341467f83470ae618a2296c52d0c2e33ea296c2150a5a341c6958d1d0b0234c40b38caf095a42a2296c52d005e0fd47d78f5d0f2e16cc67d508980b6319a51ac05b146a319a253c4a72151337618d8cdca0d711d49b64cdd88e611d41668cdca02f19bc6b24a35946a4056334823119f528d633482150d0a1a0c2c18399146a0d142bc8fbd20d6372680b85b31a5e34ce3428cff1a6633da697c6151a01015e02b9014946b085451a82eb1a0d28d602b82151b924224697817302da28d469350a98d06167c17a8664a11308541cc858300ae458281ec7971eba409a7f3c38b21513a1e63783a718e133767e4804f063e33726a8c5530aaa359c6a8915b1a893376743913d04dd19a602d8669047d0c16155830491c30e143c593a4919705cc6aa46698b7206f42b692d5207a33c434286832756153c67a84eb063613c466e838d0cd20be468285c111e6232c32788e10cf212ba334c4e309e219a4338847e99bb33743368d3099bb337410a90290e0e1d147f386791a4d40f681e8cf100b606f4639856d0b724eac63592d5211219b463d508998da319410a82d921120d3433c87bea5ab1a14341834725a941ae1cc805720d5409e2ab83a5204d4e9e0b9816d193944ce0b98d3aa07b016c2d2823ea043108c6454ce199c2337466f915b19cd32fe0b38cb88f2701543c94585884231da0fbc055068e1a1434181bd2756153c2a88577207a420c0fb8665094616120fbc1f7197d16162c2805503ee16c46578cbd196a40843cb508382ce32da810cf5d204140f6341903d1aca34ac33283a30946355281ec683075a0e946988d2709461992658c399074a3472654c5532265324e6aa839918e1321e3278d1719da0b5c65f47bf8f7e31c469d838d1a4d1efe3df8c6b072e34723dfc389074631b202dc05b190e1efc3378c930b3a4eac651ccf9074233ca649c66f275233d25fecd0d072a342251ac47719311efe81e8c8700b60e141178235042a2ff49d390830f7e28d467a838b195e3374683805f05ae125438281630eea326432a84770c3a34ba51acd47071634c23dfc4eb09e212e4020831b0af20dac2398475059a07a48fa87bf1a2e32fc0b18ca48f7f0c6c16682f70f7e336c6568d09192e0b8c24a8bc5024e28d23dfd3a70f7e32a466f8c9319d60b6c24a82b917891efe16c8ca3197a323c6588555057218743df901e9947017c3828775194612540b18c9a99470b640b18c0b178a19543198ca2a107420c9d48d091962058c64d847d0cf540f6020903d00b54eb69d68391073a34729d6cd35071634829d4c39519f1420e841838b072a349a841cd3b0742347281ec3851f4d321e11a8cfa97fb01ac02d838519a1016e11a8cfb275a08bc10a805a8cd7132c257405b8e020c6c66c8cf10b0a19ac17c8d0505b23f1480f81f300b633d4643800719e60eec2198bfd1a0218045fc466b8e0233c433587971eba017c6558fab0d0a13cc19084eb09c606f47e08cf5068e16743c5862927560efc2b9857719e633dc67f93a91a0519ae2c281bd207a37546828d03210619ac67c53ad845e08d410a81bd0e661e5467d8cd919e216146ea8d03207a34148418cf908e633cc2ab902f08ee00e464a50838b0a375468186851d0a33cc2d990170c4a33fc2cb90831a02185467b503d8b0a375468185b30b62405c2ab8cff19e64eac239908319f233dc81e861519ea166468053ab8d0a1a0c0de83450af2153a9d4c55b07ea0d4a9d3c5830b0a337a9d2cd3f1a560e3463953a38aae155469753a1888e17747b0539fa73e275c2f289c2a73f17842ef89c4a73b155c1c58feaa737123c2c58654a73316142d8437780c212541bb53978b22170a903c2b9240d495e18b9256a72b18047cd539388a603748ba5391865a177c7b051758a2613f48ba538f8a263d823dec3e90f7945561e89154a71b019c82f538b807e3e9a9c4c44d089e268a7dfcfbf039936767768ee3074636729c3c5130a4e3e648cc5385838e0c0c72b44ef89de138423f4c1d826e12124dccc1d1372110c4e14c1d889e112460e521da43a2faa9c1c50708fd4e06226845313654dfe32f815ca40b04fc1999330859f073c167518f8a0a14843b48788a23f1df43708f2922fa452c0549204a0d3447c2f6868520d1409683d902523153f4614c8fd085430a84467918ea6fb186435c8780a6f744bc8b65379a1a63e6429447e78d0209143f390c09c030ce48c245038a0638028dec641237947f627e91fca2330c9c88c41a381e2068a949c5d304dd461e19d9186a14304a4850449f8a36127a87cc51921f1026e036809a9ffb16e47fe4f6189fa3d8286bc07521ad0a9e0c482a68ad315a494950b78a2242dc2925363894a4d8a769c47d05913a366ff8ed31d194dde196868ea6eb13f427f883ea6e7364c10c8e8aa6e313ac21b536f88ea45429b6c47305994cb606e932ca6d714442898968a6d3144c7d953679e9e431a9b2c0731fc11b9e852917d062e1b9a914c0dd24514c7e28d84b089cf139c98f536380ea0e0a065c017001a032a9b0c5a10a9d4d7e7fb87cea6bb130c5af535b8986) (ReplayFast.packedGroup 6 0x191a175c31f03cb3ddc714403980d20232002c2eb19e60014209836d00b61a14279868309d606f41ea80390ada16442a780151b9e07943078437017203e467f83f512163c9442c41e58d0a17b201cccfb000a0f541b684f309d610dc02d80b919b200e402d822103ca319a323c68525f50f561b6800508690d5e279937083cb0194217403999e60014209810f00b61a1434181bd03ca191c2b6803907ea2c2443c87b88073191c0f2855d06ae00e40908005021e016c904902f0e66342c7d5816d18de01041ea90070ce232cc3bb8d528c8f0d5c09084e309e244c432346079c4e3d54303464783ca15741ab8039000a104c19f810f00b61a1434181bd0cfa35341fa8b1910f221d458d8faf162e17542a787330c2615f43808d610d4a3ef42cb8ce51aca191c80f467d83ca0014209805b05d60fd430b8b1683cb0014209868503ca4bec6a741e586ae048490480050826043c02d81e500b6043c2668dd11619194e7de843486af0014209810f00b6138c2788c951cda11fc175835707ee07921abc2eb00b6325473684f109c611fc002841306ad181e2c18617212d0d5e1ab805b0b4731f469e8cfe86af043c02d83f503c90bae0028cf683cb13345844005800a079425d8a3483cb001425d8cdc800b33e42d183d103ca00143378d3106ae0bac63d45a383ca0014220810f00b6168c33783579a2e08a410f8c7b06ae33b22d1cb1116262c3427e85110a421dec3be8f231e521a7434c83070d22184458741e5800a079480b8d5486af016c33e400599e6181c2d1800503ca1104087805b0f6a493c587939d16262c44586879709fa14447ae8f9b060e4e841ab45a3899a33e2002c0050c86079433d8a35000b181c32185f903ca0db400285a30a6a19d49d186530d0e043c02d867d249e133458746878c2233fa329c1e5021e016c34285ed0ca619f602083d1213d194e1f9924f1fd61e5c7ae835798ce0d5c679460783ca33ea002ccf9000a016c0de86830d0a153c00a8fc303ca0db478a83d1012500160f28573000a33fc3088cfa800b07942bb85730aa2162c087805b000a357c6968d670b561e5c3ca8f5d1f563f9c3bb902d194232e4645811500da4174217848b228a31d2002ccf9099217142bb853b0aa233e42c5864303ca110419f810f00b619f40de800518b6358c30e86070d2a1a5c6878c9f0096194c39f8739037206ec498891d0d0e1a2489d85208ca7190c18d8777205a32dc644806d022a3f840ad920d041e0be2303c61d126a2cb439c87c10ca60c0468740058b8a162c19f85ab0f2a3eac3d38777205a0014352861d197a32340368d210c8a30bc3038b2d07a209d463c820f044233aa690cc21228a0f4463c40058b1616ac3ca8fab000a41d268fc17319f1338651a8cdd89e2138c23f4c93843a40a251ac05b1cda48220f2c1e509c613c433c847e8f7316dc2a741e580b639b433b9208821f1ee41c281e51f06043c51a441380b613cc27184151a7a104a0f2c7b9021e079451ac7bf0cf228d20f2cc93146a016c025856d03ca1ee40878385063e11d466e8d4b081a09ba66eccdd18da34d41d48d3a99bb3374637838f18e133761c983971a91324e51a87b9021e016c27184f119261cdc70887be99270c6c92c4a35946a1ee408793a518e634fc1cb8393192633746a64cb1996231b41c58c6a946b043c3dc8a3519c231b41ca838b18e233746354ce1821e1ee451a83a507320eb468e8cdd1a7528d67db8c6f073234d2362d3ad0d891ee61c287b580b60252384c4eb247d1b1669583871a99043e1c28709021e076614a8cfa80131ed43dc86a50d8a002405d410f83b20e141d583ad146a043c1108cf3037a15e4575d01519b1043e1b6805b063606f4679852f0af21cdc9d58f8304a640542be859907e62bac087906b1ab1043e9d5857d0af2043c6548d32821f3e0c1f9805b0a5e094c3cb87950f461c040878ce11a2b171430885e699c333dc8ad902095d7338467485c50c2247046544a3583b20db451a8d270cea4e8a51ac05b0e6e19046a848e18e8209ba0ecc1d9074a0e14384cc6700b64002334c70903f111de02d809283b3016c14a81d918e60e148004295837a15b496a41d987460e7c1a68d4d1aaa01ec1c2805b063e0c6c687852d11c201d47c084a51aca42542d090d70846358467282951912087416c827b15d503be0ae91270f95016e18f831b00b619a411880ef070a4d842d087cb275611dc51a8c73073e0e8c6a681d91aa928d61c287cb0b420c7c18d83a507420e7463881d918dd11de1c287cb0b420c7c18d8c6b1a560eac1d68d211a4e07667bb93630946347a077ca3519ea06f433490150ae6076407790890462085467d8cff19ee11dc30884211a0114b68418d0e88ef40f42d941d983b203bc8448a350cd234746908d070b42059c0b98caf1f02349a0ecc0ef211228d433481bd0af240546848d3519ba44ca077c1bd0cd203bc2bb9015146a4224684817302da34ec23b8c9a81df42243348231042a06f4296913d26c2168480a93ab0aa207640eb80ef19f6185c2d787971eba45846838167195d03be03b821501de34542538deb1a1e341c64b8617213537ae6798d051a0637ac64a4c9f9ac634ac6b28c9f1bd718749034d1580ee03bc9d38d0f1a0e3454686861720c903be1a384e309e20454013847f063e)) (q (ReplayFast.packedGroup 6 0x11da314c1c9070a11622d9c6531bf9102e00e8015011d06e60dc81bb0d550f1e19b939283930f1c20581c9094e0aac403818d004a007400a83450046141c2d988f91bfa1ba43ec87890c6230722d9c4cd078d166614e90a488ef0d141a58f6307c2191a173c29905cd07262cc83c70b6611dc31485290976115c0e446298b6611dc1e383450efa1b84794917d229602a42e991d28b6716cc314877d07f71b84794917d07f6452a314c5990a0a149c28889392386204a1ecc347003a00541a283d907ae170404644778b32141433883c7068a11da2d9c5990c520f1c22b852d0b6614141a284770ce3149c288890a8b6714142d9880b1bfa02cc37286e10eb21df41ff84d50a4d14b6012801d002a008c29688f88ca702cc82446478a0e3fd2205c345069613342058ff48c5316642e544778efa133423b45cb868a3ad22d9c32f0a0a4e8486785dd09aa1cba2d1c6c701d5167609384a68b330f2c1e34591a2e6201a1e5c4cd0795161622987fc876b23f428383b487970f2c1fac441065e15242a1853b004a007400a854d068a008c90081c90bda23e41fa90cf0bba1f5c78386bb0bf605c4774452d8a92150c29d854d100e470c90044a7900e041445c43cb868a14b425383ca8a5b14342968513088216141a3912106921fbc0d584368b0b1104224845303922402296c5110a1e246a1e5c4410a0a14941e581c90a5a12fc47b452d888e12fc48943cb879614b22bbc32f0a5f1b8479483f922f914b622081c91216111c49c43cb88820d1423b87df06920d2c7ad926b25810f1e1e388e50ff20f2c2208449039223721e5c8e50a0a14b41e585268a5b0f1c1a284a78efa11de3708f29239e17ea1fac3f707ea09da209cf4f2295102e24083e18c62048491243d5868a0d2c3708f290bf61e240908631090d0f1e25d83c711ba0f54197850511ca14943be86e122e61fe21e3c3c707ab23941e5c51111e50f1e1e58441078e23921e5c505068a239488f8524878f0d14294918f0efa18c43708f290bf645f48a5812101520ede2e988a4876b0d241a2910d082a174c1bdc0a904ed07261a483450696141c23f9151082a18c42e980a903910c861a3834507520e5c77842959daa125471e42218fa60e746f941f78b8e172c14841e5832e010c065835d011d043e0cb80d104a6333a043c56300763efc831405380a604041d5808680b70cb42ef84fd0d21015e20584588057171c96d85ec800b00ac0028cf680ab196c2574005800a07941e38cfb000a07941e483c7249e4eac02a8597076a15f42bc810f18ce372467a8005275615f4087805680ab00140f283c700b61cdc02a8f8e83cb016c00285790a5e0c7c6a588e080ab016c0028737063641aa015c00500b6013c27984eb088200ac02a83cd2292024a02ac005275601542ce84410b2e10d202ac0550b4a001402d8f8f0e6d076666c821f19e1040e67a8d05091e33e202ac02b000a01541e78cfa80ab1104002802b03ee016c02784f309d64594049402b98ce00ac00293ab00aa168467a4055805601540ec8cf480ab00ac67a8005275615e41a2810f0d0a13cc19084eb09c606f431485991a5e33c466c80550f863412015c36d08821a1400283450d0615e43298c670206079400293ab0afa016c0878cff1a7a31f4015822124421afa110c5911a0237e4719410383ca016c08185a283cb0794633844103ee001402d804f09e613ac94c843683cb079403d8441000a4eac1bd81d9076e08841ef8294876f184c67d85911a0108862c8822086f7079403d8441000a4eac2d28617052a0dec1ef4295821e016c9278b0e83cb01ec220800503ca0f2c1db93508443110421a41e5800a11cc02d8737063613cc2e984411f064dbc16640058cfa0a5467d867d04420a54002807b03ca043c30b8cf322c23d743cb924f0b65088667f822103ca016c69e8cf307ee31f2110ccf30cfa0a5467d8005005e01ec33e829503ca11041ea83e108263e847ae87970c8e155c110810f08ee4e646734477844219f4002810f037a40542bb8d671a523b7c2538cbf1a210f560f284410826043c02d8b09044319f414a8005037a33ec67f82210ae62baa002c00500b60f546368041011a079422084f309d645921eacc6719c201ac020805b0782024a0fbc05b008238aa0f2c00519ee07940fb84771a7e0f54639447780b615b414a8c6d07a64e5c23b8d4283ef19f40f28cf7052a14b4687821d19ca16840fb829502e6343a296c1e519ee0a5468788cb052a043c02d831b077a14b458984a50f162c2c86b8d650c9e2c0a0fbcd551f0214b20f2c67119ee079433e83d50b09079633e867119ee07942a9868908420ef42d2810f00b60c6c68982290d0e3e0407782f7197633a458182db03ed1a263388cf7084235640b98d128d0f16842ce8ce90f2635a2338ccf703ca154c2d2810f00b617142bf86710cfa33cc6338cf1249e0cf434381671956347c1de84a5162621cc3c58b0b0e72191468246878afe18442e28553021e016c3cb87a90b5e37841148cdb207e38a233ec00519e919c600283d519e911de02085f900b613cc2758091087d0f56020806b077e11da0f2c00519ea0a5467d842100b60c7c1ea81e500b633641108c67077e40021eaccf307aa155c0878d010afe16c21eac10f00b61e5c7ae8cff1a7a31f401a915f07e6) (ReplayFast.packedGroup 6 0x106a3c9c5091fe916162c28792876b0ed44054585888e16123dac4ff0d111ea625f92048f4f13f490247939202112440547779042021445747598eb2202c22788e88eb3114c22687f88e7726e422393808e4b0d1c1a287251b720e2c39cc3991b4d1c961a383451de20fec78746c78a461d643c046bf897e050499846b3901e442444d4697a6661df233bc1330ced191e32388168d2b13f427d89048d13148c343cf59223119f60c2850b1e8519c61a2834b0a0e121a323c08510d1167627f84fb1059129e19b8e50839307244958329094d079e2e984188393201c49181e7112e152429d8025003a005401185ef125607242ef88f9019e02d46ef41c9839220d4285892303ce225c29d854906920d142f7892b0832177c0e488350b3a065c70d41e7900e129c15581c9106a0614491853b004a00542a6892f125606c442f92a5115209247bc87cf219e23f4064826b000a079c19192e9055116763238121068a194c403859d068e009400e81b110be19c426684c911ca243c0ab8081028235f41c58d7a8ce30484329801d002a4b922cec59d106a005400e8671011e048426686528cef0d141a5850926a519c632388070242194c0c28121068e009400e8349068a0d2c28484cd0992121c472867701024e946d184f702c6360428f81568ca70d141a5931c8c8f072441a45918c8242fa2c6c1cf05a1158e7ac8528834b03540d24561867242da296c4490a4d137606a810688ef3e642904469846a079a218c7ef21a6204a1fac08510850f5648590c7113d0ede476808510510ed643280dd11590e5e1cb89010bca22621cbc5dd0bbe223a14ac2951d7d0d6e3f58085101d0726042892a810f00541c2801d011e0e142a1853b068e0d1404383b50392170a182d3010fad07261a28347010e0ed43368673072e08541ad83d5005e0e3478c8f170ac218740e48e9f04620edc73e41c9868e324c16c816d0e0a38843928305004a00541a2834b03910f561a28347010e0ed43368673072e0d6c69287bf004a007400a834b1de63c2c78483d51cee10c474d858d02da122c24a8e1f1c92056c7c681c887ab0d6c1a28347010e0ed43368f0b0ce63c2430e83d5072f0d6c0438347068a3bb41c68ee686b70d141a38087076a0e142a485430a760e5c1d185c31b3a19b43398efb1df20fd432385ed06b63bda1fac61d042a0e8c1cb8347068a12f42c68e97046239d41eac02d0ac60ede72a82b724c90ed67828397075a0e8c77a41c988fe142409b4087868e0d1404381c9269619cc6dd41c9868e021c0e48389074219cc6d9435b8a92150c29d854d240223f42ee892a810f07242a485430a760d1c2a6835b010e0e2425e92010c8e23f42f6892b0bba36d2043c647070a1164043435b8a760ed41a28347269636ec2a4834b0c8e11fc26e85ed1b7a0d6c19043b58392152429d834707120ed432385ed064236d21dac34703920e241d08db3068a0d2c23f84dd06b719b4257432191ee244c2ee891683930d146d483471b4a0e546d5866d1b5a123c2618347069611a44874087868e0d140438da91b620e1c6db4087868e0d140438393073e3bca043c347068a3bf41c68f0c810b07241a38345076e02141ad84bb06420ed4043839b074e3bd411a82331dc61f7474b86730cda3be477d82b705b20f5422683f487ab22fc7c688d8810f0c841a38345042a3bc41d08f0f046a3bac72e8347068a3bc41d08f0f0ce619b47888f13056e187404343b583920c841a28215071e0e241ca8eff04663b9474c80630ce619b47808f030c3a3f1416c87050eea4e6a190c321068e0d1423b435b83920d1c1ea835b073e0e1c1ce83b50cfa14b21dac3d503920d6c1c3839f070a0d1c00e8015011e36c21adc3d5076e02141ad83b487f70e946cd43b5876e0cbc2a485430a7615341da83fb0dd21f6433843fb876e0ed4197859086b708541a285290efa1b8479483fb0bf645f43c4914b006202a42b085d308360d6c39d86b3006639748f888b5039e223c8dd87fc87ab0edc0e48385068e0d141ea8efd1de2102c6d383990cf23bfa1eac1c9070a0d1c1a283d50ca63bd41d5840b1b49194e1a3834507aa19e477943d583920e441c98385068a0f542058daa87ab072433c8393068a19f46d4408583920e1400e801501260edc0e48347068a02141ea847788ee36941c78da688ef0e6c1c48dae87ab0d1c1a284771b6e369c6d7838b07a911de1a38477070e0e746d8852d8cf236ca23bc347068a36a46d283910cf236aa042c3b703920d1c1a2852d010a1df41908529073e0e4c1d58ef30cf23bd2190c3a3064102160e483450dc23ca423b917d229602a42e9841b010a21e2296c1c9010a21fa23bc1c9068e0d142bb83fb06423bc41cc8efd07ab19e46dc43b7876e14b41db865310fe11040e4850707aa1b4c403808308ee02a4086447788ee19d41a483450696141c24384190242174c209c4130bf519f61c2840a8ca70edc32984a70bf61ba43ec87890c620cbc0c685490a8614ec012801d002a15341a2834b00460aac09b84870a0e23e4338d0cf2401194e1db86530c82049c45c4653824215242a1853b004a007400a854d068a0d2c01184870a0e23e409388b905a2073c9018629a6ce46921dbc441068a18a4329877d0dc23ca42fd917d0f12452c09080a90c620eda329c5290976))) (q (q (ReplayFast.packedGroup 6 0x542b99142804b00447fc4023853a3fda010c4530a5100762ab8220802b005400e81b106b5007600a835b003a00543f7880b007607243df844110260cec40784fd230e4e543f9401d839200543fe84fb0b0a1fbc01d801d0046008407d9187102500860e480150ffa13ec2c2880b0076057c7b287f3066e4e54409401583e6021401d815f002a3d940d9850b01921efc2138396802b07cc042815f0a92150c29d8347004a007400a83490a9a008421f8d790872146c220845702ae023c0f38865076a244c4748141010235b20f3c1c903ce21b445883c71279079e0e481e7109a228c1a2c33b231612fc88041e783921fe401d8349068a158c84e80c903cd07ce04281b3010a07242c287f902be15242a1853b068e0d242a6818507ea008421c8e910d2a1164293877b0efa3c9c7918f2903e6159433b852c8acb0ca43478631099a1e4a296c1c90a5a22fa1fac03b02be15242a1853b004a007400a854d04923d442f687eb04da0c8c39e92e723060aa2042c3f5010a06c441d4085810a24ca1fac56503620fd22b2c03b02be3d9a1fac1c908a64dd41fa81f50eed158e0e487f908a6158c40b886d09fe07d22b1c1c9066e03740d48f270ef6114c293928909fe210a2aec07f021514b645088c7093f1444860428988a607d619c9394810f1444296403b8076021c22081c903ea021440e883b2722144442141f586b6057c1a38349107e226c27f82890f66143487b403b893e061401d85091e86005401180cf0362475404381c90d2a143422081f50a36149c3bd877d1e4e3ca4995855d0d220ca4196888a8abb24f448b84ed8676462a24fc5090a9214ec1a483450bde10640cb86710cea194a221c4fd26ed10c6040810c884b39846cb82231d55102e942877c86ef3cb41bb821724990f5619c87e6851313fc04291030d65089e27e9344810f0a242a4853b0be2021c0fa8eca810f16140e4403b82be0d1c21a803b010e07241ea844108ae2234476822711e50f562a4853b0bde07d467f42278a224e44474403b8cf2152429d85ef084a0f54271834706920d1420c8cff08160fcc1a28cf3068e33ec67a855d000a057c00e8583198a340401d86111c1e0854113915518cd10962a4853b0bea00141a3834503ea35046698d2d0cf219d46af8d111ace0adc2b243d98d6a1a421eac15f269d0f2e1c883ab1b490ede9b98e5c872f44bc7a1831f000a09aa1bbce8904363aaa1abc5110d310d2e19a8f9a8643158c88c428b838e372a0fac3971266226c2f0890483e721a43e1880e833717b48f1415f82be150c2a4860f03361f040f9886512720f6425d85f926f207220afc1f502be066c144c5490a760d241a287b90bde4cfa0fac19b03e6057c3df883b039224cc1e5875883e707cc0af85430a92183c0cd87c107b212ec2fc8349068a072422981f507ea4cfc2e9937d0a5107d6229851105124de41a283490a161054054933f0ba61efc0fa884b0f5e1c3c3d8830d060e097a144c5290ef63c8c869864683eb0d241a2933f0ba618620f9c5f907b215242a1860f03361f0440987ef0676072421887e50de61d6c25d852923161d64265880282bf0f6433c81c90b0a057a0e5c33b216d057e0af85490a86183c0cd827507b20d1c337828903963a8478f8f0f1dde163c0318fc105b219a43a341cb84ea0d1c1a281cb03ea3bc47898eeb1d3a155c16c821f27323ee40f942898a86152430781c90d2a14ec2f6819b0f820f6425d85f9068e009400e8015069215341458289086e0d5c276850d0a420f5413683230e7a073c99382a883eb3a2c13a8f3d043e3a9a0afc1c906960edc0cd83d90cde19d42e5819b068e3af41a283470336346c3928385003a0054362838b1e3e3bbc78e861d0126152429d85ed03363c6c2a1860f0f8209d41ec8347004a00741a4821503ea3a8414581fb0f8a127c190815f092a392a0fac58b004a007403181f505b21c1438387750e8a19541bb848b02ae392a1dbc67907b10d2e22684431201064609080a90321066e21283d90fba066c1c284590cfa072422084bb068e0d241a585290ef60fd487c8647030e1ef20cdc7dd084a066c22c867d076d066e3ee85490a86109430783d90bf2115c0e484410976152429d85290ef61df47918f290bda16740c281b11e860f540cd8f488b3b0fd42ce85110d3e20ec416883f060e433a403c5dd0c311f7621283d90bf20d1c1a286790fba102e1c2840b10411f760e48679100e11643ee83b6900f001422083d108ae493c12088070b3a206a403c5490a7617b4403482199624e921ecc82107b2021c42a885908ae20a242cc85507b2021c042845711d9215641083d9039217e442a859d810a167422083f5120a14447cd8527060e203c8e5877c90ab20840e4859d07b211042fc883b105a210c2888f9b060e4e8441f48358656448a1fac3f5127920861ec8185084a46b40e483d9084a17e404385490fba14ec2f68441100f1a540d887eb07aa149c3fcc5110a2621b21eac77b0efa3c8c794932b21a60f5449e47eb800a0c7c13647dd8882115c33e88e911da23cc18f80050a224e4444680c904d51f0e48b91cd115d1efe1a483450a16032420a43d98bf215242a1860f03921f0404383d911e61d6442a833b0f7d1f061a383490a3e03e421b47bf9f3613f447647b98a9214ec1a28dc10bde) (ReplayFast.packedGroup 6 0xb618d87cb094616849b182fb1ebe03bc03b802c806f1f1c243402da6c6464c2d2800509c609043e3808f007a14b2014c02900be00b408185a5042a493c0349060806703a417d820a8053017c01681bf005240542ba81030b4a19ec02f802d037e00a480a8575000a0c6c16585710f9633e402b84eb09e21e2c0198bd517ae197c7af919323c62a7c5a191a10f9e431c1b38bcc80671e2c0df90150aea01dc2a1804d006600dc65e82b7195900de0b58169011e31a2019c0050a9a331a014c01519f2017c02b802d037e040c2d280050d0a13cc34184eb09c613c40198cc90b0600dc0e681e50b3e153c31285510a863fac02687951f5600a41ba8ca700a2017410982f5022a32149068f6e83cb0014663867b08fa05c464841cd805a33e401984f109e6001427584e3199200dc081805f00ae169418d81cd0c8612bc5e78ed30cf5073600a802d19f200cc27884f3000a13ac2718cc9006e040c02b81bf0d0a1a0c66b859f0a9e15441b74037800a122c247849119ae42a46534033802a040c016805f00ae06fc00286850d0613ac18d84f10ab200cc2ba847d0a9e0b242be859f0b6212bc3cb86f903ca2bdc5eb8bcf039a080c01b8bc30c9e32920f2c0150206156401680570d061a140df805f006615d42a7847d0b3e33e40f281f3091e0dba0f9cd09056a326a0f2c3b51a2d00ce00a8103005a017c0df85a50d0a1a0c01985710a9e167c33d4033820615640168cf900ae16940198d111a82359c2c18feb056e1e5c3ca86f91f5619ec0e68029000232e41ba848b215100ce002831b0596040c2ac802d19f2017c02b81e507ea150c2c18feb009a1e5c3ca86f91f5600cc01481f318fe32b410dc11520e507ce15b8173197a07cc63c41e5800a0c6c165805703ca1fac5a141e580ae2f542ef8bd280bf33e402b802d0206017c0ea855903ca341c68e82250b063fac3cb87950df23eac7cf802902e632646578c6b007e07ce039808e83cb33c411284b70ab207946a283710f2e45043338d4683cb08942ac81f31fd507560028cc480bf00146628cf10206089402b802d037e169402f85a103aa19ec3c5816b1979075600a86850c71017e31884b70cf61e2c0b58cae80af040c6518103005a33e41ca8cf5074e0eb402b8cf700ee108482d8c7680af06fc80a857100ee0eb402b905b18e9015e1d383ad18ce33dc2bf806905d6085465487970f46154c2e9845907e63454822853a805b040c2d28005063e0c6c0ec81d5047a07941ad805f043600b41718c6318e231e41d08c6b0aea11f402b87410592317c63a8c5d04e20b5a171c005063e13cc27584e3063613c41d683a5199a356c693857508fa015c3a082c9193a355c1388c8105af0ad412b8adc843734341d68c6880bf31941d68ce2805b001418d86310596169411e81d9005a318c63882b7072a0e5c636878b05ee318416b8af4805b001418d8631059607641d68399199a34ec01685451caa0b8c37b878b0e02017c65a41e58206169400281d5047a076418d81e50206169400281d5047a0764589831b0cce0be458183350c62086c587421f8bbe33fa10dcb131622040c58684fd0436016c7d88ae10ba61faa10dc5110f9e1f5c791875b0d3e185429341e783ce086c66341e7800a089410f8cc083ab040c2d280050636076411c81e70ac60754240866703cb0b2c2a48af683ab010c18d81e705ee00142d2823903b213ac27881d50cce07947ff84b083cb001418d82cb0086088417b85a504720764342868309c613c4332853506d617bc24181e5081a14ec2a48adc83cb13cc27181e5082d07562d2867b09e213ac2598043044216940028685063611f40ea82c9068e3ffc5fe85650a7610341a4456595be2b9c5718add0c9e0ed22b1c10303ce00142d2823903b233743338ca309032c4c18d82f7160613ac27884b3190e2c2a0f3c0050b4a08e427184f1271a079c240454d82d6329a10dc2250436336a2a2cd0d056e356a1facd45056e3422171c31b05f2343467182e31ab90e5e63d800518c631a418d8c6505f20b8e10b9134820733ec17186790ce6138c27893370d061a141fa81030a8a170a081c0150d061a141fa866d072e19cc27584f125aa153c25785950a92040c6fc8af887eb005499a83f48a9300146788cc5056e340a2a1c0050a86331c66a82b91921150e3e882b70576325a29dc005198a31f412b8cfe85c7005467d86850d06138c27882e30cf214ec0df85950466153c9c6856b090114ee1718679063614ec33682f88a7719b403384eb09e23e9c008801302b612bc96a85bd01290b8e33c82e2884f1654119928a85c70b8c032808f007e010c90442e389d606bc17184e3084e14b60cf81b2884f00fc047801b0d0a1a0c04a801507eb16e482c4397800a0c6c33982ca85c713ac278803d21460254047801b00d6019c03281af072e12c433682e3032e06ca171c00505c60fd46568ca7056a323a1fac00519e205ac64e82b519990ed60028cd7056a3292171c00506360b2417b83b51a2e343466d8cad09260b8c5e243b5876a058c0b58c9c876b323c0b88cb4872f0054342831b09e23ff21adce8707560eb46a4434999f633dc1c88cf4868f138c27885b48443001418f826b206a1faa0f9d0990f2d079e02190068393010c7d3415f802a09bc136809f1ef502160e3825c8077)) (q (ReplayFast.packedGroup 6 0x1e1248555000e485401bd12f0645001e2aa8249032e001c13682c1225a0c8a003c0450aaa489c12482270b8e44bc8f68007082215c48078102800f15548978f37058a3ce412491ed1e960114913822704d2065c12982ab04ea084420784590a9a03348078385255602641a3860d1eee08542df91ab0aa237d40d9867b0342199424581b5021e01747408e7f1bde00dc0758001000e40bc29886ae806f1b2436687b70f3a00da02ec36f1be2017423680ea836b10941b78e791c0e06d402e85a30ded109677c8ef51cea06d437d86f90ac908462aa912f1e72065c12485630a6a17ac807828d0422158c2b38425235609242f5900f051a07f4022808f07ae15548978f39244e065c0d98e7b232515963dd8797006d109612485630bd6403c14685670a6a15548978f39032e08448d581fd099a1f1a108c54d042107be2128565044a07ba2b2cd83045308a472b45638aaa44bc79b8f4b008a0a822aac31b000a498a2a9c29102520b5a2a7c23906ee21ba081c1030519153600b800d0199151628d837922cd13e689f85fa8947144c27f84c30d110d4625e834f889e14a2141c4f9087204e42fc813481af06c45588185181e26b4289854516ae0a0c5cb8c1706760d3c251877b1e4e3de48c5831f1812035c1a8434f88920d3c6004545982e26b460781b11562305427e8545097e130c60490f517f1151619d90b721f617e406a80dd1eca2e5a29dc6d702150d3e1f4833b0a2611042278bf9069e06a48c580d51812146c1bc85f6869f144c79386f30ef61f9486985f9258230241a7852d897e1492141c513066e3cc406e9229048a30043788f270e2e1dec14184a30bf211042278bf907d24b04604834f097e43ea25bc0c90f3d128e1a78526890f11940a484b28903007c00c839688fb12fc64144158a2648a21a8d16d18010d3e27e8c1482770de498f403b84920a347a4803b04d5036612480bd01e2434206bc51109f626b422485270efa1d5c3bd8f231e4e0fcc34088d711aa11f455881810676069c46990d32332035c06c8415027204ec06a85f90c86161c5ab90791d2202d41bc83e317f21d441ff840306a20d3c31085d90d5911f628884fb0892149c3be86e108fa06c451c447d9bfa3052234c6e11e523cd221ac483228e11fa1dcc3b90cf5105646991e920ae434a206c5f91ec90fd63708f290bf63d04347426584ca0c8a1eccfef1eb50ed61c884550eba41d200ac09f008a0052105c53f053a150429a820a875b45d41838f6086bf0d7c0628414802b005479042a1802a0a821cbc015242d0dd600a91e486e30054921435b802a18e21acc0152595047e00a811e869300547f14347802a233a18ec0151fb5083600a820c85d7005483842e3802a484a16bc01524190b2600a835884e3005418e423d802a4972113c0152141088600a9142841700548da41ff802a46c20f9c0152229079600a8f688137005404d41d9802a3ff20e6c0151f8d040e00a8fbc80ef00542a74027802a009a004c0090c6d017e021806b07760e0c8b6836a806f15546f38dd4806716042aa85ac805b01042344029805219bc0198103005a16940028239006e025463383ab19ed00de002802d02061694019805f047200dc04a8c650732108c66f40378052001401681030b4a00cc02f823906360be404a8077006e31a41cc84231a1101de002802d0206169411c8095006631ec1cc84231a8d00de00285a50472076416c8675006d017e0198103005a00a43378675063e0a3400285a504720c6c16582f903b200dc02f8cdb198233ac15b8afd15f6113403b405f99e20b646824037800a0c6c165854915e900ce01681030b4a001411c8103005a07645868103005a07645898b11005212ec18d84fd0a2214943bd8f230066190c17c8b03209e13245854033820600b40ec8b130a2200a425d8b1109fa14943bd8f2300660c7c700869925ae2bb2019c103005a07642d28005006e08f45898b11005212ec18f803304d62b8429d832d0ba62c3402bc4fd0a220f62019c033020600b40ec85a5000a00dc11e8b13162200a425d819700ae2c344f9922d09fa14447d94057808a39aa019c1030b4a00b40028037047a0764014831b006500de081802d03b200a42d280050636019411c905f00670b240e68af6805b040c2d2800500ae0904019813900be493c5888029097600b406a8b0d09fa09840d58a6a805b040c2d2800500ae090401b80332432166c014802d0e1100ce08185a5000a015c1208037005200b434284f309d60c6c019806f1f9e10fa0e6c6750a8503be0d592b080bf017c02bc0290cea01a427184f100ad017e01b8103005200b42d28005249e09047db8821000a0c6c33a82cb00be01de5748afd15fe2c0457d833909fa4e5202fc4750a8500de01b8029020600b402f80950bf200a4002831b0cea0b2c25d81030b4a493c03b8af715fe2c0457d8fb71042144427e852504423e6c3be8afd15ba3ca434940778cea152202fc1030b4a13c42718029005a19d418f829100de015c92780d5006e001418d82cb097610d422080f900be150c23a8cb116222c4c5868a6b067645d202fcaff160229a41138afa80af1f1c0478043090d00de00a86830d0a06fc0ff854f02061694002824103fa00a433a84e309e2015c2b8803680af040c2d28005048200a433a905b0af5) (ReplayFast.packedGroup 6 0xc3c3bd8781216e4614791874b0bf2190c1d788270932207c8608838893320bc0c088150a3a0cf419f869501f2139c2578d19078a10e21dcc5130771125e27e850111f50ee60c08341068619fc27e874d0efa14f2188c6890a1e0c4409c81430932209441e867f09fa210424b86431bae0ee41948822892f143c1a1833f092e1b3435b830f21c10ee627e852509fa19fc19e8343067e0d043bd877d0f021d44794874b0d1e18c41dc8827075e1fa21dcc33d067e133469b83b91a45126634484990621168e39287bc8933050c0a081390a1e0cf41a081b10e0a2144284867123aa067c42781210b46215c27d84490932149405a877d0d8e21243ab809b04964a4c1fe45a38a1219c40cf812123aa213c19e833f0b4614a43c086c70e96026c1d783eb2392214a2d1c441089e168c42946718a1e02a424c8857017e0314338845310c519c61a1833f0a5219c43bd88470ec6125c32182fb05fa0a8c100801a8d8f0d0c19f877b0efe1d8c36e84970cee190c877884689330cf41a084fb08921b1a188c6890dea0c4419f83430a1e126435b877f0a4a13f4381472588c207ca37ac33f0686143c24c86b70efe1494364c4fd10790c4619f83430a1e12643b586f50302069c18886c909fa249c49d468990661a24496470982720832344c51503621a2442e470583621fb2381c1b110cd1b1e36383fe85d307b417446cd86860cfc36647018362216a2d9c33d068216ca37dc5fb0a0a37da2ecc3290bb11b261a1833f0d911be632f86528def02046db46cd8c4a1e122ecc33d0682112c2ee872f219d0dee1ae85d90c620b7427785d306f63cea364c6250eca1262362c6310d221ad62e982dc858b20bc16288f48d6706041a1834109b61bd40d346afa0964b02356d2c310551a561bc882e8d2717748a546898d121dac37a84ec8d130d0c19f8141093119f628e90ac8cef01fc181817c8ce314a436b910a8cd315d47ac857c810f14040434665a0f6362c173401380aa14240c283790025194e02a851b0a120614264845d095e3d6c009c381005237341f683ef002518961a083430e9917de1978f608bb3141c912878902421f5c6df90768b93465c87481fb062e190c964828e8aeb13ec043409981322f4210ec1711ae1086610e8da1043239ba10ec217043a361a111ce5304463a52212c7ad0f5e3c8c794922a86b7114c88243598b8e380a1a4c56f0b92009a009c0130bed0d1e00985d881db004c0764015802600520edc01303b5082e009820a82bf004c0af431d80260d6a175c01306b10b8e009834885af004c1a3423d80260c72106c013041907fe00982ea83e7004c17141e580260b5a0ecc013047906fe00981fe837b004c0f9409b8026079203bc013013500de00981d8804f004c03b401b804e004e0de8215037e004c00d8037011a37e20e1c16502e238da0b7c16502de35da0dec4250379070619c8f32837b06f40e181c104da174c2ba88830ca602a413b81b1103115d64228883038206f40e18653015209b42e9857504ee20622bac1c30382221c32980a9019221ec3f888770c4a112404385750ef63de44384653838206f413581c28c8f144431046398a261882312c4fd23d5188622993908bef0d6c2ec45f588ba1324808937f0961015622e84c90a360dfc02a45f183fa03dc14945d98a120794797415d82ba3dd2041c5a901060eca079d1c50ba63d82076c0f301da009c1ac930e8b9708fc02082388b7f0bbc19144f78546436a204c659054a0bea203c45d22390dae1b58409080e13da008c011001a056a2aac55522310996002826486bf142c1af43fb873a0fea26cc2ff1fa1121e01f8e128903147424343138022120210dc0450435095e06b8a38805b15b4016425584ae0952185c30b062504a634084d8823f04a408f431d8a360c722dac567260516b619691ae8ad3159c2b4407981ea01e2138c31f04e1168e1ae8e828b3f11742cec4c70275162e87a821e8b0b0e0c21c457d864e45ca1ecc37907b115ee2f0901c89ef119c27b4575882a03747a345658c0204d227cc12709f114ce31a86330a65158e27e86be8aab1b843be847c8aa3190c7ad454f8a26134a2a5c27b1cc914f627e85248a63144434f44a98162063a10fc02922d9058e0b18e0c83cf0cb49d041dd865a177c2268f60838712a401b854b0a7a17bc0ee81e7256a070c441821f110107762a5853d0bde19cc298854903ba33fa298c549111112a62aa803683cf06fc0de81e719f5070e0df81bd0a9d00de0e081c3006d11b62549040884b06fc009801b037a1c0c95a441180521ef21b8c33524f649ba1b7d16d07d200a4162c1f1032e3cea150c64f05cd09a631882be8443170433d42119f4e0bf20eec8c10bbe22ea0edc2490522061419182a3054a00ec05e80c3004d040e05a80b3141d01769cf897d130617744c24007a25e15541248f4b1e6e01740038102836b13f452f410f821e35fc723816d1c15043e0878d7502ce3872087c16302c2367a003c00700ba09a4168824923da15bc2aa810f036a489c11380c3268106d613482d10ade3d2c91385c722c617b416b80c90365043e14882210519040e13681dd008e0a8202ec5551e723cdc1248f4504d6076c02e837101e24aaa066c10b0dae149a04cc105136d0176124826b0aaa3d242b991ed1e960d1c7b2806f1ea1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26444e789cb21aa1f9437988d301be03843ef8f290dc2180409a82f704a60cec3ff8111129a06544cf8329219e14244df80c9139213f47cd82850d2106563ff82f704a6272c4e783431322180409a90d50fbe1b8479487e50de6234c07080df0222253409c87e30e2e0cec8df89bf219e0c2413f81eb1c0a0d7a088c0fd065e14142fd8195219e044401886a285ef0d0c4c8897f048a273c19d81811396435430087df0fc604d438b813904fe07ac1af8991139e25fc3408e05133e4c1414b82f686bf04fc4d4434393920d0c4cf89cd06520afc4e78519067613f44e593a1137e0fa41d8897f0bbe016c9c880570f9e110422684bb1e4e3c8c4da88d30d3e0d7c06a85f90c7610e4073837d00360ee609581f0876309248e28f790ba622421a1c9c9139e27344e5800712fe016c3e78f291e4e04cc93789a886831a5c8cf42bf834206ca099c6ed0fbe4664940892681fb0ec409980fd07f20afc25d84bf09862464478845d0682242496683e103e10d061d883f9080e204215fc13301fa13fc1a1834107f219fc0bf847b057e0ec443583b9030e2044203890922da00a426dc4c70933115c1bd440781fa04cc27f84490b650fe61d8893a857f04cc28983b101fa13fc0bf8343068224ec33f832f057e136c3a786250a7a048437487d70efa12ec0ca87890d22149c05483f90c62174c22090bb12110ffe25d833c876304cc07e84ff06860d04340817f0a2211ec26183b10dd241ec889877d08fa12ec1ff833b066a101c07e813309fe0ec43748307032a02a40c981210a220d0c1a091130efa149c220868102fe11ec25d874f0fae47ec24c859111860fe4459449981fa04cc27f83b10dd20c1c0ca83350a220d0c1a091130efa149c0bf86810e9e1f5c46d83f91199101e46f8853080e23221ffc13301fa13fc1a183410d0205fc288847b0986444c3be85270e9e1f5c3ef869f07fe239c309914b11d50ffe1ff8343068204cc07e91130fbe144434f84ff0d0205fc1d886e920f61df423e85270e9e1f5c24c86132296245407e813309fe05fc1a1834122261df4340851108f6149c22084bb0fbe0c4224cc911117a23fc24bc64125990ffe099851101fa13fc1a1834122261df4293919f0d0205fc23d84c308fa110425d87df12220c4447343b98266143c2888918876303f409984ff02fe0d0c1a086810a22136a1d7c65b0cae009a15fc0fd02fe0d0c1a086fa826703f440281330a0a24a2099c341068624b434080fd02fe0afc3a886df01fa0414099433f866a199215fc92d0a32217428a890d01fa041445b907b0dc61c7c093832708ba061c264911d1252234417f8299057e18c419f88fb22da4b34014436f9b8e0baa0b0c3e9239104ce83d88b682630de41f48457257d03f60b080fd10ba06c441940fd8262058449488330a120614402810506de03f41ff890c81fb05840988805020a24b419d892906de0fa445b832901fa13048c588e30dda46e422b91dd1e5248c2098c1611066065c0b08833026622dc098812b125206c4402885d06de248449692a5114e0fa40ff81a301360ebc46892cf040a21f47da8895200a4e121d7c13f028a04d448685f921d50dbe24b88fb067f22dc2ec8920837b14740de81ae85cf115c8ee401588ba15141f481f1002a3cea0b0c16110820b9c0b087e885cf058428880fd097e20bc22e84c3104e12ec19f88150a3a447441283350d2a3d6c856864302721a743f087e50e461d6c173857510461904356433f82c203f425f882f098643d4413433d89d246a2188c3790d3e1a742fc86430d5d0c3e05f80c5003505860b0893b02c203f4381830f097e2452187c4bb058b117432980131fe64c7a0b0c16109ce144c33f84fd03020d041a187510ef6149c4088453126d05860d880fd097e03f40b0851109fa19fc25d833d06860cfc1a0885b03020cec3a8874d0e921dec3ef86ed0a4e1a7c46984410bf203540738801075e021c46f88f507d20b120b0c0fd0976130c28884fd0cfe0d0c1a081610a4e1dec3a8818108ba0c4428884fd0a4e1dec7918341068619fc3a8830f0aa21a72188c1b110a505860c2816108820c4447f844910110c4622e818506dd058619e833f088e114c3fd87f722da0d741bc8d1c820309140e040fd862212641dc80fd0202058427e85110d020d0c1a0853d08f60c3c8c2864309fa14943c0874b067a0cfc38281b1075e214c22e868882c31a0427e867082030c4448a8499077203f40c281b110ce04042c5890282030ee40c080fd0a221a041a1834109f61d443bd85230892203207ec3b909320c4448680fd24da22dc17f86f911a103f608081b110ba0cec28c8681030a142407e88d1027e1adc35940fd820220140d8885d067614640c0868106860d0407e86c70ea2189435987490dda04e40b091e9114e4b3c28d887d0762476c47143b1867a0cfc1d885a912411b1e28481850d6f1b1c1ffd21b043d03f640281b110ba061435b86c701f904060d8885d030a0484364880501fb060434085190c4a1bb4469834106861d4436c817d0eaa0cf435b80fd02020ffc47d46c9830a1adc363c49712511ade2648d0d22d91a262638f5a8ce314f438043b9893224ec27383b9125914f61a183410302144c23d44e7836221aa24cc8330d921fa441988410a221a04188833d06860cfc1a0847b0a4a) (ReplayFast.packedGroup 6 0x6a061c0bd01850b1626482c48b63190c32945ad839a0c8a2d4c26b04e6159c805458b8c864a522c3c15b04190a3615181fe8223044414640c38186006a075c0eb0bfa1b3c2d843b988c20ee212fc0b50bc2097a2a9c07f060605ea2a8c55b0759021e6fe8f59010d14f629c90908a67174c9224425884a18621d6c3ad207113a639884e79fda1e321bec71b06f912de27e85270ed2431a24cc6e10dcd117e22791048887144c35e8414880f17742ef8b6087f3156c31b87bb06bd0f1e3418f92875b1e941d640fd81fa14ca0dbc0fd036d002e07e800a876303f435843ad81fa1d4a1bec0fd0ee50d7e07e8770861703f435242dd84960baa152c4670f790a5e04092a0850b09142d6425981024c22116c081252107f626682dc825303240b040d983fa312406c80df189604a4623822d030e141419791b7020a2dac5f1824920f61ba43ec86910ba63d243f5826d008e0c8c0e2829725e60c0c17f8b1d180e03b47d4422d83622942094c1fd189203645d781b10cfe037c528817f0a0a0cbc0828be320f61b7c37486bb1e461f646238601236e470c860914b16d630cc28685d306723c8c34d86430e26061c3f587bd08c204a4603830b062a090c136826f008e0304175820c82530b4c094845f242107f611681fd01b2037c0d882a504b2001c1248187050a295c5148511065203e48c98f6104fe174c3f58322850b1f6c3be83ac84b3096427e8b6d140e2dc422991c30a220eb45b085f70efa174c3708f29223245f42fd8789168e02a409086310b2222941668b5306d20c5c14f834b0bf2154a116c1fd01b2037c11681b105090ac619493a0850b0a14152c44108a611242278a53186a3084266837a850b13f41428a5717d21a1c1d642858a22149c3be86e1054a07d414242a597ca44645294285943244645c24259854a144452b91b7189d06ee07e8f2306720914393869f0d3a09640dd86230c0a0ac48eb422d89fa08b422084530892113c6278c35184214440d8828514a508b60d884fd06be0df41d6877b0efa1e0479186e11e524294385917d0bf61e248a5829d0152048431885d3059e46cc0e283c707622ed45778b9300fe0d2c180861104590ec624f8b23076230321e3cbb118122c7c1d8c30103da437a1d6c4fd0a4e14a428884bb0986313c61291c3093230e21bec4fd06fa0a948db8511189d0df65b88b3703ea2db21afc4fd1432295c19c939514a507f606f80d918a231341af8bb3036231342298c510a2207f452a84ff0a4e1df43709119000e2f9a1afc45306724e5427f81b114a90d0e362868e85ef03f4196833b09fa149c7cd877b0efa3c8c794919926ee1a4430e85870ab6175c30442a58c42294c882921f22ee18a48838441089e18c42e98c3509760b7461041fd94aa31341ad8b6e81e71f6c3be40e181923d2206cc0e101b2312a070c0d9225e06cc06f80e118a22b3c28984fd189e114c310852716e21dec3c082491e4e1b542698c0d01e62c8c03f810b021a03540548f651e9209ac01d82a504c903ce12484530a263ea400380d517d20eb419485dd01e630e2070c0d901be31445678bb5078e313a06cc1b301be038417b8c49020a2b245f18329188e4a945d780d904923de479287cf219e30cc8ce91f50192471404d826b03fa42ca17bc0e10366037c17b824906860d7c7bc877b07610d7e124851115960ec4229877d1e520d7c194800715450d7e86780f3157d0d0e1248acd189a3de4229877b0aea14a461b84c301920fa48e48c2285ef0bdc27e835f07621dec793834306fa0ec627e8511010e149c2208453089e30d425b8c2086fb14443bd877d1e4e3fdc79491e9062e0a745d88b8508a60ca407990cf17490d7e549828915950d0e8f4926f1725038606f80e1020a2b245f18c47254a2ebc1af92cf06850d7e5f18b6b163a01fc8fc4343980e056426b833185fe38da070c0df0a2206cc1af833109fa0d0c1be862101c20ec4604891f05fe48143bd8be5098615d461091bd18690ec69678b1f060646445f240e181be144431080e11812056495d40e1865a037c288862109fa4b3c58f924b00fe1dec3e78d8f0aea149c29284430d2202540708c3486fb14445b684530a4e1dec793926f24962d4a1afc0df068614445668b6f189a114c1af837d02b2302c48f813f0ef638ec8cf8529186e130c22b8c2286fb4b3c590830323222f9a1afc0df159a114c1af8acd02b24aec605435f81be4b3c9258b211d4e1b4403f91a71b1e499c61b43438a220bdc27e833106760d0c310832d176243748f480dd186a1bb479390fb07d23ca43bd84c30d22149c61085d3088247721a1cb37254a2db2198ca810c422b2a17bcacd17664a94626427d8676060434091e901ba091469c864304f9038622084bb01c106566eb93651f19037e06f89c90a22273a06fc0df1391044608d819481bf044406f81b112c109fe08d8fb524ae0656039815a822309fc4bf894d139a0cbc4e789cb274226fc0888991032a001c4cf427f939a2534314827f137d0a161f482850efa149425d837a850b1b84794917d0662452a088c94d093e1f7c7918f2907d2452c2e9811084ff272c2ef939104ee110422680a90f3e26d20cac94d269a4464370877d0a4e149422084bb06f64d6a088c4fd0dbe1dec8be8527015211047c840e18c621ad206fc9cd0686)) (q (ReplayFast.packedGroup 6 0x73c2b640a183a2028437d8f73048214d42ecc03d0e7902860e88237014200f42de873c8147028c7ec826a8b773e5c9a343eda0120aa20edcfb5040a076a111c249044500ee1248f6507da06bc0a7803b255516de1028fb486cb11741b28f5a8b5b190c2fc83568b3b0f4c21783768b2f0ce434e4569958e481460244f7965627dc6fe8b1689e307447d24481814a0014985421fa25e11740d5859d043d11ae622857d17e9118e0a983d887e30c5c12682fb0cc2009a1f6c0c707d908c617e82fb046241b21f6c0c1019219f21efc3790f890f7697b85d9095d0f668c681b30186065c1bfc14b09ed0dd628d8439086e412c1f685970c1d0d963338482858311940e685d884473d2435e826c84330fc410c822284c71f348b7415da2961a4408ac3291459013e264804e8143074411c404f8c5e06cc02780f9009e14740d78fb5231a09240c380070bb205747b2859b0c5e02841bc85450c163d6c986871b004e4bdc10d81d309c60d94888404f809e01e631781b2809f18bc050851d00f204541bc80f5261a013c823842f011a09ac1398043007e093433583d708ae0b0439e404f86f2013c22b83df035619b48cd404f86f2061c11a931f2336137c278866d0ce20f74027826286b31e243458a4f0bba298203cc62f0366045403c80a10a8a146c0d7814f21b2414c815842f00861cf413982c18ade121203cc62f0366028408a862f0ad249a41bc851b261a061c0d7814900f20d64002837f0cda16ec2db8f5b0e060dd4160821c86ff00141bc851b07ba3e1c1f7846b043b386483e817304390d661bc851b261a15141b283dd0ce619b42dd85b70cd63d6c381835923010d961318fcd0ae20f62131c04906ca1cf208ac0a10c5e045411a82630cbe466a131c263011208d42e08725047244bc0e981cf02760dfc3814263846a170411f806f0e4a197c2404115814218bc2b484630112022c2d6822f1ee61c9429a853f04c6188c08a82088b5b02843178463011602242b485c1047200140e781d3225e06cc28e81af029218ac0e68e710cf515b621e8149055216b22b4d18d0365118e2e08213847e066e28d837908ba42b41098f5a814302840cd80290c5e4d041248fb5225e06cc38f85bf258d0ede6ca816b1aed08d60d581b28143118c0cd8095014218bc22c873b036606ac11a83b724d238a482a43b79d1e0edc336856d1c6212d211ac569046918fe2b683b68143118c050456989861bda11ac9f316122c4c0438b108143066c3178459012a1c7c0508673046a12ac2b49397047908d60d6821b00aa44ac24240a18c5e11640cd8095036614740d6854d0e3e44bc0148235054e0c8c31f867b256612b40de80a1086d18fe255863f22e200ac11e42a7862e092c99e4235a31a052428e821b00aa08d419192f70cc908d612681cd00920c74242419b8c5e08d49a0819a8077092434b803b19960744153801a8c4f09247a4857303ee17b20cdcfb504923ea47b28007005244bc0d9871f0646176428e92f702920aa431384af0a72151c33d842104663e5439b819a8e3f4a5c0d946ad847e01bc0d981ab0e3e1c9432f86ac8dff062437f4737835a031c39b423588c608d239bc0c10cfb06f40d9446380524dea11ac62f0cfa16f423182350e6e4c6c39ed00d04e51cde33e84630fea19cc31781b30a3a06bc9c584848967073c9078f44890306cc0d5931288c718bc22c867d0ce616f42dc87370cda1cec0d981ab0a3a1204259846303e6009c0e8824d0e7309ac807810e8e6f06b40d9854d0a3a46340d78f73046e073c0e88f83255119f6317867c8e5f151c154923c8e4b3d7c7e984b48cfb06cc22e911d0e4a06ac33e931300e23d7c947872f047d1c9628e81af029e1c9411f82390e5f074404747258a3a084c9ab84ae8e3f06ac0c380290482074433843f184323632176c3790996146c17640a7849a006c1f880a68e3715cc13783d986b217b2176c3d905da10e47f7865b0e0b446c30742ed89be0de409d8f5b0f8a197c176462fa4da18ba1d7d23d075d1a96579844314e115ce137857304d518be31784b88c5b08140a984888bb313c43168322814f006c06180a68af32a6c54c8a8b152e1a9454844b98a12132422e81850a36176432990690cce4c54241847f247a065c1d7857904e512c625c866f09611c0e231862d247a009a315c3af0c5648f22cace290cf2165490c90548e03052c0e685be8bfb19e433985b90e0248f42fe47018c5a12bc25983811ee11bee7af86790cda165499184b48d4f117426486a68deb111c0fa46e78d6607fa03ac45d095e01d480846d795862a441448ac68d9f27b420a8a208d9b298c24f8a1e8d931174264911c8d8f16f497f46c589924c4c312c4c90cb6189235ec0471f951ade1b183d68d6b0d8c1ee46b3831249e2311c6230182006a358c26f04e6012c0e646af80da3dba019c79b00651ab626f8dd28d4b144415846a38bd617a401346238c46006a33ec4c90cf91a6e92a873707b91a5e124826a8a7714ec29446758cea0b3234ac00525451a266dc83fb0e723bc2317c0c9030a18ba338c1f308ca10b498f466b8b6e16ec013437f86fe196c25a46658c4e19ea31bc5290dae0432317d16d02c200a2312c45d063a0ebc1b393828c470734665460989e219ac01445fd804e118c31745d988ba004c98f45b3a1a2) (ReplayFast.packedGroup 6 0x524053898f175200ac59a85110c422eaa053c0a709fa0524622933b03620b1499740a78292069c0538c43138e114c221838081c7114c182805a814f069c0a480e30986029c162843681c70ce485b80e3265a10de0d886d6834f00ac0a481a71886271c5b481c1949e46dc62241a7805610dc26180a705122d9452581a71881029e28882651386038c4d9824503ea070402a844101aa029a21bc3390a22149485b877d01c618043708b6521e6292a1c0c1b1158d06ee83d8b44834f0cb4288867f02fe43cc90f917701621b7c372855b0bae1c440dd414f970641ec50b414989f6052422084470892053c129873b13ae265425786290f9e1f5c4a88f270eb6069c108c1b112c906a60d88968834f144c19b81a9034e149406a8139086d053e0a48449088e00ac4c1414989f60e042588211016a087c5de85e1029e2e845e085750f021ae428d83790292186210fc4fb043d08461c0802b042112c61c0802b12ee2cec59e91c313fa2cfc28882b124da2cc21c0c4fb09620e0422184eb21ba316456d88350362298a275c02b16f62df454491c30362283a271ca85238627721c0c4b1005627644ed898707024e440d8936a897306c499444b1805613ec28881f50a4e1df479484af0886118c25884b5a1ba44140d88a5e89632de404381b1141512be4eb90c7130512964fe80871679084610889968933130c618446d8a521df4370846c890325ec20289ae88db4694202895288d3276c863898688cb2b6c8638a8888c72b5c8638a84886f12ec2e843ff8d260ac450843f189862a3a1f7c4c315790fb628984fb240a30645e582b104ad0f7e85289ec87bb2b6c55592e115b10456197811487b3481460c432186422e2a1d7c951234a260a0a4c5f90291040e0818955016e261a1c0c955130e20d44ec43758b2a1bea00ac4c70029020e228808286930614985433d89d61822150c33505410c7e01580d886330eec85542f180ca411a176c2491f510b06197846884ab19fc12a42a182860a82154c3870c0d0996015897c847b144c3ef86ed0efa4664869892711a6149432185f9027203541ff4231865e14bc3be421192ee263c1088998843f12dc86385e509aa40c2109c0810a75084628884b6829f130c12c84fb0da61b543ab8781219505263be91f70f0104ee5bd85dd16f903be621805b1889038e4e189c70c02263a03cc6790471012611c8cd1047d00ee4d787db128d00ae0158007005601e428d80f923261f347b3803b0c1a182c7da81b1030e117412484c9063a189c21a821b09c6121497b83dd00921f2433d40a19e52028205ec1cf2356038c11c8069072e02f425940e3807e49d47ea40a38c0242da050d0b10931013e27d86f4805700ac28d80550146132422e804f225e038c9a681b301420de42cf8f5b046a053c3368375088203bc2ce8e8e81df25c44b581f512e90286015804f012a00a40508e8f22da170c39d84590c7d038e264845d22a6142432984b900ee1892052c6010ac1028e90c85f4814325b44b8896b12ea11340fa40778d0a13d2037c96512b207d44b4402b805601dc037821f025206ca03bc02b0a8a01ba038c9d712ce43544ed406f80524dec015c14900e200ac0078077014201bc051912f000a0bc4380919a81434b4403280fb014644bc24081b280ef0524015802900ee01bc07d912f014a4c2c0d94077805601c403b80ef091101de01481490056003c038823f0cda0be417e831900ee08d4052930a805701c401580a10116022489783d901c608bc1358317063e1c0432f82fa81c702241ec808b01c6074c1bc813b0cc60be484682a30b6504ee28d8213004e093438d40e38b5208e2050c02b00e202841018201045e08cc09d84590a723f7c21c8e91208a09ac13983170692197c17d84a50cf5028622c802b00e202840e98041042608f407186630421084e33092ea81c700ac28d84590c1e171c2e6824d04de10dc1c09044814308e4336908d05fa118c135402b8056170405040a786f238b41ef40a1898e084a015c45900e202840538f950cda19e42d48463046200ac19e40a7805201c405082010406052412081d303a244bc38083f1078e0c8c01382a3014e06ca050c071046e08fc0e8866d05f2423417e82a308c6054c2d940718292028498c807100de3dfc16a8fd901463dcc8978f450a820aa4132407180e202840a48fbb00ca3f647a282d50b6a44bc16a93190e5e17b2038c237047e073c0e981490142146c007866d0cf244bc03884b5095e01b41604071a63201c41f682d481430fbc0508f5f01c608bc119928d00d2494429a82ed011640dc28d84391af23a4483c83d109e611b2176c0690277176404740a187de02840a48089011644bc17683d107a608e40e981cf05823d6c09d9315075d028628d845907de05240508fef112612c2050c3ef0702028404743df86f2146c92483df1fde1c121f7c3ef08ca132c0cd4465a5a20fbe0a484590a360fbc7af8e2d0f8a3fbc21c911b1f9d0fbe28d8237047e074c0e7866d225e17f20d5c9d9088e271a0a4c14907de197c93f8317054606ac8cd820d08b21cec0e884f10e710fb61f6826487df05240d581b10a3a03d405081f308ca12c41bc808f09921ab43369312829306c428e81af231a053c050867d0a3a06bc0a78149039a46340c383ef1d2200ac80c87eb04da))) (q (q (ReplayFast.packedGroup 6 0x35c0fa8a8c819b017406c806f089213ec28884bf0a4a1df479481c1030a033454b8a990af2177414e868b247a48ec31881bf0626375c7c6807302ad0336288805d01b212fc292877b1e46070419c82891c021a7c321919115ae14943c086d50efa3ca455383290d1e1a4431880cd0ba61a94110810904562ae2084c509033e09bc09586b104024232037c05d00de111c06c84fb03820842037c4fb0a22017406c84bf0a4a1df479481c10972017406c84fb038214440d884fb12ce259403782b1000e256a01dc03b058a12fc28884fb0a4a1df47948109089205744a090c712a505763708577234a2612084c2c509f6144425f85250ef63c8c827877d1e5200ec06881b3021205741058537043606f411184b714160f94158868b13fe18c48c981a3053a0dba111c3411419086e28884fb051212d450541bd8a2212942028a1e82bb13ec28884bf0a4a1dec791904f0efa1b8412c8503010e4414090859116b1042627d85250efa1b84240846d021225042cc8984822b03e413f919280770b1401d84470892275c0de895080770b1428884bf09f614843bd8f23209e1df40d98115043600ec0ae8a3b000e0f620aec51109f614843bd8f23209e1df404382570bba057210dc4fb0436088c0438c1503ea2e62111c25703ea284a10dc9ad03ea262a08ac511058a12fc27d85210ef63c8c3be81b3030e01741d781150492001c1e382a7021e174c0ae8a2f1ece03e48c982d70c4e3ed410d856f0a8616fa0aecf290a2213ec0ae8690821f001c12481870fd63d24111826d064615349718f6505da011c217827f026e10a408742a78dc214448b9815d860e1a7c2fc8f66822b0b141d78511097e13ec290877b1e4606cc190815d022a1b3452f415d830e0a7491d923d037e17b46eb814d028e1fac94e82a723b2073208ac511097e13ec290877d1e5204541ff8a1c822b144425f85210f021b543be8f290dc21dec79183390512380434f8a2d022a0574321868f0ba618c406684f704420e04520822b815210c2110c4cd04410336290877f0dba1e04385807f0cee0c0c06682bb04f608aa190c51109f614843be86e10a06021c33481210b220c841448bf0875f144425f84fb0a421df41f18007075e25444a982b112890f8e28884bf09f614843be83e30f6a0ff44eb81f5132d0ff679486930b32268a1f1c95103ea250a1ecc0870cd22f221d7c7b50fb626921c0c26f04e60c5c12581d105d60bea162c05d01b1099660b8c4f0f522b6212dcb9309a62a4a0c8c1cf09660644168423d87b22b6a118cad902962efa105ca3b096e28020e0c33b0d7d06f6118847c82970cdc35f412f8cbe0614105829d0956375c3168f6d004e052c17192a7025e006c165824f0d29029e794805a80bb08f4015805d014e271c6218b6903620702053c0a7047a017412d81b10a2200ac06881bd04ca03e43e682c50c424414526431180fe0c040bd42c58a224cec293877d005628145a8834b0bf23a4427082c116cd09961628264837b1474220873b01f2068c1bc84cb249206f498686b70c1619aa162d3911389096e053823d00ba06c40158b651386144499d8a4b04b6441c88286df0976110439d8f230f9a0c4419a8c00847b08f4015805d138e2b1c6218b690a261884622423d80560174288823d058a29fc4af862115890b1616281b2847b2b0c162802b16ca270c288933b1496096c11e910484b7270c8798b64847b1104370823c843f252c83d899c83cf279483d8aa08377102c29441ab838e096a075c1bb1409017601580eb014e01742208447089206ac39d851101f21f340d89249135a0ebc2fc83352045017602e81b101d50176015853709f6034402e81e7016a087c1a09105234a135428886e50af631621a0c0b50702377a0f3c02b00ba00ac07581a109f6029c27585750efa1b843ab83410806079c50684770166140c2008121069a132488b41e78aea1df479487570a2200ac27d80870d22079c194834b13fe17e407c8e9107c613841fe834d0d4d100e2ba877d0dc200ac27d83e5141a2d6423b8503069604842fc80f9099219049ac8e9087cb021c2ee8a0a868315d43bd8f230a2214740a885c90bea122202ec05d07ca0d042888103043e276a1a0c4b713ae0d044a943e5928226144c385110bed09666fe84768213250483d897881d712bc075844708922592075c4af005603ac5448969016a087c56d40eb814e00ac27984fb0a22149c3c086b90daa1df479487570e1e09d423184e3016a469c2f0825d021a096420181090c32186c2ac807d07ca03aa271c02b09f61444293877d1e5213cc2318a870562138c9368a7889e713ec28885270efa3ca499444af895e11240d590f50e7512be25780a7005613d427d85130a4e1e0435c86d50efa3ca43ab852f016a431c2798c588a5f00ac27d85130a4e13d43bd8f2709a62d6c32f852f034a2b9a297c65f09f6149c3c086d5005601fc0868653020513d628984fb0a4e11a63be8f2908d112be0d984fb095d13ce2f08403021218641f180d50bf23a4209dc13b096e178462c41a583f643a417c8139034a495a278ca73096e2992258ca7b096e2aca257c5b1270d11de83d91a51699079e12b81e7140110de28884770d310e062f09050860b06c456d42e9a2fa46945be41a783622b620a4c30105d1029e0a480a7175a) (ReplayFast.packedGroup 6 0xc4601d8bde825b378c096811d20cd0c1e24f8257209e294a125c24b19950ba63208461025a19d483342e3899a0d0a16eca0f209e2802168c65924a50b1632092b8856309fc23e8ba1237a287a153ca3b237a2fea14dc51d092e1174208428d82724d1a142c497171d09fe261834e84cb49b406c4261a2da03620f1cff103c50966194867f23fd08f618e8220843f2a0c10f8aa482df4c5c0b78e0902d235c2008c0110be5002e395800a84630da4175422b828204d210fc1c714dd078e7e481e30831086e20d841706d20fac00d420b8e323fa20f3c1c71609076e2de81d304810596225816483b307ec0df92ea83970cbc1fa41a3839e3d1425983e124e905ee8f492610509059684e84cf2115053e30685a108460a4a0a4cea31d4e0fdc6ec410f816645ec295857c81df467404d90b5003503ae17f81a320f5002602e803b01d630e40878c05097e311427e85690362311427e815d0efa3ca40778b690efe1b74370877b0e42050c25f8c43120e293c1ac85fb22fa452c0bd86310242049405485d30bb617545f082cf1e922c6c5d68103029219243288008821f017401d80eb1872311427e815d0efa1b8479480ef16d2043c56381b1149e0d642fd907b0c62048485f8be0821f13f40ae877d1e521dec79384bf0282462c0a58261060e2eb406a86910ba61f6c3f581db149d033625f8511066a193c06684d123090216054808481d703ac087933a81d703ac087c1b102c903ae02e803b01b205743bd8f23209e1df479486e101d628cc6018c0122fa1cc48a5849f01522d442e98f49172103ae01d805d02ca03640ae877d0dc21dec79180eb149a310483d821b093e2f7c0038baa81d700ec0ae877d1e521dec79181870a22072c24f805b01d6166450281d9142d03ae794803b0396016c370805d01d6087c229814f021e1f6c2e98a2706523d820e5c6e1149641ec2cc8bdc82cb00ec02e816509fa4cbc6208c3709da12fc793877b0a52114c99c41658076059416281c11586070401d815d0ef63c8c24f8a91158a1df4794805b14fe09248278aad0f021b540c2851100ba001c4af8aa108a60ca47b085d30fd6076c19180d50546157482e85c914d9059699d803b02ca082c0e0815d158a1dec3be8f230dc2413c0f385991559059699d803b00ba291c61b8abf186a0cbc0e5822b20f617ec5ec812102ca05c42c881591c6d08ae28886df0dc21ba4791877d0fb2434c919852683970cbc0e580570c02101c9238ba4819b413c0a180cc8447190403740bd8d020ce4700872d0c8a192c05e421b96ce43cc4e242118d2a093c00d420b949e07044f241a3824e44fa037c187053a42fc6e382cb247a48ec34a81bf00dd05ee17f84f882bb143c296413b86da127205ec29b06bd01be16e8dd6808b02d42f0861b04ba477c086403b80ba00ec02280d900de02f40d884fb097e143c22485230efa3ca4387846502761afc18683070d222df412f8c58821305040bd40bd80de017406c84bf0a1e13ec234852480df017402280d9097e143c27d85250efa1e0479486b900de05740039191034606c422484fb04ca042411e85dd0d16186c31885a50179068e27d850f097e14943bf86dd02062e6c0a581b1156905760d884bf09f6143c292815d0efa3ca40c683ed07b905760d8815d09f6143c25f85250efa3ca43bd8f2707ba473489280d503460bb41188b8d05622f020d1cb01165a0ac4597415d836201fc27d850f097e14943bf86dd0efa3ca41ee86bf02820c1c0bd830317e64e845fa406f89f6017402280d913b201bc28782b113b5042653a9205160d040e0a1831080df269c0d8806e808b01740848449008a040c0ae8a57141e143c25b8a6282bb036423e877d0dc20ba2022c109089213ec02e831f0a1e12fc291877b0efa1e043bf8f270dc23ca436a86dd03460574003820b147a1b3c0a1831113f6073c53183590c6212cc168854d25c601142c3420b816637f48858b2f0c8206420aec77d0dc205720d1c4fb02120c7c25f84490a1e148c3be8f290dc2057414e81a3041627ec8578a630c620d62105c1bd0a05068e00384fb063e12fc224850f0a461dfc36e87810daa1dec793807f03461b3c2ae80d5087a04e40bb81bd824216420aec15d14c228c41588a62834702cc086415d9bfa11aa084c05d12aa037c23e877d1e52276434989da80df25a40a58007133100ee037803a819b193c3b3406f83620334037844900ba036427d8511097e14943bd8f23209e1dfc36e877d1e5207040c284b108c607d4084815d053a3db417190bf1b8e0b2c0908695049e0e5c10290c305f204e40df817703ae01fc278415d889213ec29287810daa1df4387815d150e2aa405a91a7064a43fc278825f01aa090c7d4415d896e0ac453c410994ee12dc54c40cd836201bc02e80d909f6144425f85250ef63c8c82781c1019a001c08480d715660ac454e4109800e092422484fb0a22017406c84bf0a4a1e0436a81c1030a0f1c0ae8aa903460b5c1248573032e06148ce863d0a8604220d1cf6525ce03542ae8a7282bb112427d851100ba036425f85250f021b543be8f290ef63c8c0e0815d219e0ac4183869f0bf23d9497380d50aba29a20aec249030a2a9c194919d0d22174c3f5810983b60a3419140cd80de112402e80d909f6144425f85250ef63c8c82781c1019a)) (q (ReplayFast.packedGroup 6 0x2844f642b19566033456d429b9562016c53d4285982a114c4d742659562033456c42618b82090204bc3370916052c0a084d1012e190c0ca403b87e600ea0dcc1b901b1096e4f480e3127d086693681328373002c0dc81b284270914273805a841f0d0402e41d795ae029456d41b9811a01720c9c05b14e506460548160826713f427f89ea8057114c221402389fa016c226908e802b00545c4801500162a2c0118b85171613f40e08b8c804700545c5801500162a2c289802b131218845984015801600540c98191098612fc00481930046144c18f80d9024a06e414281330b32048c4a141b98986153c37686410a0e0b049668a148323008c27e85130a4a48140dc8b9b0322070418f41b98efa1dec14e85991fee2882011c513177a2f0450f833b004613fc35f877b1766149c22690f51741064e0048193037212fc13241b989fa48148df851309fa14943bd8f27024a0cec8c289270c8604e46eb898b172e188459941939782265c011877b056249b45d940239e4e153c0118b98802b2a6c2888009153213f40c989df0a0e06e40ae85250a4e2a4c1f88441002906e6288877b0efa3c9c2cc82c104b6033454641938a222a6454b89590c4246fc53b419189fa144c902852503222ccc5cb8f3f0ef906464ef8a1f0f4e284a092c999167e2efc3108bc0811b06141a0400b80160234092803b17050496005808d13122e242298b8d0a222e2c27e93910a4e2cc43be878103620c7c370874b142212fc06685f7231e17ec8be8b7f0ba618c409080a9237222945c0834d0102020c1d98ae90c2210dc3218380811b002c004808d133226544cb84fd024a25dc01581b101b2250c0ae80cd0efa16644c54125932e13f402d832d0fae1aec3ad81b11286064c0ae812101570b1406f408d83620234015831f097e02ac3be812501422f0406682231731049651080cd0446284a046c187011a12fc14d80d88247288450e89fd0c8e287a046c08d09fe048c3be86e122122cfc59e859906822ccc06680d8824714a429284530a222efa046c08d143d02ae2948453143a11f45d8408d943a038c4fe406f80762f72028c3e905cd00c651789ff0c4228b2005c03100de06c418f81870012147c0058457063e12fc02889a7269a02944d14051897e014422984cd1d8d002e004850f005206e49c484bd0a521dec3be8f230dc2075c028849f118a2fd4518867f09fa17ec2fb85d502fe4e24294877b1e46075c3c086d507e61ef422d820f011a049409180ab01b6002c23d405197e628b40288bf0811b4e24218406f806200240d8818700de023422b84cd0426044c76382191d9d0236018806f011a00240d880290372130c9c485290ef63c8c0eb80810a76035421e81b5030e01cc0c8859b1f9e3dcc2e785be836b06d411f421988a618544d3934d0ac1084e0048457145a0dec5f8420f89864e24294877b1e46084c0eb41b580ce0122089c4bf025902360378031001206c40c3808d022501be0188009036216943398679036a17040dc84c3271214a43bd87811e461d2c0eb80810c6e14ec1d980a901aa0d3421e806f090906d633c8031001206c40c381131f3a06d4107845704320f0c1e78ddb20de1c5420d42199bf2086425f8260841f02540dc84c3043106e69a481b883af269c24f89a283732f5c4cd828917a502360dc8f8503de02540348ddb041e023482985350a7e010c2f7841b248a0f440f841b986ee11e474741b58cda19e41ba8e292252036403984bf0529044e00489f115ba2c0457f8113025906b68be914b015214ca081c1d7247101be6ee8dff1d8603fc9c584571d8d014619c84ff230a42dc322864b0c060142018c03100dd02ee18c81ac80df06c408180d9097e01bc05d934d01470ce40518950817701bc06c84bf0672144400480bb0ef63c8c34e8531060e190c2fc8f8d1bae08d40c8c3e90a3e10ec920845726ad01be037810386860022037c1b101b22554531800907d2147c27e815d0efe1b7425f850f030e19040c88a0f00de298451e8453020627ec8bf858d215e12cc207831b00b23b1a0c8c62114c104b61a080d8817702ec29440bd92a2254c02d89408177114c0da8524813b0204227810c806300c400440518a2213fc292877d0dc2441c6fe851109fe14943be8f29216e1a040bf832f00ae1a3c0dc855080630d0c05e84ff06860d3c06c8c830efa1b84794877f0dba0c4c1ac87810e961b5428785070a3e0fcc0bf8187032219fc197917d0bf61a3c34880a90062048409186310ba617540b088a5210200a41a6836906ce0dac3de85a3025a116c23d809d0e520f9c36180bb06be0b3c3118051076223bc041888486bf22745af83b101b60a5a0c8c4ff19061df43708f290efe1b7418989db16fa19040378c1902060644597435993b22dec62c832f22fa17ec34786910152048431885d3217e0b3c60b810316590c4e189910900b6276205ec0bd0672144434084ff02fe03641a790b71c02149430186050c021914327877d1e520d6419780570d1e06e41fc435996f2088c60a40bd8672144427f80d9069e42dc05e91070c02275a1a7c4bf01b10d0e0c38341a2da00a4190c457002b00542cf43138a1e276c25f9106822712fc05ec3390d02091419584ff02fe320c85b8e0100ae1dec3be87870c06193c2f187270dc206e405e81130325) (ReplayFast.packedGroup 6 0x27422d807d015e02b41be83b1030611ea03ace2300a20da403a40a38012013c00a800b030e06c40a5934d0aaa12fc051408d86520ce43bd877d1e463ca434f869d0d1e1a4430286030c8a18d41d6407580520b3a027c0150012061c0968009002a01c403a800b009e0ca427e8555097e05743be87811e521b5434885d3060e298400480510052141c1f4851f030e08b414b80a901aa106421e8369054a3e9c7614075802a002c0388009030e0d0406c855512a901c60d88014809f00540d880090016061c531855506823142015c555029500864b48aab001244642aa86e1159e1df426d827f15790056010802b002a013c56b807513d201c45538555063e2b2c5428321059a0ac203ac4fd0a0e0fcc56c8a97067221840c2834100e22b2c553815d097e0ca43be87810efe15848c280571e521b5436e86050c0619142e9868f00a218d407e8ab90616113c04087a1021a179c05480af015a067c03e8121076204f40bb404f80420c4c00ac02b0042002400a831f009e144406c807505120234099407594ee188454c404f802a0c7c004802b00422b3c544808d08a627b427f81bb06420fba00ac0090056114c010850f01b6013c00a8555097e13644ef8529151a1df43bf8f290dba2a6427e83290c421a4453b85d3019247d4090812b0cee299c8e282730d620c5c12681d300e9036e01080db012e2aaa06dc021001200ac2298555097e27b4294877d0efe1c7479486dd15b6016c27e83290d222a242e980c923ea0484095867714ea471413986b1062e09340e281d300ea4bb455a4075840206fc17c404f88a6127c3f2875b231100ae010802b012e256a015d36b004225944ac896921821f7c794804f12be259c27e832903ea110422682e312b9008604b800901b600840158075115603ec18f8bb116762ef4174844f06422e7a07dc33b0ac62ef203ac1b300ea032e065800880eb036c22983450057008406d80090a262efc015831f176a2cfc1ad808d144100ae010800901b62efc22980150a262f0409284fd06524e3c29385d30efe1b742aa84bf0282288402891f51746048493b402181b6002401592a500ea13fc27e802101b2023452f40218012036c20a802b254a01d427f84fd1e4e1dec0a2835104ae12fc0108a5f185a04a45bc832504f901d606d84150de61f9401590d30bf2037469c864300124cb422184bb088212fc06c851b068211c403a818b01f500ae06d84151e4e1dec376870f001200ac5f9821309fe298413f8c2f025201440b08b7b0ba602a419290c884274cb4221844f185e0c8425f8c4e8057036c20a8f270ef60024015845309fe46240658a5704fe07761908a4481b7002406d899503ba037c4cc8015068243d40c2898d1286113425141dd83ba13f44cb41dd8382266206dc00901b644bc0a5c34101bd036e06d814b09fa07020a5c9d70c0208aa06dc0090a2627644ed814b063e261c10981dd0431008620a932d1e4e13f43bd802117e101f603e80db0a750d261a480d8829713f40a543598ef61df479386e1232a095c8848b56821312fc0844077897e16ec03b431d9fe240140cf40778a1e113c25e852280ab061c283807700aa117426486c5063a10d2196c6e30dba19da18dc06702ad0c665e5854f15550c4e01d8ac2861f288426c8a12860f0144522421b8a0e086a167c51f059d076629c81d885ef00545c34071855601c2125c0c104950ba628c82f685cf131c1b242cf830e168a0d6c4410a4e1df43708f29035a072a166c9e912ca2b64227851122090b2e1a08458858b2aec0718ab885832f4c3108bd485632aec55e864715710a9e4d289a303ba266a011c9650046259a018c0311289029628980a50a490a7e22c8584850b2aa40e38a7284cb0c3c0b0405b95b2016c56d4219832226f2108c0e722b23fba0efca25133644245a141d7941e29843108a628373297c2298952832b18c411041319e521b840ca813122121cc44d641959476016c12b419385ae07fc1484131935e0a148828b58812f025c155800700e1044625f80cb811a036204bc009012e032c08880d9097e04c40c984fd240a464406b4193831a275c8c891bd04ae30b42a786eb04fd04c6065811101b212fc04b813109fa07040ae92050efa3ca402d919116b504c6065811101b212fc04b818d23aa46448de80a9025e14a43bd87811e4e1b542a782a7045a26ba097c453089a26ea088d26d0195025e0658097022249b4565919104c904460658097022213f493680d902ba1dec3be8f231e52016c8c8829b209e2a22088c097022246440c94111812e259c22992230a160aac038812f04322b6c559834b0bf20fa428d813100520444359863b21d6006a0c9c2b11599056e538819314c9044628d83e90dcd032e0d98097855601c40038096814b453c3be409780120aac03881b107d2061c1a0851f232603e42838641032a044494f815b012e029421f80cb059a0b2c0148f6b2621065614f82e88223061c14e81df217e0b2c6e38210814b147c8b34097862e0442038c1b9097e005400580a500e2025c2c84071897e0cdc0a5918b1e4e1dec29486f30fca13f4038828508a6033462c40a5801600540dc80a5053a12fc245859123220654099864302ba075c70083df0ef90296004800b002a06e415884fd02ba1df479484bf04ca029402d8a89237e)))) (q (q (q (ReplayFast.packedGroup 6 0x126425f832101b1008e0048015097e130c0ee80d880430084288803b004214440118015006e13f419485250efa3ca4347863100ae0364004845d0a0e13247979383009a04dc0c4834080af008c010803709fa0ca428885250efa1dec7918057002a413c0e089e300b604c416e405b830e122c2e9800b04921fac08a8322806f00544a98a3b019a0c7c06c8a0d064a01c400a84c905fe0a6419a80090a221dec3be877f1e4e3c8c38e86dd0a9e1a7404689eb0c86290c14693128043008c00a803709fe016c2aa80d900ba1174264850703961df4292851300aa008202dc4ff0016306407592050272464c56d4037802a28f44aa8a6305fe0ca401b831f141e038c530403789fa002400a815d02861df43bf80771e521b74522868f23a205e2011c03709fe008c01b84ff0016016c2aa80d900ba11742648507223a072c9b4802080f3002c18f80f31905008e288802280b70c9c27f8555024e036405287cd15b500de00580790a22027427e832900ae14943bd805b249600dc05386c901b100de04e832900f2015c02d84fd0a2214943be8f290146070405380090a0e1a3c318877f0dba1dec3b18f23006e410c05683030cee0aec72b40ad802a27bc07189f6806f1444005801503f64a542e4864302724c541ab849b0bf2116c147843504a2133401b81b4814f005412d89dc8147005405e405b8ba60054005805b0011027603c801512a606cc0dc85290efe1b743bd8f23002a002c07c91930272154c4fc81fb252a16b41494085924a01f612483c7040e1a8c02d4079802a298c194807901b21174264911d036501e600a8a6309fa00244aa800b0a1e05743be8f290d22174c0eb805b8fd6016a038c1b90a51016e0d9804f830e09247a48323018e030415181e50b6e006a01dc4ff00471a1c29240158362008c00a80970012002c02d80710a2200ec27e8009030a013a038c05b004613f400a80970012002c5558bf30a26114c31c8527169e1dec793802b0631016e01184fd002a025c0048185134e256c027c1c1025900ee553862114f20c7c066802b1539008e00a809700120614011803b17e22aa4229834506822f9a01dc015012e2fd2011c015012e269200ac015097e032a00ac009030a04b4011800b00120054194803b00ae174c070851109fa14943be8f290ef63c9c26c84ed03620a6a011c015065213f401d85110a4a1df4794868f0c62002c00480570ba6142c0c2802301b218b49668f2f068e0b2c09580bf0435008e01d8023002a002c004832900ae174c07084fd0a2214943be8f290d1e18c43bf86dd0ef63c8c793850b012e13b40d88079009e1884162807102721724538831d012a016a03cc0e10a160d7426691b909de1eac20c404f8016002400a803b0a2213f4292877d1e520ca402b85d301c2008c3bd8f2709da06c4347877f0dba3c8c285809714fa020403881390b920c740ad8095060619dc15d8d84802b00240c28113007600240c2801500f2013c06b4079802a008c01d8009030a002c0d88ad7259e2cac181807f0682036427682c3021100560118009030a114c00a812d007613641a281b1156500560118009030a0d0400580090362114c294877b1e4600ec288809701b200ac1a28015150e410c53982850606016c72e86cb1cdd0056015850b0b9207ec012807d00f2005203ec3e9264207a422b85bd0369008e004811100760024005807d0652015c2e980e1036213f42e98511001206141a0805101b207044ab802312b901f60d889d712ce01f44c2803b0012061400583e90682036426c834509da05044d78441025e1bb409a92cf1e761c3c309808512e50236104920b259901f601d800900160c7c01584d9135d016e181807f038e3612027c0cd025900ee01d8009030a013c02d812d065213f4004800b0a1e05743be8f290d1e1a442e980e100fa18841ac81a680fb002c00480e1036201f202dc04f007613f40048185136204b425f92050351013e01d8009030a013c096832909fa0024005850f097e0574015877d0efe3ca436e868f0d22174c0d8807d0c42016c0a0805100e230ba03ec15d0efe1b7425f8009151205040288b5f00e3020403b82b902ed013e004818513b204b427e800900160574015877d014e261a01dc9db0076114c62c403b80763064182829905fe0024285854f0dda3c9c38e877b04fe14a461884bf06ba0c7c06c911116fa4b34090832504d100ee0048185025a002c004848b0a1e12fc294877b0efe3c9c36e81b115b60504892855301aa2cbc96281fb034a0094337866d1d8e08fc22b8fa68057061412483c723ea03241358573000a012c37f8192802b17240fd82371d8e00947d383d30471002e00a803b030e013c288800900e200ac1a0800b063e2ec450c835b166d002e00a851f009e14440048071005600ec00581870aaa12fc1878a1d08a614a43c086d50246287c1948f610ba601440148a150f7a08b414b80a901aa491421e824b046100ae00a8071001200ec00581870056250a01dc009002a061c1a0834f014600ec00a81b1009e1444292852909fe13f42298a5e8077002400a8187068206c428f804f014600ec19c85110d02002c3bd877d0f023c8c3708f290daa127c34f869d223220dc52986050c0612fc3228a5f09fa0ca4348868f011a174c2ad80fd00a200a452087bd089e) (ReplayFast.packedGroup 6 0x414c70b4137842a09dc09b90a71b1d09de10a90d91ae5098e010826883e70c5c14341ed885639820e7c0570591073606680bd037606940f2850505c5070e0e083030279068e76b86131db1043e0f0804b021e0c0c70b416b82f204d4051410f8262050c086815b2172041207ac1c1026a0642074c131244a043205bc0e9047602dc08940e9816a02c409140b3838638240b58e16813306c43648055868602cc091805501d20bfc04c80f50256033497087d50d721f3c14c83290cfe0cd408380e119de49f2083c44b0c02201a059c34300aa03a417f8299013247f4194867f02fe049c8f8910f0dbe071405980af066a1c9c1218413054e174c13640b381ea026402a834301d20bfc05991fd23860274265845d0b3e3d6c05e81390c860cfa059c0b323e21b9436a84450102041c8f0901281d30d0c04c80f50456086c8e180ca80ab03a408a80f5013201540d691c30349026604c834304ad040e05980b5025d026607a8103021e084c128825b05fe0c9c093857d0166026437286e3038a1b5436e81a3087a04e40ba807b010201fc06082610261068e06a917a821f040c07a918d01aa0944087825a82a30c5c151826d04de011c0f9410381d2064a07ac1b1022603a40d4812700aa03ac0fa841281d300840c38341061606c407a8263051a03a414b80fd03da0c049388e8881eb044c07a80a925c6153408185d304ee03aa081c1cf04da460c76881cc81eb068c07540e9830e001c8c68151053a375c30f80f5247a198433180e90206009a185c23b0362044c0c591a50dd21f6486380ea860b0c1434483fb07950c1e28c8f4c84f709ec0a543058d120c141cf83871b650c166d583931de90ba617592d900350b9e17f8190831306d4051820909b20622171c33b20490b76093832d0bf502660938f5701310b3629a92ac84170cdc06e820b23990b160d881b9052e06a4053837109b2190c15ec65301b109ae14b81a909b2029a0fac26901d6177411d40998532049c15e4005836606e401081c104920614064826b000a02640e580bf09b245b40fa4099805606ca004c00901310b0e00483b48583002490e42bb8012135a158c009260d0a9e004864c8537002491a4297801226aa146c00913250a260048b38850b002454a427f80122ee2134c00913a1096e0048c5284af002461e42518012296a11dc009138108c600484c4845b00245ca422b801228da10fc009178d086e0048bfe843300245fb421380123042107c009182508260048b6a840f002460f41f580122b220f3c00914a107960048c4683bf002462441dd80122ada0ebc00913cd07460048ac08397002455741c180122a920ddc00915a106e60048962836b00245a441ad80122f6a0d4c0091341069e0048be2834b00245f5419380122fb20c8c00917dd062e0048980831300245aa418380122dd20bcc0091505057e0048b6282bb00245b9415b80122bea0a5c00915e1050e0048ae4827b0024537413380122c12098c009164d04be0048a088257002452e4125801228fa091c009149104560048a2a822700244a7411180122ca2086c00913e904260048b14820b002459240fd801225ba07dc009161903ce004845481d700244e940e380122e9a070c0091435036e0048bb681af002461d40cd80122962065c009181d031e0048ad28183002461440bf80122b5205ec00918a902be0048c3e815b002462b40a780122752052c0091775028e0048b76813b00246134097801230aa046c0091835021e00489b6810700245e8407d80122e7203cc00916b901be19584a880bb01bc02e92e680ef45e4047406f80de01c61248185078e4b9c0fd86c705ad01be97382ed03f6092404f854d25c63f2c96e815f03a242142b3823a80bb092497e8f4880b7145438640578d061a14013403b80122b2456a9287152900de28482e68063002410f4023839a030c13540218012041200ac00903ce2d52004c0970011002e3f5804e8013008401b805b0a2200c4004803b001601bc5a5910708be0b0425d8022801700ec02d8031006e0024043851109fa008400a800b08a646dc29385f7168a1df43c085d30dc23ca436a874b0bf645f43c48121015218c4452834d06ba077c261808101060ecc56e8611052e10dc1a580d50c864c9c5a0403b8062015c01b40098062016c28880370042268c004805712f2177c153819104ed00c602d8511006e13f4010801500162514516803108a60c7c00491870a4e12fc06689e10f02288c0c386d50075016e01b8021002a269c5188bf3236e2d3c02bc31f097e01e201bc021002a002c02b84ff00b614445f889a50622114c1ad8b4d063e461c06680371551016e0108bf480af008400a8a2e807701f47da8f5101aa17e42ae84370b1627c201bc0f9030e3ed403e8bc88047141c27f835d035a0dea010c0370042008c004803b0a2212fc18f80d909fe446437086e90efa1f64293914b0882174c272820e8077144401d84bf01b213fc88c86e10efa149c2298321098630b201dc4bf0986036419089ba806f00240118511004200dc01d84bf063e036400a83210986280c3108a40807700840048015097e130c06c8321129100de00a84bf098603641908a42804700840048023006e00ec25f831f01b2136c9ae91b7098630ba01dc0210012008c01b84bf0986036426d89bc806f)) (q (ReplayFast.packedGroup 6 0x2060408008817b3b240d18ec90c2a185c76d40ab80c644da053c3b702e64d0a046c08d1d4d025e10882d701cd023630a8eae810f056415d8e40810b03cc161875f000245aa041c7eb25ea09b2014c087010600a4010808506720642042c021031a064c0d98021031a061c17b800d23860212043c0290042087c19a8190810700840da800d236e064a014c0210326008404181c1030e0cbc282808705ee064400691c3035a026428f81a7250e1f7c3708f2922fa17ec3c486910152048431885d300a222940148369054a0b3c0d78fa70439021e01080830382021c3ed87df032202647b381a70bf220c2043c021036a46dc0064083831a0afa03ec12f028606d416e818280f30f6c182800880570084003c00700564644053800700560a5c0d881b924da051406f402b800e02f4075800d0352029c0d881b9065201e4146924b0f9e4b8411d92cf01fa14241f4802b03c64e140c54079800e06143008307026a08ec0a0812c80ab026c0cf4015838a015409e802102b6005415982b7028600340888131254a052c1248f7904da1f3c9174055836201540ad82b5056e03a202ac1b1015500560ad825300aa0bfc00a405582b60adc156800d022204f40c0815b064a14641ea814b02b60c9492592730261013e97192ee8013021c0068083024a002409380c10bf646dc8e184130dbe01e404685d31e4e3c8c04b804f01060864827926f040e01540ee404f8052020c0d986c9009e081c943807c8187142c87682c721f9020e04181b10012021c0ee800d0052025c952807d07d2030c967821909b20d22061c08701f6025403f83031b1d020e00680c3036207740468083010e030404b832925c24a943e787d500fa1c447bc82430492097c03c40c38042021a042c085035902f616280068157008400340a1813204ac26c81e6800f030c05581b30226032c0d480a7001a0a5c05e8007051a180412387df014203aa065c1b301860a5c08980eb23e21b7c390809901be0a8405340c3815606cc08980a7001a030c07580cb0fbe430414680070352049c20985d3001607d2065c6e1014247c40d440ab81d600340c581b3022602ac14680a701863e2c86040ab831600342ef81130156032c0d481bd0825032e055818b0366044c15580f9019617e414981fb01fa4e14093810e819706cc0c5800d015603e408985df0656029c06187310f9e1f5479187110d3e1a64186864303564c9c07e40ab836602ac04c826b01bd02ae14b80a7001a062c08980eb0bbe1cc431484130f9e08ec0908f23209e02aa00ac015043d030e28a80bc816f040c05b815e817b026406f40b582f206c4097409d838206c408a4017816e02d40d881d0801b096c33f80170186057400680cb013a06ec19981810532033498286ed24de02f2066c67f002e030c0ae8325001a032c04e81bb027e0ccc0c082ff0532036c05e8135124e17e437686ef0e460b9482686aa818702f400680cb013a06ec09f83330302005c17f82990d0204d449385f90dda1bbc12d872306520b9435581eb04f23d4406d409d801a032c05e801709b202640f2401784c60692006c269002e06ec13181a504b602f404e80cd001a47c408286df259e3c9c8f480da813b09a405e813904c6069412d8329002e06ec09d91e901ba09f437682df02ba3ca42fc865302a20b0404e840905fa0bec1008203062e0a8c061826f0ba61a8c348850101ad02760f28275030a1e3c04e8fe102ae47d415182f9247a080c11e829e813b0804033823f25a219e404e84c11d1901b60368fe082a3005c0dd8269017a04e409d865303ca050406e82751bf638dc98c905c827702f409c80170376036c96785090276050415e413b84d2041403f82630582005c0dd924b0db204d40ba85f9024243940cf8205208e363a09cc01703760cec321865f233248dc0f24137829a188a00bc1b104d202640f280cd00420694093800d020a005c040809d027204dc0be80210be6385a09bc105019a069409382d302e6059c12d81370cde489420990c5017a190c31a86330fbe1d9428a869d0d3212740a883390b8a16242f982f5036e385209cc0170102027403d800d020a033401081a5024e07940bf8139032a05cc12d85c1026e19bc86280bd0c861ad43b2851502750656040809d00f6041401081a5024e385c025826082ff005c0068105019a05f6040809d0042069409381e502a20a1c3ef415182a2190c05e85150b921a7419c80da82a3049c09bc25b032a489200bc00d020a033401081a5024e0c9c0f2817f002e096c33f91f1039a489420990c5017a1aec31882af0ba61f7c36d8515026e05f42e480db06721a7418a843d0c86091417d815102b905f60f2813902ee12ec260809d01160d8c11085c1090a1e0c9694137817a14540c3800d020a033401081a5024e04dc09c85f302ee12ec2608485013a0d741b08221054e06fc179923c826f172406d83390d3a083432192d8802f03340f28021034a049c0d981371b1e05f400b801f011e09dc36d82878dc20a1a13bc70902e905f60668021034a09dc093800d026e0414175820d00320a8c04782e9232e190c06d82870dc61b740be8175091a165c05e4287834a0c9c0c7857d0152058406b42778fbe1b848f8825a826f363c01f8e16801b033401081a5024e0c0c03f81b30042085409b800d1b1e) (ReplayFast.packedGroup 6 0x3b1c1478427000501ce0348239011a07ec17f81ca80d305e4155813d1fe24e12020c5f9018e05e42ef912f01520aac2f880411f92011c75c81e921c614d476b80bd08ae0b2c1c180e91d8101062ef8ead0bf20ca473182b71dba1a3417086730faa090c76b82410daa0a4430a807b09b900c61428179018e177c19482ab03a214dc9aa844b0f22497c8498f2b1d96090c0e280310bf2169422c822701160902002c2ab000a01a40d940058ba6031c19482ab000a010414281f70d4244e40008155006101060bc85370ba602fc0638275053618040208715084a075c220850b087202ec7414005818e0ca405f8073000a0a1414d8601084a01e60b0812c80e7031c0e890cf0faa1ae40838627050901a62e981c1018e0ca405f800d01523df403480c904ce074484981650bf20a4414240698152003429b840f02f20c940348285270a07dc09e913902a901a605f81790ba609d438687150a1a40ea02dc0c703ae01a40308441025a112c0e8850b1b8a471c2a2802b02f202a406c81c1064a016a034c0c70c02075c13a85dd0bbe074405a850b0192092c139826f00420934034865d037e183c0e981c31d5d01a618b908d05f601cc02a40618672180484e84250c32145418483290f5a03640e087130cbe4abc7c6405f80520452021c3b904c90106058824509d100f617680d703f603b496f85cb0b721a8a01ccd9501d63ada01ac007034601fc6b590a723de11e46e1828b034900ce137824d037e0e02017c2ff060604ca00ec24922f1002601e8041256d000e0018113019a3642001cd9300123ad2000c0031b06000472f81731cad000e01980030776396c1e78e610b06007400080391cbd000e72c801d0066000472f802f1b9600d472d8003007300e43a1876f02b500e600e81510065000e0008033007239640178dcb006a0f5c72d858f1c9a08cc81581a90ba2000a01ac039006600d41bc8002806b010c01983c31cc2018401a404380d6411a01ac5570066000472f82150e6a034c7068797201e3d741f98174805f396400e80391cba00cc0008e5f006a0fdc0ad876d02b9007672b80390916000c0328e5d0066000472f81d5198600bc72d83c3077610cc7308e591cca07b42ab81710afe00740bf8e0d1b961e6401f809f0ec2006c08c842d01e606741f992dc805f00cc0008e5f091e12447348e250086085402f82f5005e393438380630b1e062a02fc0011cbe12447128039091640cc00140438002397c2488e250072122c00190a720b900e601980011cbe0f4c1df8e5b1cae05c47068039091e12440218e691c4a3f9424340398002397c01983d31cc2395c1e48e59077e396c2c1805f01a608547428e4d02e2383401f803880bf00cc1e98e61077e396c029c58300d21e52021c0011cbe122c2488f891c4900ce72b80011cbe00cc72d81031cc2039c72c856b0cda39a407d8e5d00864534726858f00c60b64029901f03f2085404893970a9637a2029c0011cbe00cc72d81031cc2039c72c866d1cd2123c07d8e5d00864534726858f015500ce03581d51986014c1c1916d0066116472e405380d6000472f85931cc204e482d8e588067000472f81d51986033406d8e591c5e3982017c2d305ea00ba000c03300020f446c183bd1cb60f1472c86791cc2014c019800107a2360c33c8e61078a409c72c40538b06393a017d01f1c99000602f8e590066000472d83c11b0600bc33c8e610aae014c03c879680c315fc2198e6480a7014c03080011cb619e4730805f1cb2155c72e8033086610ac732857f02f9014e030805f1cb200cc0008e5b0782360c01786791cc2155c72e8de90d82014a03ccf5d22ad018601980011cb60f046c1867904523982000c05f1cb2397433c836d00f2024c001800100c20bc46e54061800219e473083f700c202e4215808480c319e473087d30e663eac2c180331c9a018c0ab400180ca19e4730858300660854045800701be03f43cb8f5d0fa6372c04f801b02ae1f4c6e5821503aa330c000806105523e847128e6307e6046c8018267064503f610a8679273a398206fc5830aae1cfc3a28f5d0f3a05f422581748127131c01940699f56054202fc033079a360c72b816d034d00ce33c8e6103aa330c0198d83020a04ec06f8e5b1cb23974233841f083a11ba019ce570cf2398466180691cba049407e8e591cb611cc021908700d6399c0498e690c3a085411c85810f961684250848b00be38942b882db1cc6195430b8775006501a633c8e6100d23964074814f1cb501a60e48e250cf2058c03482390d95053e33c806b084239940b18e251f02108c0a785a11bd20ddc726823904f506a62c4858f1cca02e472641a788ea38320b1c7c702c5069609380b4834700a404e417b828604440bd8130832b406c0ab418b8e8a055a0bfc3850b5505f61c285ae82eb0e141a9415d870a0d520adc3850461055e1c2837282a30e147d640f3870a03ca004c3a3001104ee1d2800882730e84004412d88a20022092c39d0011044e1d48008821f1304004410587320022081c395001103f61c8800881f70e3c00440eb871a0022074c38b0011039e1c4800881bf0eac00440db874e002203ac50700e902360468eaa810b0e44042405f80ae017a06bc54703b101162258044819b0e6c00440cb852a12442478e44818338e414a84931d89))) (q (q (ReplayFast.packedGroup 6 0x43a007c0150002002406c81410a2e003401080710032003c17b827f233a029427686ed0de63ca43f292e1233201f432181291bda0bf2007c037036203742538de500ca003c16a8023005a08bc71f82fd0c2a45747214019803e006407740158002002406c8517001a008401b81b123460c6c151801500e247d4019844b094e0bdc13f80a526be4b8200ac00103620094033808f0636047400f91a30a12133402a81f1019d00060048001036200dc00680d9002a01c400e878f030a009c33c85c1025a043c6db8ec301921162013c1db047e080c17a82ef247a157c013401d828235da00ac1410079000600a800901b2050401080370362000400e803d82b235da000c0d9028200340108d77004a1e3c6b780dd05120bdc13f85df014a366427693250dda000479482b71f4500760fd804b047e08dc871804723cd005601b8d8e801300dc0048d8f001203640a0800d004200dc0d88185003a05640128c67007a0784000801500d2085c18181ef0aca362433c82f7040a3f8410e403d807a0c0c0c880f50aca17e417b8f5105de3cda01ec1110aca052c12485bf1e4900760a080371aed002606c8141004206c40c290a7063600f4655800908f2000400a82251c7e19e437e866d01090026853800d004200741808303043e064407a85650bf20bdc08f80091e6d00760068111002a1594000814b003a10ba01ec1b1214e0c6c06c81411c6d00de022807b00c600f42848036807b011403d816f032e0124022807b00ba06640538037808a00dc0d8803d00da067a024ce37008a059c0b48ea8808b13340404037806e131c0404037810201fc037804900f606c40108037027a01e41bc80832632003c02b869b008a054c0114083830a09240888f250cbe415419e85be80f30204037804900f203dc078808b01360dfc04181fe8117137c32f8f5a8107067c0628fd7222101e601b808100fe06c40a5813d064205ec084403780420204024807b006e017402581fb0335012e11b823f0096438a01bc04900de020401b8057836206140cb845d0b3e3d6c2d382f30cc615cc02b832280df01ec01e8063832e087201ec07b0079012603d804900c6065c01ecec302e600f2031c03701010126024805d80f60872024c08103621abc2cf404580f605ba01ec07b1d2500ce0e880af254a038a001c0030139006e0e8800b0435005e03181948017002c05681b100561b2400b80070052006c0c9832703be14540068033030601bc36f86e51e461b5438886b9250e09fc94a81fb0b9219b433380450b9608fc0a685f304ae46e404740338d92077c28a803d04fe4a1c30083390fbe1b848b9818f04ae02a497880330ba601e43d8403d807a017200bc1310326001c0148082801706c402480070342088c0d180290116002c04181108017012400686c901b2001c0d8801b2386068411181a323e21b7c79185050052104c2e9800b002e01f2045c049001a1b2406c80070362006c8e181a10446068c8f886df1e46141401484130ba6002c03e85152182005c00380290296020e03f830323e6363a03ec0e3250e02ba005c1b10036061c124800b0106017418181088093022c04680070362006c015800d2386057c36480d9014614540da802923e2104c91286df0ba618c4791807d252a07ec2e480510cda0534024407d836a001c03e8143021e01fc18191b9217a363a046c1b1011a006a045c1b10036022c046c00d236e001a045c28901461b2410485150362006c282800d218200ac3ef92f9036901ce75280731c6d021606580c080e7124424a8ea90cde3aca034c0a30222071c0c84029805200d201cc0391d7d00a60938028806b001c15f81d7003608ac01080a10229006e00d81b2806307ec7d4806903fd006e0038021022a04ac00d810d034202640f3851500fe0c0c0188123006a09441948d8f00e6003485391ef0166112c7a686a9046a10340704035800e02dc068803480e7363c7548ebb012a0f441e681488063006c086800700420454181807f0a3e061c6c78cf1012a429c8f7845700a246e416887bd02c218f41788096803700c407080f9232607ec94a8fa9029a051c127801b00d319b42e5403184a204ac04c81e70a2a003486087e30d721f7c794870f0c02001c19c8107024600c409782450202177c3c680ff213900c6003802b022a0ca400b85d30bd617a43468425037e18c4110812c802f147c0c387eb25be1ef41678461026e10f2001c2ab02f2005c063867f0bbe33f475680311dba0adc15780010a0e3f248788179064a02a4001829b1ce500c60bc80c70bbe0c94318868d0faa1c4401880a92192000a018c179018e177c7568cfd002e0aac6ef80b103ae030c00081c304aa0bfc0e58673053608e40fd8284802f05e40e880170bc2377c0018165017d000e1558179015200c40018069018e00042ef804704ba43b438787af0c3211040fe812c80d301a41428179064a0aac0548031018e02fc2ef8edb1d5a0adc76e82e10ce64af4333830d03f6039476f84250396193c096854501b10106001806900620a140bc80c70bbe0ca415580bf1efa01047a9823903f603940e58335084a04b42a284d901b10106018840f05563df40018069050a3b3403985c10259000e0348031050a0aac2fc80411efa0b3429e8fdd081e01cc2de85c10cda19e4138812d21ce) (ReplayFast.packedGroup 4 0x1f8c0e886d5001e04a4096400f8362031c01b818d0216018406a85d300b5002604c81b3030a0634004800d0c5e00ac00183410a6d002601081a1001a44bc0d98017002a190c32b865b0cce19bc007850908ba120c23f90cd00124a941b88d39045a03540e7834100260a0c1b08458801300840d081b3002e0054321800f006e083c17f8008802f068437c81b2802b068432981b2801f087c7708190801304fc33686670cde122c6c78e371d563ac4754928300ce3fec2568215011e3a940298778800306140d88009002a03640a08517001a008401b82b123161bb47948001028a003c056819124b64b8409091f5015d000606c80090562462c3768f29030a06c400a800102820034010820f043e084c2b2813525c208b42fc919d04360924148812920fd00560ac80d9028200340c08021056206248c586ed1c6e32ac794800f043e084c2ef808704b23e8c29e824305720c8c08b8e08801f051417340098002002401b81b1002a003c00b92c5232e43a40f982a30061005e169821501b2050428b800d004238dc00c91cd01ba129c378812d0e2e007471a8017041605aa00bc5ff0c2a005c71f86fd1c7100760f582330502185471f40198282003414482f704fe177c05284ed0dda1bbc3798f290dba1f947d191990c620ae432181770442)) (q (ReplayFast.packedGroup 3 0x3c0278f4900f9003e00480010366002c010801100be00d401480d90006001491286310a92104c2e9912f0a3e10f416783e900ea014401f804d00b2108c0878038800b02b406384d90016084a001c2bf0003002400080090362000c0ac82bb0042068c19881ca800700840028003034500160048000800700dc0d880210012036428480030386363c853929b063601ac0394003801203640d880bf0a2a031c2848329006e0634010800d001e05e400185df0a6e001406a8013025a042c03086d1050a010479180f7033e3f842e4401388ae45a426680890085003e00480d9036202fc28a80c7001a01c4142803b1e9a) (ReplayFast.packedGroup 2 0x7000200840d9800b0006017c0148035001203640068005244a104c8f891b7238618c42e986df03123c8c0078e1705fe00bc00d820f25be46e49438081045a35c41248076801f000401a802100be002406c80030366002c00291f10dbe3c8c00691b7031200a420985d32386))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29274 : (runProg 6 (evenMask 217) (s29274,get4 s29274 0) p29274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h24 h64 h72 h76 h80 h96 h103 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u80 Z1642 80) 96) 128)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s29274 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4027 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,Z5090,Z970,Z970⟩,⟨Z1947,(R Z5676 u120 120),Z1947,Z1947⟩,⟨Z2796,(R (R Z7112 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z159 12),(R Z4298 u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1171 u24 24),Z5216,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u106 Z2184 106),Z6074,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7536,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z360,(R Z4608 u120 120),Z360,Z360⟩,⟨(R u12 Z1421 12),(R Z5351 u127 127),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2337 45),(R (R Z6480 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3498,Z7745,Z3498,Z3498⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4808 u72 72) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u103 Z1809 103),Z5511,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2577 49),Z6773,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4136,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,(R Z5114 u127 127),Z999,Z999⟩,⟨(R u103 Z2009 103),(R Z5775 u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2907 49),Z7258,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4372,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z5238,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2220,Z6216,Z2220,Z2220⟩,⟨Z3237,Z7606,Z3237,Z3237⟩⟩,⟨⟨Z459,(R (R Z4695 u112 112) u120 120),Z459,Z459⟩,⟨(R u93 Z1498 93),(R Z5406 u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2456 u64 64),Z6540,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3572⟩,⟨⟨Z724,(R (R Z4833 u72 72) u112 112),Z724,Z724⟩,⟨Z1832,(R Z5549 u126 126),Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R Z6832 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4187 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5153 u120 120),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2030,(R (R Z5812 u120 120) u126 126),Z2030,Z2030⟩,⟨(R u124 (R u106 Z2988 106) 124),(R (R Z7338 u24 24) u88 88),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z283,(R Z4462 u126 126),Z283,Z283⟩,⟨Z1341,(R Z5280 u112 112),Z1341,Z1341⟩,⟨(R u12 Z2251 12),Z6352,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3352,(R (R Z7655 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z519 12),(R Z4753 u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5431,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6584,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3645⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4871 u72 72) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R (R Z5586 u126 126) u127 127),Z1853,Z1853⟩,⟨(R u124 Z2674 124),Z6903,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4237 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),(R (R Z5189 u120 120) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5968,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3041,(R (R Z7506 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z317,Z4568,Z317,Z317⟩,⟨Z1376,Z5317,Z1376,Z1376⟩,⟨(R u109 Z2315 109),Z6420,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3452,(R (R Z7683 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z567 12),(R Z4778 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u106 Z1752 106),Z5475,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2530 49),Z6660,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3691⟩,⟨⟨Z930,Z5060,Z930,Z930⟩,⟨Z1870,(R Z5624 u127 127),Z1870,Z1870⟩,⟨Z2750,Z7039,Z2750,Z2750⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4035 u72 72) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z981,(R Z5097 u112 112),Z981,Z981⟩,⟨Z1961,(R Z5694 u120 120),Z1961,Z1961⟩,⟨(R Z2810 u39 39),(R (R Z7176 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z177,Z4318,Z177,Z177⟩,⟨Z1187,(R Z5221 u127 127),Z1187,Z1187⟩,⟨(R u106 Z2188 106),Z6148,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3176,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3176,Z3176⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4619 u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),Z5373,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6500 u92 92),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3506,Z7751,Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4813 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1820,(R Z5517 u120 120),Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R (R Z6806 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3765⟩⟩,⟨⟨⟨Z35,Z4152,Z35,Z35⟩,⟨Z1009,Z5121,Z1009,Z1009⟩,⟨(R u103 Z2013 103),(R (R Z5781 u112 112) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2933 113),Z7310,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z247,(R Z4404 u112 112),Z247,Z247⟩,⟨Z1304,(R Z5245 u126 126),Z1304,Z1304⟩,⟨Z2230,Z6244,Z2230,Z2230⟩,⟨Z3320,(R (R (R Z7636 u24 24) u88 88) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z491,(R (R Z4703 u112 112) u126 126),Z491,Z491⟩,⟨(R u29 Z1507 29),(R (R Z5411 u112 112) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6546,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3591⟩,⟨⟨(R Z748 u16 16),(R Z4843 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1836,(R Z5555 u120 120),Z1836,Z1836⟩,⟨Z2647,Z6841,Z2647,Z2647⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4195,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1070 93),(R Z5160 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2045,(R (R Z5855 u112 112) u126 126),Z2045,Z2045⟩,⟨Z3015,Z7355,Z3015,Z3015⟩⟩,⟨⟨Z293,Z4475,Z293,Z293⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5298 u112 112),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6366,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3384,(R (R Z7661 u24 24) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z551,(R Z4758 u72 72),Z551,Z551⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5438 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6604,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3652⟩,⟨⟨Z905,(R (R Z4889 u72 72) u112 112),Z905,Z905⟩,⟨Z1857,(R Z5596 u126 126),Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z6946,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4248 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z5195,Z1140,Z1140⟩,⟨(R u106 Z2166 106),(R Z5988 u92 92),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u124 Z3080 124),(R (R Z7510 u24 24) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4576 u120 120),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1384,Z5327,Z1384,Z1384⟩,⟨(R u109 Z2319 109),Z6436,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3458,(R Z7692 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4783 u72 72) u127 127),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u106 Z1756 106),(R Z5480 u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2550 113),Z6696,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3722⟩,⟨⟨Z934,(R Z5069 u120 120),Z934,Z934⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5642 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,(R (R Z7083 u24 24) u88 88),Z2770,Z2770⟩,(R Z3979 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4047 u72 72) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z5102,Z986,Z986⟩,⟨Z1969,(R (R Z5700 u112 112) u126 126),Z1969,Z1969⟩,⟨Z2841,Z7206,Z2841,Z2841⟩⟩,⟨⟨(R Z190 u72 72),(R Z4349 u112 112),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1198 u88 88) u95 95),Z5226,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2198,Z6180,Z2198,Z2198⟩,⟨(R Z3182 u64 64),(R (R Z7573 u24 24) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4679 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1476 29),(R Z5380 u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),(R Z6516 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3531,Z7773,Z3531,Z3531⟩⟩,⟨⟨(R Z693 u16 16),(R Z4820 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1824,Z5523,Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4170 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,(R Z5126 u127 127),Z1019,Z1019⟩,⟨(R u103 Z2021 103),(R (R Z5788 u126 126) u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2946,Z7317,Z2946,Z2946⟩⟩,⟨⟨Z261,(R Z4420 u127 127),Z261,Z261⟩,⟨Z1316,(R Z5254 u120 120),Z1316,Z1316⟩,⟨Z2237,Z6260,Z2237,Z2237⟩,⟨Z3327,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4713 u120 120) u126 126),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1564 29),Z5418,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),Z6564,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3620⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R (R Z4848 u72 72) u127 127),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1842,(R Z5573 u120 120),Z1842,Z1842⟩,⟨(R Z2652 u60 60),Z6849,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3829⟩⟩,⟨⟨⟨Z88,Z4207,Z88,Z88⟩,⟨(R u93 Z1083 93),(R Z5178 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2049,(R (R Z5862 u126 126) u127 127),Z2049,Z2049⟩,⟨Z3019,Z7491,Z3019,Z3019⟩⟩,⟨⟨(R Z297 u72 72),(R Z4495 u112 112),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5303 u112 112) u120 120),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2298 45),Z6380,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3392,(R (R Z7668 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z557,(R (R Z4764 u72 72) u120 120),Z557,Z557⟩,⟨Z1725,Z5445,Z1725,Z1725⟩,⟨Z2522,Z6620,Z2522,Z2522⟩,Z3668⟩,⟨⟨Z921,(R (R (R Z4894 u72 72) u112 112) u120 120),Z921,Z921⟩,⟨Z1862,(R Z5612 u112 112),Z1862,Z1862⟩,⟨Z2731,Z6950,Z2731,Z2731⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4258,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1146 u94 94),(R Z5204 u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u106 Z2175 106),Z6004,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u124 Z3086 124),(R Z7516 u92 92),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4587 u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1401,(R Z5335 u112 112),Z1401,Z1401⟩,⟨(R u109 Z2323 109),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3464,Z7733,Z3464,Z3464⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4795 u72 72) u120 120),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R Z1787 u39 39),(R Z5498 u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),(R (R Z6752 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3733⟩,⟨⟨Z954,Z5075,Z954,Z954⟩,⟨(R u109 Z1917 109),(R (R Z5648 u120 120) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2783 u120 120),Z7089,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z5109,Z992,Z992⟩,⟨Z1975,(R (R Z5707 u126 126) u127 127),Z1975,Z1975⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7231 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z194,(R Z4356 u120 120),Z194,Z194⟩,⟨(R u29 Z1255 29),(R Z5233 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2211,Z6196,Z2211,Z2211⟩,⟨(R Z3232 u64 64),Z7589,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4691 u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),(R Z5388 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),Z6533,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3542,Z7780,Z3542,Z3542⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4825 u72 72) u127 127),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1828,(R Z5530 u126 126),Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4175 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5134 u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u103 Z2026 103),(R Z5806 u127 127),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 (R u106 Z2975 106) 124),(R (R Z7334 u24 24) u88 88),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z269,(R Z4452 u112 112),Z269,Z269⟩,⟨Z1323,(R Z5273 u120 120),Z1323,Z1323⟩,⟨Z2241,Z6276,Z2241,Z2241⟩,⟨Z3335,(R (R Z7647 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z512,(R (R Z4720 u120 120) u127 127),Z512,Z512⟩,⟨(R u29 Z1568 29),(R Z5426 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6574,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4864 u72 72) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1847,(R (R Z5579 u112 112) u126 126),Z1847,Z1847⟩,⟨(R u124 Z2663 124),Z6857,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3845⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4220,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1116 u24 24),(R (R Z5183 u112 112) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z5871 u120 120) u126 126) u127 127),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨(R u124 Z3029 124),(R (R Z7502 u24 24) u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z305,(R Z4500 u120 120),Z305,Z305⟩,⟨Z1369,(R (R Z5309 u120 120) u127 127),Z1369,Z1369⟩,⟨(R u45 Z2305 45),(R (R Z6404 u24 24) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3432,(R (R Z7674 u24 24) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z561 u76 76),(R Z4770 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1736 u42 42),(R Z5452 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2526 49),Z6640,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3675⟩,⟨⟨Z925,(R (R (R Z4900 u72 72) u120 120) u127 127),Z925,Z925⟩,⟨Z1866,Z5619,Z1866,Z1866⟩,⟨Z2744,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2744,Z2744⟩,Z3879⟩⟩,⟨⟨⟨Z139,Z4280,Z139,Z139⟩,⟨Z1161,Z5209,Z1161,Z1161⟩,⟨(R u106 Z2180 106),Z6020,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7525,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4602 u112 112),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1408 u92 92) u95 95),Z5346,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨Z2329,(R (R Z6468 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3489,Z7738,Z3489,Z3489⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4800 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u103 Z1796 103),(R (R Z5504 u120 120) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2558 113),(R Z6768 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩,⟨⟨Z962,(R Z5086 u126 126),Z962,Z962⟩,⟨Z1940,(R Z5668 u120 120),Z1940,Z1940⟩,⟨Z2787,(R (R Z7095 u24 24) u88 88),Z2787,Z2787⟩,(R Z4012 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4028 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z971,Z5092,Z971,Z971⟩,⟨Z1948,(R Z5678 u126 126),Z1948,Z1948⟩,⟨Z2802,(R (R Z7113 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z160,(R Z4306 u126 126),Z160,Z160⟩,⟨(R Z1172 u24 24),(R Z5217 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u106 Z2185 106),Z6076,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7546,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z366,(R Z4615 u126 126),Z366,Z366⟩,⟨(R u12 Z1427 12),Z5353,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2338 45),(R (R Z6484 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3501,Z7746,Z3501,Z3501⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4809 u72 72) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1815,Z5512,Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4139,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,Z5115,Z1003,Z1003⟩,⟨(R u103 Z2010 103),(R Z5777 u126 126),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u49 Z2908 49),Z7307,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4400,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5241,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2223,Z6224,Z2223,Z2223⟩,⟨Z3317,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4696 u112 112) u120 120),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R Z5407 u127 127),(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨(R Z2457 u16 16),Z6541,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3575⟩,⟨⟨(R Z745 u16 16),(R (R Z4834 u72 72) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1833,(R Z5550 u127 127),Z1833,Z1833⟩,⟨Z2626,(R Z6833 u92 92),Z2626,Z2626⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4188 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R Z5155 u126 126),Z1042,Z1042⟩,⟨Z2041,(R (R Z5813 u120 120) u127 127),Z2041,Z2041⟩,⟨Z2999,(R (R Z7339 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z290,(R Z4463 u126 126),Z290,Z290⟩,⟨Z1342,(R Z5281 u120 120),Z1342,Z1342⟩,⟨(R u12 Z2260 12),(R (R Z6354 u24 24) u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3372,(R (R Z7656 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z522 12),(R Z4754 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5433,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6588,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4872 u72 72) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1854,Z5588,Z1854,Z1854⟩,⟨(R Z2677 u120 120),(R (R Z6905 u24 24) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4239 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1127,(R (R Z5192 u126 126) u127 127),Z1127,Z1127⟩,⟨(R u109 Z2121 109),Z5976,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3045,(R (R Z7507 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z322 u39 39),(R Z4571 u112 112),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1380,Z5321,Z1380,Z1380⟩,⟨(R u109 Z2316 109),Z6424,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3454,(R Z7688 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4779 u72 72) u112 112),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u106 Z1753 106),(R Z5476 u112 112),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2531 49),Z6664,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3716⟩,⟨⟨Z931,Z5061,Z931,Z931⟩,⟨Z1871,(R Z5638 u112 112),Z1871,Z1871⟩,⟨Z2752,Z7054,Z2752,Z2752⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4036 u72 72) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,(R Z5098 u120 120),Z983,Z983⟩,⟨Z1962,(R Z5696 u126 126),Z1962,Z1962⟩,⟨(R u103 Z2829 103),Z7180,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z183,Z4320,Z183,Z183⟩,⟨Z1193,Z5222,Z1193,Z1193⟩,⟨Z2189,Z6152,Z2189,Z2189⟩,⟨(R Z3179 u64 64),(R (R Z7570 u24 24) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4620 u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),Z5376,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2364 109),(R Z6504 u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3512,Z7752,Z3512,Z3512⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4814 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1821,(R Z5519 u126 126),Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R Z6807 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4155,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1010 u24 24),(R Z5122 u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z2015 103),(R (R Z5782 u112 112) u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2934 113),Z7311,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z249,(R Z4405 u120 120),Z249,Z249⟩,⟨Z1307,(R Z5246 u127 127),Z1307,Z1307⟩,⟨Z2231,(R (R Z6248 u24 24) u88 88),Z2231,Z2231⟩,⟨Z3321,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4704 u112 112) u126 126),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1508 29),(R (R Z5413 u120 120) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6548,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3595⟩,⟨⟨(R u80 Z755 80),(R (R Z4844 u72 72) u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1837,(R Z5557 u126 126),Z1837,Z1837⟩,⟨(R Z2649 u60 60),Z6842,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4196,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1076 93),(R Z5161 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2046,(R (R Z5856 u112 112) u127 127),Z2046,Z2046⟩,⟨Z3016,Z7371,Z3016,Z3016⟩⟩,⟨⟨(R Z294 u72 72),Z4476,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5299 u120 120),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u124 Z2276 124),Z6368,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3385,(R (R Z7662 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z554,(R Z4759 u72 72),Z554,Z554⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5439 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6606,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3656⟩,⟨⟨Z906,(R (R Z4890 u72 72) u120 120),Z906,Z906⟩,⟨Z1858,(R Z5597 u127 127),Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4251 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5198,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u106 Z2171 106),Z5992,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3081 124),(R Z7512 u92 92),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4583 u126 126),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1385,Z5328,Z1385,Z1385⟩,⟨(R u109 Z2320 109),Z6440,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,(R Z7697 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u12 Z575 12),(R Z4785 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1761,(R Z5494 u112 112),Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3724⟩,⟨⟨Z936,(R Z5071 u126 126),Z936,Z936⟩,⟨(R u109 Z1906 109),(R (R Z5643 u112 112) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R Z7084 u92 92),Z2779,Z2779⟩,(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4048 u72 72) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z5103,Z988,Z988⟩,⟨Z1971,(R (R Z5701 u112 112) u127 127),Z1971,Z1971⟩,⟨Z2843,Z7209,Z2843,Z2843⟩⟩,⟨⟨(R Z191 u76 76),(R Z4350 u112 112),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1199 u88 88) u95 95),Z5229,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2199,Z6184,Z2199,Z2199⟩,⟨Z3183,(R (R Z7576 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u1 Z414 1),(R Z4680 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1477 29),(R Z5381 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),(R Z6520 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3536,Z7774,Z3536,Z3536⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4821 u72 72) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R (R Z6821 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4171 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5129,Z1025,Z1025⟩,⟨(R u103 Z2022 103),(R Z5802 u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2953,Z7318,Z2953,Z2953⟩⟩,⟨⟨Z262,Z4435,Z262,Z262⟩,⟨Z1318,(R Z5256 u126 126),Z1318,Z1318⟩,⟨Z2238,Z6264,Z2238,Z2238⟩,⟨Z3328,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4716 u120 120) u126 126),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1565 29),Z5419,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2505 49),Z6570,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R Z4859 u72 72),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨Z1844,(R Z5575 u126 126),Z1844,Z1844⟩,⟨(R Z2653 u60 60),Z6850,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4215,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R Z5179 u120 120),Z1095,Z1095⟩,⟨Z2050,(R (R (R Z5864 u112 112) u120 120) u126 126),Z2050,Z2050⟩,⟨(R Z3021 u60 60),Z7494,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4496 u112 112),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1360,(R (R Z5305 u112 112) u126 126),Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z6384,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3393,(R (R Z7669 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z558,(R (R Z4766 u72 72) u126 126),Z558,Z558⟩,⟨(R Z1733 u42 42),Z5448,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2523 49),Z6624,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3670⟩,⟨⟨Z922,(R (R (R Z4896 u72 72) u112 112) u126 126),Z922,Z922⟩,⟨Z1863,(R Z5613 u120 120),Z1863,Z1863⟩,⟨Z2734,Z6952,Z2734,Z2734⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4273,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5206 u126 126),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u106 Z2176 106),Z6008,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7520 u92 92),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z343,(R Z4588 u127 127),Z343,Z343⟩,⟨Z1402,(R Z5336 u120 120),Z1402,Z1402⟩,⟨(R u109 Z2325 109),(R (R Z6456 u24 24) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3465,Z7734,Z3465,Z3465⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4797 u72 72) u126 126),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1788 u39 39),(R (R Z5499 u112 112) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6753 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3735⟩,⟨⟨Z958,Z5078,Z958,Z958⟩,⟨Z1924,(R (R Z5649 u120 120) u127 127),Z1924,Z1924⟩,⟨(R (R Z2784 u120 120) u126 126),Z7091,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,(R Z3996 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,(R Z5110 u112 112),Z993,Z993⟩,⟨Z1976,(R Z5756 u112 112),Z1976,Z1976⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7233 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4364 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1278,(R Z5234 u127 127),Z1278,Z1278⟩,⟨Z2212,Z6200,Z2212,Z2212⟩,⟨(R Z3233 u64 64),Z7590,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4692 u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),(R Z5389 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6534,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3559,Z7803,Z3559,Z3559⟩⟩,⟨⟨(R u80 Z712 80),(R Z4828 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1829,(R Z5531 u127 127),Z1829,Z1829⟩,⟨(R u113 Z2614 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4176 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),(R Z5136 u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2027 103),(R (R Z5807 u112 112) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 Z2976 124),(R (R Z7335 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z270,(R Z4454 u120 120),Z270,Z270⟩,⟨Z1327,(R Z5275 u126 126),Z1327,Z1327⟩,⟨Z2242,Z6280,Z2242,Z2242⟩,⟨Z3337,(R (R Z7648 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4731 u126 126) u127 127),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1569 29),(R Z5427 u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),Z6576,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3641⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4866 u72 72) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1848,(R (R Z5580 u112 112) u127 127),Z1848,Z1848⟩,⟨(R u124 Z2668 124),Z6863,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4231,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1117 u24 24),(R (R Z5185 u112 112) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2083,Z5930,Z2083,Z2083⟩,⟨(R u124 Z3033 124),(R (R Z7503 u24 24) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z306,(R Z4507 u126 126),Z306,Z306⟩,⟨Z1370,(R (R Z5312 u126 126) u127 127),Z1370,Z1370⟩,⟨(R u45 Z2312 45),(R Z6408 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3433,(R (R Z7678 u24 24) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z562 u76 76),(R Z4771 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1737 u42 42),(R Z5453 u127 127),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2527 49),Z6644,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3677⟩,⟨⟨Z926,(R (R (R Z4903 u72 72) u126 126) u127 127),Z926,Z926⟩,⟨Z1867,(R Z5620 u112 112),Z1867,Z1867⟩,⟨Z2745,(R (R Z6974 u24 24) u88 88),Z2745,Z2745⟩,Z3880⟩⟩,⟨⟨⟨Z141,(R Z4294 u112 112),Z141,Z141⟩,⟨Z1167,Z5210,Z1167,Z1167⟩,⟨(R u106 Z2181 106),Z6024,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7529,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4603 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z5347 u112 112),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u45 Z2331 45),(R (R Z6472 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3493,Z7739,Z3493,Z3493⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4801 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u103 Z1797 103),(R (R Z5505 u120 120) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2574,Z6769,Z2574,Z2574⟩,Z3758⟩,⟨⟨Z967,(R Z5087 u127 127),Z967,Z967⟩,⟨Z1943,(R Z5670 u126 126),Z1943,Z1943⟩,⟨Z2789,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2789,Z2789⟩,(R Z4015 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4031 u72 72) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z979,Z5093,Z979,Z979⟩,⟨Z1950,(R Z5679 u127 127),Z1950,Z1950⟩,⟨Z2805,(R (R Z7116 u24 24) u88 88),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z161 12),(R Z4309 u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1173 u24 24),(R Z5218 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u106 Z2186 106),Z6116,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7550,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4616 u126 126),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z5358 u112 112),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 Z2339 45),(R (R Z6488 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3503,Z7748,Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4811 u72 72) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1818,Z5515,Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R Z6795 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4143,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z5117,Z1004,Z1004⟩,⟨(R u103 Z2011 103),(R Z5778 u127 127),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2921 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4402 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),(R Z5242 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2224,Z6228,Z2224,Z2224⟩,⟨Z3318,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4701 u112 112) u126 126),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1505 29),(R (R Z5408 u112 112) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6542,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3585⟩,⟨⟨(R Z746 u16 16),(R (R Z4836 u72 72) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1834,Z5553,Z1834,Z1834⟩,⟨Z2628,Z6839,Z2628,Z2628⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4190,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R Z5156 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2043,(R (R Z5816 u126 126) u127 127),Z2043,Z2043⟩,⟨Z3011,(R (R Z7341 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z291,(R Z4465 u127 127),Z291,Z291⟩,⟨Z1343,(R Z5283 u126 126),Z1343,Z1343⟩,⟨(R (R Z2263 u42 42) u60 60),(R (R Z6356 u24 24) u88 88),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3375,(R (R Z7658 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z531,(R Z4755 u72 72),Z531,Z531⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6592,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3649⟩,⟨⟨Z883,(R (R Z4874 u72 72) u126 126),Z883,Z883⟩,⟨Z1855,Z5592,Z1855,Z1855⟩,⟨(R u49 Z2682 49),Z6918,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4240 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z5193,Z1128,Z1128⟩,⟨(R u109 Z2122 109),Z5980,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3051 u127 127),(R (R Z7508 u24 24) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4572 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1381,(R Z5322 u112 112),Z1381,Z1381⟩,⟨(R u109 Z2317 109),Z6428,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3455,(R Z7689 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4780 u72 72) u120 120),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1754,(R Z5477 u120 120),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z6668,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3718⟩,⟨⟨Z932,Z5064,Z932,Z932⟩,⟨(R u45 Z1880 45),(R Z5639 u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2754,(R (R Z7056 u24 24) u88 88),Z2754,Z2754⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4043 u72 72) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,(R Z5100 u126 126),Z984,Z984⟩,⟨Z1963,(R Z5697 u127 127),Z1963,Z1963⟩,⟨(R u103 Z2832 103),(R (R Z7203 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4332,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1195 u88 88) u95 95),Z5223,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2196,Z6160,Z2196,Z2196⟩,⟨(R Z3180 u64 64),(R (R Z7571 u24 24) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4675 u112 112),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R Z5377 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,(R Z6508 u92 92),Z2382,Z2382⟩,⟨Z3527,Z7769,Z3527,Z3527⟩⟩,⟨⟨Z671,(R Z4816 u72 72),Z671,Z671⟩,⟨Z1822,(R Z5520 u127 127),Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6811,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4156,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1015 u24 24),(R Z5123 u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z2016 103),(R (R Z5784 u120 120) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2939 113),Z7314,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z250,(R Z4408 u120 120),Z250,Z250⟩,⟨Z1309,Z5249,Z1309,Z1309⟩,⟨Z2235,(R Z6252 u92 92),Z2235,Z2235⟩,⟨Z3325,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4707 u112 112) u127 127),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1509 29),(R (R Z5414 u120 120) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z6552,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3596⟩,⟨⟨(R u80 Z757 80),(R (R Z4845 u72 72) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1838,(R Z5558 u127 127),Z1838,Z1838⟩,⟨(R Z2650 u60 60),Z6846,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4200,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1077 93),(R Z5163 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2047,(R (R Z5858 u120 120) u126 126),Z2047,Z2047⟩,⟨Z3017,(R (R Z7489 u24 24) u88 88),Z3017,Z3017⟩⟩,⟨⟨(R Z295 u72 72),Z4479,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5301 u126 126),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6376,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3388,(R (R Z7663 u24 24) u88 88),Z3388,Z3388⟩⟩,⟨⟨Z555,(R Z4762 u72 72),Z555,Z555⟩,⟨Z1712,(R Z5441 u126 126),Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6608,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3661⟩,⟨⟨Z907,(R (R Z4892 u72 72) u126 126),Z907,Z907⟩,⟨Z1859,Z5608,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z6948 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4252 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5199,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u106 Z2172 106),Z5996,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7513 u92 92),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z340,(R Z4584 u126 126),Z340,Z340⟩,⟨Z1386,Z5330,Z1386,Z1386⟩,⟨(R u109 Z2321 109),Z6444,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R Z7698 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u12 Z579 12),(R Z4789 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1765,(R Z5495 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6732,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3726⟩,⟨⟨Z941,(R Z5072 u127 127),Z941,Z941⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5645 u112 112) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7085,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,(R Z3983 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4123,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z5105,Z989,Z989⟩,⟨Z1972,(R (R Z5703 u120 120) u126 126),Z1972,Z1972⟩,⟨Z2846,Z7220,Z2846,Z2846⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4351 u112 112),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1200 u95 95),(R Z5230 u112 112),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2209,(R (R Z6188 u24 24) u88 88),Z2209,Z2209⟩,⟨Z3228,(R Z7581 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z434 65),(R Z4687 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),(R Z5385 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),(R Z6524 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3538,Z7776,Z3538,Z3538⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4822 u72 72) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1826,(R Z5527 u112 112),Z1826,Z1826⟩,⟨(R u113 Z2605 113),(R (R Z6822 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4172 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,Z5132,Z1031,Z1031⟩,⟨(R u103 Z2024 103),(R Z5803 u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2964,(R (R Z7320 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨Z263,Z4436,Z263,Z263⟩,⟨Z1321,(R Z5257 u127 127),Z1321,Z1321⟩,⟨Z2239,Z6268,Z2239,Z2239⟩,⟨Z3331,(R (R Z7644 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4717 u120 120) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1566 29),Z5422,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z6572,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4862 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1845,(R Z5576 u127 127),Z1845,Z1845⟩,⟨(R Z2654 u60 60),Z6851,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4216,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,(R Z5181 u126 126),Z1101,Z1101⟩,⟨(R Z2051 u39 39),(R (R (R Z5865 u112 112) u120 120) u127 127),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z3023 u60 60),Z7495,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z300,(R Z4497 u120 120),Z300,Z300⟩,⟨Z1362,(R (R Z5306 u112 112) u127 127),Z1362,Z1362⟩,⟨(R u45 Z2303 45),Z6392,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3395,(R (R Z7671 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4767 u72 72) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1734 u42 42),(R Z5449 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2524 49),Z6632,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3671⟩,⟨⟨Z923,(R (R (R Z4897 u72 72) u112 112) u127 127),Z923,Z923⟩,⟨Z1864,(R Z5615 u126 126),Z1864,Z1864⟩,⟨Z2736,Z6953,Z2736,Z2736⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4277,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R Z5207 u127 127),Z1148,Z1148⟩,⟨(R u106 Z2177 106),Z6012,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7522,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u103 Z344 103),Z4599,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1406,Z5340,Z1406,Z1406⟩,⟨(R u109 Z2326 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,Z7735,Z3467,Z3467⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4798 u72 72) u127 127),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1789,(R (R Z5501 u112 112) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6756,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3739⟩,⟨⟨Z959,(R Z5083 u112 112),Z959,Z959⟩,⟨Z1936,(R (R Z5652 u126 126) u127 127),Z1936,Z1936⟩,⟨(R Z2785 u126 126),Z7092,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4003 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4132,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,(R Z5111 u120 120),Z997,Z997⟩,⟨(R u103 Z2004 103),(R Z5757 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2895 49),(R Z7240 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4365 u127 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1281 93),Z5235,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2214,Z6208,Z2214,Z2214⟩,⟨(R Z3234 u64 64),Z7597,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4693 u112 112) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),(R Z5403 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6536,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3564,Z7805,Z3564,Z3564⟩⟩,⟨⟨Z715,(R Z4829 u72 72),Z715,Z715⟩,⟨Z1830,(R Z5546 u112 112),Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R Z6830 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4183 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1039 u92 92),(R Z5137 u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2028 103),(R (R Z5809 u112 112) u126 126),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 (R u106 Z2986 106) 124),(R (R Z7336 u24 24) u88 88),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z281,(R Z4455 u120 120),Z281,Z281⟩,⟨Z1328,(R Z5276 u127 127),Z1328,Z1328⟩,⟨Z2247,Z6284,Z2247,Z2247⟩,⟨Z3341,(R (R Z7652 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4732 u126 126) u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5429 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4867 u72 72) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R (R Z5582 u120 120) u126 126),Z1849,Z1849⟩,⟨(R u124 Z2669 124),Z6864,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4235 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1118 u24 24),(R (R Z5186 u112 112) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5956,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u124 Z3034 124),(R (R Z7504 u24 24) u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z308,Z4556,Z308,Z308⟩,⟨Z1374,Z5314,Z1374,Z1374⟩,⟨(R u109 Z2313 109),Z6412,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R (R Z7679 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z563 u76 76),(R Z4774 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u106 Z1749 106),(R Z5468 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2528 49),Z6648,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3689⟩,⟨⟨Z927,Z5058,Z927,Z927⟩,⟨Z1868,(R Z5621 u120 120),Z1868,Z1868⟩,⟨Z2748,(R (R Z6975 u24 24) u88 88),Z2748,Z2748⟩,Z3881⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4295 u112 112),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1169 u24 24),Z5212,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u106 Z2182 106),(R (R Z6056 u24 24) u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3105,Z7532,Z3105,Z3105⟩⟩,⟨⟨Z354,(R Z4604 u112 112),Z354,Z354⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z5348 u120 120),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u45 Z2332 45),(R (R Z6473 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3495,Z7741,Z3495,Z3495⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4804 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u103 Z1798 103),(R (R Z5508 u126 126) u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2575,Z6770,Z2575,Z2575⟩,Z3759⟩,⟨⟨Z968,Z5088,Z968,Z968⟩,⟨Z1945,(R Z5671 u127 127),Z1945,Z1945⟩,⟨Z2792,(R (R Z7110 u24 24) u88 88),Z2792,Z2792⟩,(R Z4016 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4032 u72 72) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z980,Z5096,Z980,Z980⟩,⟨Z1951,(R Z5693 u112 112),Z1951,Z1951⟩,⟨Z2809,Z7131,Z2809,Z2809⟩⟩,⟨⟨Z164,(R Z4310 u127 127),Z164,Z164⟩,⟨Z1186,(R Z5220 u126 126),Z1186,Z1186⟩,⟨(R u106 Z2187 106),(R (R Z6124 u24 24) u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3175,Z7562,Z3175,Z3175⟩⟩,⟨⟨(R Z375 u16 16),(R Z4617 u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5362 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6496 u92 92),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3505,Z7749,Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4812 u72 72) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1819,(R Z5516 u112 112),Z1819,Z1819⟩,⟨(R u49 Z2586 49),Z6799,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4151,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,Z5118,Z1005,Z1005⟩,⟨(R u103 Z2012 103),(R (R Z5779 u112 112) u120 120),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2928 113),(R Z7309 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z244,(R Z4403 u112 112),Z244,Z244⟩,⟨(R u93 Z1299 93),(R Z5243 u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2225,Z6240,Z2225,Z2225⟩,⟨Z3319,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4702 u112 112) u126 126),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1506 29),(R (R Z5410 u112 112) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6544,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3589⟩,⟨⟨(R Z747 u16 16),(R (R Z4837 u72 72) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1835,(R Z5554 u112 112),Z1835,Z1835⟩,⟨Z2641,Z6840,Z2641,Z2641⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4191,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),Z5159,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2044,(R (R Z5853 u112 112) u120 120),Z2044,Z2044⟩,⟨Z3012,(R Z7345 u92 92),Z3012,Z3012⟩⟩,⟨⟨Z292,(R Z4468 u127 127),Z292,Z292⟩,⟨Z1353,(R Z5284 u127 127),Z1353,Z1353⟩,⟨(R u106 Z2270 106),(R Z6360 u92 92),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3382,(R (R Z7660 u24 24) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z550,(R Z4756 u72 72),Z550,Z550⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5437,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6596,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3651⟩,⟨⟨Z894,(R (R Z4875 u72 72) u127 127),Z894,Z894⟩,⟨Z1856,(R Z5593 u112 112),Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R (R Z6920 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4247 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,Z5194,Z1131,Z1131⟩,⟨(R u106 Z2164 106),(R (R Z5984 u24 24) u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7509 u24 24) u88 88),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z324 u39 39),(R Z4575 u120 120),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1383,(R Z5326 u127 127),Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6432,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3456,(R Z7690 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4782 u72 72) u126 126),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u106 Z1755 106),(R Z5479 u126 126),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2549 113),Z6680,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3719⟩,⟨⟨Z933,(R Z5068 u112 112),Z933,Z933⟩,⟨(R Z1894 u39 39),(R Z5641 u126 126),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2757,Z7082,Z2757,Z2757⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4044 u72 72) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,(R Z5101 u127 127),Z985,Z985⟩,⟨Z1966,(R (R Z5698 u112 112) u120 120),Z1966,Z1966⟩,⟨(R (R Z2835 u120 120) u127 127),Z7205,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4336,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1196 u88 88) u95 95),Z5225,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2197,Z6172,Z2197,Z2197⟩,⟨(R Z3181 u64 64),(R (R Z7572 u24 24) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z406,(R Z4676 u112 112),Z406,Z406⟩,⟨(R u29 Z1475 29),(R Z5378 u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),(R Z6512 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3528,Z7770,Z3528,Z3528⟩⟩,⟨⟨(R Z692 u16 16),(R Z4817 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1823,Z5522,Z1823,Z1823⟩,⟨(R u49 Z2591 49),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4167,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R Z5125 u126 126),Z1018,Z1018⟩,⟨(R u103 Z2020 103),(R (R Z5785 u120 120) u127 127),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2942,Z7316,Z2942,Z2942⟩⟩,⟨⟨Z259,(R Z4416 u126 126),Z259,Z259⟩,⟨Z1311,(R Z5253 u112 112),Z1311,Z1311⟩,⟨Z2236,Z6256,Z2236,Z2236⟩,⟨Z3326,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z502,(R (R Z4708 u112 112) u127 127),Z502,Z502⟩,⟨(R u29 Z1510 29),(R (R Z5417 u126 126) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2492 49),Z6560,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3613⟩,⟨⟨(R Z776 u95 95),(R (R Z4847 u72 72) u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1840,(R Z5572 u112 112),Z1840,Z1840⟩,⟨Z2651,Z6848,Z2651,Z2651⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4203,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1082 93),(R Z5164 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2048,(R (R Z5859 u120 120) u127 127),Z2048,Z2048⟩,⟨Z3018,(R Z7490 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z296 u72 72),(R Z4494 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1358 u94 94),(R Z5302 u127 127),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2297 45),Z6378,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3390,(R (R Z7667 u24 24) u88 88),Z3390,Z3390⟩⟩,⟨⟨Z556,(R (R Z4763 u72 72) u112 112),Z556,Z556⟩,⟨Z1724,(R Z5442 u127 127),Z1724,Z1724⟩,⟨(R u113 Z2521 113),Z6612,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3665⟩,⟨⟨Z920,(R (R Z4893 u72 72) u127 127),Z920,Z920⟩,⟨Z1860,Z5611,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6949,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4254,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5203 u112 112),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u106 Z2173 106),Z6000,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7515 u92 92),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4585 u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1400,Z5334,Z1400,Z1400⟩,⟨(R u109 Z2322 109),(R (R (R Z6449 u24 24) u88 88) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,(R Z7706 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4794 u72 72) u112 112),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1786 u39 39),(R Z5497 u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2553 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3729⟩,⟨⟨Z953,Z5073,Z953,Z953⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5646 u112 112) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7086,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4124,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,Z5106,Z991,Z991⟩,⟨Z1974,(R (R Z5704 u120 120) u127 127),Z1974,Z1974⟩,⟨Z2852,(R (R (R Z7227 u24 24) u88 88) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4352 u112 112),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1254,(R Z5231 u120 120),Z1254,Z1254⟩,⟨Z2210,(R Z6192 u92 92),Z2210,Z2210⟩,⟨Z3229,Z7588,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z440 65),(R Z4688 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),(R Z5386 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R Z6528 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3540,Z7779,Z3540,Z3540⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4824 u72 72) u126 126),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1827,(R Z5528 u120 120),Z1827,Z1827⟩,⟨(R u113 Z2612 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4173 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5133 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 Z2025 103),(R Z5805 u126 126),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R (R Z7332 u24 24) u88 88) u92 92),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z267,(R Z4451 u112 112),Z267,Z267⟩,⟨Z1322,(R Z5272 u112 112),Z1322,Z1322⟩,⟨Z2240,Z6272,Z2240,Z2240⟩,⟨Z3333,(R (R Z7645 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4719 u120 120) u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1567 29),Z5425,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6573,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4863 u72 72) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1846,(R (R Z5577 u112 112) u120 120),Z1846,Z1846⟩,⟨(R u124 Z2662 124),Z6856,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4219,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R Z5182 u127 127),Z1114,Z1114⟩,⟨(R u103 Z2057 103),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z3028 124),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z302,(R Z4499 u120 120),Z302,Z302⟩,⟨Z1368,(R (R Z5308 u120 120) u126 126),Z1368,Z1368⟩,⟨(R u45 Z2304 45),Z6396,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3399,(R (R Z7673 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z560 u76 76),(R Z4769 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1735,(R Z5450 u120 120),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6636,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3672⟩,⟨⟨Z924,(R (R (R Z4899 u72 72) u120 120) u126 126),Z924,Z924⟩,⟨Z1865,(R Z5616 u127 127),Z1865,Z1865⟩,⟨Z2743,Z6957,Z2743,Z2743⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4278,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z5208,Z1160,Z1160⟩,⟨(R u106 Z2178 106),Z6016,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u124 Z3092 124),Z7524,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4600,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1407 u92 92) u95 95),Z5342,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u109 Z2328 109),(R (R Z6464 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3488,Z7736,Z3488,Z3488⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4799 u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1791 u39 39),(R (R Z5502 u112 112) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),(R (R Z6767 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3741⟩,⟨⟨Z960,(R Z5084 u120 120),Z960,Z960⟩,⟨Z1937,(R Z5667 u112 112),Z1937,Z1937⟩,⟨(R (R Z2786 u120 120) u126 126),Z7093,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,(R Z4011 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4135,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R Z5113 u126 126),Z998,Z998⟩,⟨(R u103 Z2008 103),(R Z5774 u112 112),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u49 Z2901 49),Z7250,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4368 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5237,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2217,Z6212,Z2217,Z2217⟩,⟨(R Z3235 u64 64),Z7598,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z455,(R (R Z4694 u112 112) u120 120),Z455,Z455⟩,⟨(R u93 Z1497 93),(R Z5404 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6538,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3566,Z7806,Z3566,Z3566⟩⟩,⟨⟨(R Z722 u94 94),(R Z4832 u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1831,(R Z5547 u120 120),Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R Z6831 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4184 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5152 u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2029 103),(R (R Z5810 u112 112) u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z2987 124),(R (R Z7337 u24 24) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z282,(R Z4456 u120 120),Z282,Z282⟩,⟨Z1330,Z5279,Z1330,Z1330⟩,⟨(R u12 Z2249 12),Z6288,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3351,(R (R Z7653 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z518 12),(R Z4751 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5430 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6580,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4870 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,(R (R Z5583 u120 120) u127 127),Z1851,Z1851⟩,⟨Z2670,(R (R Z6889 u24 24) u88 88),Z2670,Z2670⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4236 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),(R (R Z5188 u120 120) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5964,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u124 Z3035 124),(R (R Z7505 u24 24) u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z314,Z4567,Z314,Z314⟩,⟨Z1375,Z5315,Z1375,Z1375⟩,⟨(R u109 Z2314 109),Z6416,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3451,(R (R Z7680 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z564,(R Z4775 u72 72),Z564,Z564⟩,⟨Z1751,(R Z5472 u127 127),Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z6656,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3690⟩,⟨⟨Z929,Z5059,Z929,Z929⟩,⟨Z1869,(R Z5623 u126 126),Z1869,Z1869⟩,⟨Z2749,(R (R Z6977 u24 24) u88 88),Z2749,Z2749⟩,Z3882⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4296 u112 112),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1170 u24 24),Z5213,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u106 Z2183 106),(R Z6060 u92 92),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7533,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z357,(R Z4607 u120 120),Z357,Z357⟩,⟨(R u12 Z1416 12),(R Z5350 u126 126),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2333 45),(R (R Z6476 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3496,Z7742,Z3496,Z3496⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4807 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u103 Z1808 103),Z5509,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2576 49),Z6771,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3760⟩,⟨⟨Z969,Z5089,Z969,Z969⟩,⟨Z1946,(R Z5675 u112 112),Z1946,Z1946⟩,⟨Z2794,(R (R Z7111 u24 24) u88 88),Z2794,Z2794⟩,(R Z4025 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29274 ok29274)
