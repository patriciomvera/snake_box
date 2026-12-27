import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s36040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16040943791) (lf 747678904554356756) (lf 57349)) (node (lf 7896026205551489900690) (lf 3441023) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 6936804533563976614036) (lf 7084360455804573614104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396644407632368042000) (lf 85221547048972) (lf 12396644407632368042000) (lf 12396644407632368042000))) (node (node (lf 13356032135) (lf 1040507) (lf 1098968476816801824) (lf 13356032135)) (node (lf 18144022421519) (lf 810737553727979550) (lf 18144022421519) (lf 18144022421519)) (node (lf 499755) (lf 8265060165114212745244) (lf 499755) (lf 499755)) (node (lf 9076798002144061472918) (lf 90170355744804) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 25839664226315) (lf 3490077) (lf 7969822192339821985828) (lf 25839664226315)) (node (lf 1035927981061849222) (lf 1008911880586788928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115624304824) (lf 7896107278036934131756) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820749) (lf 1108004263508508699) (lf 6241820749) (lf 6241820749))) (node (node (lf 1220629) (lf 3293511) (lf 8560262136579375169606) (lf 1220629)) (node (lf 61026184060943) (lf 7084324422609508073488) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502125765) (lf 963870384271835190) (lf 119310502125765) (lf 119310502125765)) (node (lf 6778560549) (lf 1044912086343483404) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 1204363) (lf 16577880243) (lf 8560027921910960783380) (lf 1204363)) (node (lf 31337759285257) (lf 918813493921341456) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 864774699795087384) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135043605) (lf 1062934733740933134) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 7379382255801213173892) (lf 3195139) (lf 882806686598234144) (lf 7379382255801213173892)) (node (lf 53328528793629) (lf 107212987940894) (lf 53328528793629) (lf 53328528793629)) (node (lf 1564843) (lf 6715425577628246376478) (lf 1564843) (lf 1564843)) (node (lf 5973385289) (lf 91269867634726) (lf 5973385289) (lf 5973385289))) (node (node (lf 11745239183) (lf 3260711) (lf 1044925280483409956) (lf 11745239183)) (node (lf 7046897701) (lf 1008918479804039244) (lf 7046897701) (lf 7046897701)) (node (lf 97926681115943860034904130) (lf 7084369475098456277038) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510338079) (lf 74770012176392) (lf 6510338079) (lf 6510338079))) (node (node (lf 117110136283283) (lf 3473749) (lf 117110136283283) (lf 117110136283283)) (node (lf 1071961176664260750) (lf 819734305474789392) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7181279307) (lf 1008911878103760960) (lf 7181279307) (lf 7181279307)) (node (lf 7986864231) (lf 76971183046668) (lf 7986864231) (lf 7986864231)))) (node (node (node (lf 4630814725) (lf 7986798679) (lf 9076770943156391444500) (lf 4630814725)) (node (lf 119309428007063) (lf 819744752580083736) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515577) (lf 7526983236581629083676) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 1107970730417373204) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 1155085) (lf 3326217) (lf 129749620490272) (lf 1155085)) (node (lf 53330676293649) (lf 963865988708352046) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685058221) (lf 7822320294045380313118) (lf 12685058221) (lf 12685058221)) (node (lf 119311307448473) (lf 882806692436803640) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 26940249612303) (lf 3375413) (lf 1044926379994775590) (lf 26940249612303)) (node (lf 15772016811) (lf 123153758814275) (lf 15772016811) (lf 15772016811)) (node (lf 12027664485213765386246) (lf 1008901982499110958) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6510223393) (lf 828737101985349640) (lf 6510223393) (lf 6510223393))) (node (node (lf 1237015) (lf 3539291) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 8265096187314162008080) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114947084) (lf 1008922873220038740) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 860233) (lf 1107963581577822222) (lf 860233) (lf 860233)))) (node (node (node (lf 4764803079) (lf 974937) (lf 747680004737122326) (lf 4764803079)) (node (lf 1269899) (lf 819744752848519196) (lf 1269899) (lf 1269899)) (node (lf 3825639449) (lf 8264952078723155656732) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038389123694614) (lf 107756703186971) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 86321394720901) (lf 3195157) (lf 8707610890496253411364) (lf 86321394720901)) (node (lf 125906229436549) (lf 900827140072210486) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341855) (lf 8264925065921484406828) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608356753915930) (lf 1044942876092203076) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 82209907429036952849055752) (lf 3350935) (lf 1108015258624950320) (lf 82209907429036952849055752)) (node (lf 90673421238059478307602444) (lf 7084252365015470014480) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933703852103) (lf 954862085505450036) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876163) (lf 9076861008551869251592) (lf 1876163) (lf 1876163))) (node (node (lf 118207768879251) (lf 3244399) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 7084261376612771282968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040648847) (lf 1062934733338279944) (lf 16040648847) (lf 16040648847)) (node (lf 15906726061) (lf 7969822180245194080270) (lf 15906726061) (lf 15906726061))))) (node (node (node (node (lf 155659) (lf 16040911023) (lf 891794094777696276) (lf 155659)) (node (lf 1253401) (lf 684626310546522128) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 7896017195049270280216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102158438002440724053245970) (lf 1062934733606715404) (lf 102158438002440724053245970) (lf 102158438002440724053245970))) (node (node (lf 40133852274697) (lf 16376496316) (lf 91264834125856) (lf 40133852274697)) (node (lf 86441664234464075638292494) (lf 878307491057238046) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516139) (lf 954848891365916700) (lf 516139) (lf 516139)) (node (lf 48934106603593) (lf 882795697320525860) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 81604190059559036492267526) (lf 3440927) (lf 7305793448880598712356) (lf 81604190059559036492267526)) (node (lf 2617548809) (lf 105564056043584) (lf 2617548809) (lf 2617548809)) (node (lf 565315) (lf 7896125292435443646508) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 1108015261108060268) (lf 15101305037) (lf 15101305037))) (node (node (lf 46731190542357) (lf 3391821) (lf 9076861052532334362712) (lf 46731190542357)) (node (lf 91277957943850287122169894) (lf 8264916043329066860560) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119310502125705) (lf 7896107289032050409536) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 738667307924226060) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 1597587) (lf 7852564533) (lf 9002758786880050085908) (lf 1597587)) (node (lf 48932092911641) (lf 1008885487811190800) (lf 48932092911641) (lf 48932092911641)) (node (lf 135802505339063) (lf 900803496814116888) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974708232082422267924) (lf 738675560972320788) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 900803498022609028) (lf 3293443) (lf 1044936275599491104) (lf 900803498022609028)) (node (lf 35736342749201) (lf 900827139401121836) (lf 35736342749201) (lf 35736342749201)) (node (lf 1400987) (lf 8264952079822667284510) (lf 1400987) (lf 1400987)) (node (lf 53332287234073) (lf 1071947981182058534) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 96217938911367) (lf 3424553) (lf 1107975676206120996) (lf 96217938911367)) (node (lf 7046832137) (lf 112163273293900) (lf 7046832137) (lf 7046832137)) (node (lf 97926681115943859833552900) (lf 7527136368864564609070) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321431) (lf 972852292208558088) (lf 15101321431) (lf 15101321431))) (node (node (lf 99516071190661) (lf 3408215) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416622125) (lf 8265006115321614434320) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925323) (lf 7896161336625625464904) (lf 1925323) (lf 1925323)) (node (lf 16040927463) (lf 828739302619283468) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 13221568645) (lf 135805995245751) (lf 891795194289324054) (lf 13221568645)) (node (lf 119309428007049) (lf 954852741401444376) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655861) (lf 711654511487467548) (lf 3825655861) (lf 3825655861)) (node (lf 9003002017000365523092) (lf 85222217875478) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 42333143965709) (lf 3195149) (lf 1108004263508508704) (lf 42333143965709)) (node (lf 303139) (lf 95668451393582) (lf 303139) (lf 303139)) (node (lf 1548461) (lf 7822338308443889827870) (lf 1548461) (lf 1548461)) (node (lf 1008925627905638552) (lf 972878682836893752) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 26939175837705) (lf 3506485) (lf 7969876236634862157862) (lf 26939175837705)) (node (lf 26941055131661) (lf 6346364587667236257808) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430052551) (lf 819754096684089396) (lf 14430052551) (lf 14430052551)) (node (lf 123709958095064) (lf 1107960283043069960) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 30238650343447) (lf 3473761) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 1008885489824694288) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 698140414741495816) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 7231862345302922264590) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 2617434119) (lf 7986683961) (lf 1107967979624464406) (lf 2617434119)) (node (lf 85837127537679366701088780) (lf 878307490923020316) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 466969) (lf 7896026204447548293148) (lf 466969) (lf 466969)) (node (lf 122610110881943) (lf 108862053597216) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 112710479126669) (lf 3227927) (lf 882795691481890852) (lf 112710479126669)) (node (lf 1026919682161262724) (lf 1008906378532012067) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819292335) (lf 7822230229749414133804) (lf 12819292335) (lf 12819292335)) (node (lf 1810587) (lf 1107993270875504708) (lf 1810587) (lf 1810587))) (node (node (lf 79724123619464) (lf 3473729) (lf 9076861034940148318264) (lf 79724123619464)) (node (lf 103915460010125) (lf 702640715162943504) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964745) (lf 7896071254737473241142) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892515) (lf 6051198665889813790732) (lf 1892515) (lf 1892515))) (node (node (lf 100615582834823) (lf 3482023) (lf 100615582834823) (lf 100615582834823)) (node (lf 93091568025198314593222676) (lf 8264852997332330070040) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130856783528078) (lf 698139315498287116) (lf 130856783528078) (lf 130856783528078)) (node (lf 1941709) (lf 1107963581578215438) (lf 1941709) (lf 1941709))))) (node (node (node (node (lf 1138821) (lf 15973843176) (lf 1107966880112705556) (lf 1138821)) (node (lf 48929945346069) (lf 711647910458277904) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424767508519) (lf 7379517368183718068248) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 1107962482402443276) (lf 16309215443) (lf 16309215443))) (node (node (lf 84122371432583) (lf 8523800687) (lf 101158828245024) (lf 84122371432583)) (node (lf 855771350710796430) (lf 918821190502998046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007667) (lf 7084324430306089467934) (lf 1007667) (lf 1007667)) (node (lf 6510288983) (lf 1044925283906158628) (lf 6510288983) (lf 6510288983))) (node (node (lf 87420906365067) (lf 3178785) (lf 891802891542118436) (lf 87420906365067)) (node (lf 7046832167) (lf 918844288233209928) (lf 7046832167) (lf 7046832167)) (node (lf 1614019) (lf 8265096202707324796972) (lf 1614019) (lf 1614019)) (node (lf 1810645) (lf 8559919828922833928200) (lf 1810645) (lf 1810645))) (node (node (lf 83418980732527781374738436) (lf 3178833) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403384971431) (lf 8264925050528321617936) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 7896125303430559924288) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 738667310071709708) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 1409359877) (lf 16443547861) (lf 1098959680723877908) (lf 1409359877)) (node (lf 84628054252196339615170568) (lf 107212048416784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 100617327796375) (lf 8265096191712208519192) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 828743703551475732) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 80396297311661228071944203) (lf 3449251) (lf 107757508788256) (lf 80396297311661228071944203)) (node (lf 35736342732825) (lf 1008900880973979692) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362575901) (lf 8264961087021922041886) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509781) (lf 108862053597232) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 6420178585566483398790) (lf 3391789) (lf 9076770951952484466724) (lf 6420178585566483398790)) (node (lf 10920940896786848186376) (lf 116559172321364) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 117111747289221) (lf 8265042160611307880494) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 6789140484234552836104) (lf 14967038111) (lf 14967038111))) (node (node (lf 117108525670533) (lf 3178841) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737416622097) (lf 7896107262643771342864) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551710789) (lf 1008916276150272072) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 666610812324053006) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 11074183301) (lf 135805928128694) (lf 738672805482364950) (lf 11074183301)) (node (lf 972878684850667656) (lf 1008889885857701912) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825655833) (lf 7895981168451274506268) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 972862741730230294) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 81000833945388945089052676) (lf 3244303) (lf 1108019656671526944) (lf 81000833945388945089052676)) (node (lf 1368227) (lf 1008905283517022260) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 8265096195010743402526) (lf 4362592303) (lf 4362592303)) (node (lf 761939) (lf 1107986671322202139) (lf 761939) (lf 761939))) (node (node (lf 44533509398541) (lf 3424567) (lf 9076861025044543668262) (lf 44533509398541)) (node (lf 59926672416805) (lf 7526956208386795044880) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909063) (lf 864790092957876276) (lf 15503909063) (lf 15503909063)) (node (lf 843877) (lf 882780299124572168) (lf 843877) (lf 843877))) (node (node (lf 47832446984211) (lf 3342691) (lf 47832446984211) (lf 47832446984211)) (node (lf 8929043885775664726162) (lf 6715317487938654404632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990904631520952460) (lf 85221278351368) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943787) (lf 8560027918612425900046) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 10134560903) (lf 7852597337) (lf 90163174998048) (lf 10134560903)) (node (lf 103914386137229) (lf 954870333855924252) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288703129) (lf 7527136358968959959068) (lf 106115288703129) (lf 106115288703129)) (node (lf 118211661586583) (lf 118757658394656) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 112711552835717) (lf 3408153) (lf 1044925280483147812) (lf 112711552835717)) (node (lf 88859811120685952352403462) (lf 100066497904694) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 7527091331768779194412) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 118757658394704) (lf 1728715) (lf 1728715))) (node (node (lf 1204243) (lf 3227973) (lf 9076689904751377694788) (lf 1204243)) (node (lf 1062952877763674276) (lf 6715326490739862650896) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 675616913140924428) (lf 1990819) (lf 1990819))) (node (node (lf 118208171532435) (lf 3424633) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322573461) (lf 8264916047727113371672) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 738675560435449868) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906480301) (lf 9076770939857856561166) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 1138823) (lf 7986913395) (lf 7231862348601457147924) (lf 1138823)) (node (lf 31337759301641) (lf 810727102260609040) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 7527136356769936703512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610181) (lf 828747553117241358) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 110510650499205) (lf 8523620417) (lf 118753161773088) (lf 110510650499205)) (node (lf 8191210140077751713934) (lf 1008893184392585246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548467) (lf 774706005782396958) (lf 1548467) (lf 1548467)) (node (lf 5973401625) (lf 91269867372582) (lf 5973401625) (lf 5973401625))) (node (node (lf 96216999387271) (lf 3309861) (lf 8781541981979301953572) (lf 96216999387271)) (node (lf 3825606693) (lf 109964250038344) (lf 3825606693) (lf 3825606693)) (node (lf 1613893) (lf 1008900882987483180) (lf 1613893) (lf 1613893)) (node (lf 1810589) (lf 5534689829625983565832) (lf 1810589) (lf 1810589))) (node (node (lf 99516071190675) (lf 3342675) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403384938639) (lf 810727106220032016) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044945627757707400) (lf 8265096213702441074752) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449944167) (lf 747674507178983436) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 2483134469) (lf 2023543) (lf 9076626827968315326484) (lf 2483134469)) (node (lf 101715094462613) (lf 878288798956634136) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 1008889887871205400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 972862741596012564) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 11476787339) (lf 3383707) (lf 1107993268392067104) (lf 11476787339)) (node (lf 53330676293661) (lf 107213927465004) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559221) (lf 7822284265248361283614) (lf 12953559221) (lf 12953559221)) (node (lf 123709622509721) (lf 129752774836272) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 44531361898509) (lf 3359023) (lf 9076897052742051069988) (lf 44531361898509)) (node (lf 11745468587) (lf 1008923970718318659) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 8265096203806836424750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510321697) (lf 747672308155727880) (lf 6510321697) (lf 6510321697))) (node (node (lf 7822230220957885309074) (lf 3391835) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362477585) (lf 7896125277042280857616) (lf 4362477585) (lf 4362477585)) (node (lf 59928551661581) (lf 963882478899740748) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 738668406630514702) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1105927) (lf 7986913385) (lf 738672807629848598) (lf 1105927)) (node (lf 221195) (lf 107212585287704) (lf 221195) (lf 221195)) (node (lf 35737953542169) (lf 7379481341585722294300) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426780905495) (lf 91269867290656) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 95117487743115) (lf 3408145) (lf 7305658340891777351716) (lf 95117487743115)) (node (lf 3557138469) (lf 98964502765620) (lf 3557138469) (lf 3557138469)) (node (lf 4228309023) (lf 1008893186406088734) (lf 4228309023) (lf 4228309023)) (node (lf 778315) (lf 891820486613844036) (lf 778315) (lf 778315))) (node (node (lf 44533509529617) (lf 3391803) (lf 1107986671322202160) (lf 44533509529617)) (node (lf 90673421238059478307651620) (lf 684626316653428752) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453701) (lf 7822338320538517733428) (lf 44535120453701) (lf 44535120453701)) (node (lf 106994141370981130044981282) (lf 8560181037701221892104) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84023517438318590189256710) (lf 3309933) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64324987412501) (lf 8264843990133075312664) (lf 64324987412501) (lf 64324987412501)) (node (lf 1062970472097415308) (lf 891797947497889800) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13429720636300764741676) (lf 9076545759876487626766) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 11208351879) (lf 860217) (lf 90165322481696) (lf 11208351879)) (node (lf 990895282651873428) (lf 85770363232284) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717040857240) (lf 7527172387765978988572) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798002144061571270) (lf 135250333057056) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 7527046286980976582794) (lf 3375389) (lf 1107975676205858852) (lf 7527046286980976582794)) (node (lf 127005875298439) (lf 918839882200670272) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362477601) (lf 8265006130714777223212) (lf 4362477601) (lf 4362477601)) (node (lf 1810525) (lf 134150821412944) (lf 1810525) (lf 1810525))) (node (node (lf 12013707411) (lf 3162439) (lf 9076770969544670511172) (lf 12013707411)) (node (lf 1433647) (lf 7822131135164449013776) (lf 1433647) (lf 1433647)) (node (lf 57730333810761) (lf 918834387998048310) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258181) (lf 828739301008474124) (lf 7047258181) (lf 7047258181))) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702591025317) (lf 7379481339386699038744) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396644407632368042000) (lf 828739305504964620) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13503584176538450182190) (lf 675621311187435540) (lf 13503584176538450182190) (lf 13503584176538450182190)))))) (node (node (node (node (node (lf 90117) (lf 1958119) (lf 81367081943060) (lf 90117)) (node (lf 7896026202252887867526) (lf 3473791) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 7379508360984463310872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 972862741059141644) (lf 1728595) (lf 1728595))) (node (node (lf 1122313) (lf 1007723) (lf 1107975676205760544) (lf 1122313)) (node (lf 34636696838159) (lf 819744752982736926) (lf 34636696838159) (lf 34636696838159)) (node (lf 499739) (lf 918820094346887196) (lf 499739) (lf 499739)) (node (lf 9076798001593970114710) (lf 90168208261156) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 25840603766799) (lf 3522845) (lf 8560118002699601379364) (lf 25840603766799)) (node (lf 8486322024707295297670) (lf 1008911876090257472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953567420) (lf 8265042159511796252716) (lf 12953567420) (lf 12953567420)) (node (lf 6241820701) (lf 1108004265991782488) (lf 6241820701) (lf 6241820701))) (node (node (lf 29139004465171) (lf 3342663) (lf 9076861042636729712710) (lf 29139004465171)) (node (lf 61026049810471) (lf 7379472327789397770256) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595147973) (lf 1008906380545622070) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1062926485121400844) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 1335435) (lf 1108019665060905138) (lf 9002749779680795328532) (lf 1335435)) (node (lf 48929945329673) (lf 918841536031588368) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957927) (lf 7822320290746845429784) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 698140415546802196) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 900799099506311300) (lf 3219847) (lf 891813885987192864) (lf 900799099506311300)) (node (lf 18144022437905) (lf 783720904101576748) (lf 18144022437905) (lf 18144022437905)) (node (lf 1564827) (lf 7084360459103108497438) (lf 1564827) (lf 1564827)) (node (lf 48933972287513) (lf 972868789379727398) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 96217938911371) (lf 3309863) (lf 1062939679261327396) (lf 96217938911371)) (node (lf 7046733833) (lf 112158642372643) (lf 7046733833) (lf 7046733833)) (node (lf 97926090784102505085681668) (lf 7896026214343152943150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523604055) (lf 828737101985218568) (lf 8523604055) (lf 8523604055))) (node (node (lf 86321931657349) (lf 3490133) (lf 86321931657349) (lf 86321931657349)) (node (lf 1071961176664227982) (lf 7379562399781945344016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679563) (lf 7822338331533634011208) (lf 1679563) (lf 1679563)) (node (lf 7449927751) (lf 972854491231944716) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 9463472261) (lf 7986667575) (lf 9076861015148939018260) (lf 9463472261)) (node (lf 101715094446217) (lf 864780748853870616) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558581) (lf 7822131141761518780444) (lf 35737953558581) (lf 35737953558581)) (node (lf 8117540287063797563540) (lf 85222217744406) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 24740957888523) (lf 3358987) (lf 130849266335776) (lf 24740957888523)) (node (lf 87045020344130017658339344) (lf 1008901984982138926) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12685058205) (lf 7896107270340352737310) (lf 12685058205) (lf 12685058205)) (node (lf 123709622395033) (lf 101165472284728) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 44532435656719) (lf 3391797) (lf 1062940778772693030) (lf 44532435656719)) (node (lf 8633859947400709554314) (lf 123158389571680) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736542807803314182) (lf 7084369478396991160372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 106389051217826615441096736) (lf 74772159791112) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 17044108140563) (lf 3318163) (lf 17044108140563) (lf 17044108140563)) (node (lf 7717953587) (lf 954842294296150032) (lf 7717953587) (lf 7717953587)) (node (lf 100344827939107644646129676) (lf 1008923972731666518) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257865) (lf 6125057700878335901710) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 1543626759) (lf 974905) (lf 9076545764274534137878) (lf 1543626759)) (node (lf 1286173) (lf 819740898585133084) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 810733703289798684) (lf 4362543129) (lf 4362543129)) (node (lf 119311441748167) (lf 107762541953056) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 95117487743109) (lf 3277077) (lf 8781397866791225835556) (lf 95117487743109)) (node (lf 810742502000967812) (lf 918834390481076278) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575607) (lf 783720901618548780) (lf 12953575607) (lf 12953575607)) (node (lf 1827037) (lf 1062957274601717828) (lf 1827037) (lf 1827037))) (node (node (lf 79724190736521) (lf 3375425) (lf 1108016358136594480) (lf 79724190736521)) (node (lf 95119232770189) (lf 7379400270195359711248) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 8265105214304626065460) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876131) (lf 639588115048153100) (lf 1876131) (lf 1876131))) (node (node (lf 87421443301511) (lf 3285391) (lf 87421443301511) (lf 87421443301511)) (node (lf 93091568025198314593337364) (lf 7379409281792660979736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130856783528134) (lf 1071941932593037320) (lf 130856783528134) (lf 130856783528134)) (node (lf 1941733) (lf 8560117990604973473806) (lf 1941733) (lf 1941733))))) (node (node (node (node (lf 286739) (lf 16040960233) (lf 81369229426708) (lf 286739)) (node (lf 18143619768341) (lf 684626312694005776) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857885867424645268) (lf 8264952076524132401176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 1071941932861472780) (lf 14430150867) (lf 14430150867))) (node (node (lf 4899086345) (lf 16376365244) (lf 972868784883023904) (lf 4899086345)) (node (lf 86441664369572614550798358) (lf 900806791724818462) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1007679) (lf 8265105201110486532124) (lf 1007679) (lf 1007679)) (node (lf 5973401685) (lf 891802896575283236) (lf 5973401685) (lf 5973401685))) (node (node (lf 9961376916589078724614) (lf 3473695) (lf 882795692287361060) (lf 9961376916589078724614)) (node (lf 7046750245) (lf 105561572532288) (lf 7046750245) (lf 7046750245)) (node (lf 581699) (lf 8265060173910305767468) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 630578716770140168) (lf 1843421) (lf 1843421))) (node (node (lf 46732801155093) (lf 3440973) (lf 9076861061328427384936) (lf 46732801155093)) (node (lf 91277957943850287122169870) (lf 774698309201002512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 6789140486433576091660) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 7158066364012550996100) (lf 7852433461) (lf 9076545763175022510100) (lf 7158066364012550996100)) (node (lf 48932092846089) (lf 1008913528579162128) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107859607) (lf 8265060162915189489688) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 747682760227078164) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 1138699) (lf 3318163) (lf 1062950674377408544) (lf 1138699)) (node (lf 53328528793617) (lf 918828892922937388) (lf 53328528793617) (lf 53328528793617)) (node (lf 855787295240175770) (lf 810734802801426462) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510288921) (lf 1098969578946330662) (lf 6510288921) (lf 6510288921))) (node (node (lf 10671480967) (lf 3457321) (lf 8560262117887677497380) (lf 10671480967)) (node (lf 7046897673) (lf 1008922875703066708) (lf 7046897673) (lf 7046897673)) (node (lf 117111747322053) (lf 8265006131814288850990) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 1044909887320227848) (lf 1843423) (lf 1843423))) (node (node (lf 117108257235077) (lf 3424599) (lf 117108257235077) (lf 117108257235077)) (node (lf 26941189365777) (lf 864770301748576272) (lf 26941189365777) (lf 26941189365777)) (node (lf 1663115) (lf 8265096218100487585864) (lf 1663115) (lf 1663115)) (node (lf 16577798375) (lf 9076626823570268815372) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 10000375941) (lf 135805189939383) (lf 972859988789952534) (lf 10000375941)) (node (lf 828746454143238280) (lf 954870333587488792) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543159) (lf 6420241642551826022428) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834291348) (lf 882790749182656534) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 42334217707533) (lf 3244301) (lf 1108013059601661984) (lf 42334217707533)) (node (lf 319523) (lf 107214061682734) (lf 319523) (lf 319523)) (node (lf 1548445) (lf 8265060166213724373022) (lf 1548445) (lf 1548445)) (node (lf 977398781112287384) (lf 1044936279022436408) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 44531361882121) (lf 3522869) (lf 8560262118987189125158) (lf 44531361882121)) (node (lf 59926672416811) (lf 6420151563962208682000) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503794375) (lf 7379562419573154644020) (lf 15503794375) (lf 15503794375)) (node (lf 15101313244) (lf 828737103596027912) (lf 15101313244) (lf 15101313244))) (node (node (lf 47830836387863) (lf 3514795) (lf 47830836387863) (lf 47830836387863)) (node (lf 16308936883) (lf 5829873772398985314328) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 85221278220296) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 7305649321597894688782) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 4764917767) (lf 958569) (lf 9076770944255903072278) (lf 4764917767)) (node (lf 85837127663781805736280084) (lf 900809546141335580) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288719541) (lf 8264961085922410414108) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 108859906113568) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 112711552868493) (lf 3277079) (lf 891802890870849572) (lf 112711552868493)) (node (lf 8412526040113556504708) (lf 1008906383028650038) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 7896017206044386557996) (lf 12819292319) (lf 12819292319)) (node (lf 1827027) (lf 972886381565771846) (lf 1827027) (lf 1827027))) (node (node (lf 9731948684) (lf 3547567) (lf 891820483728162884) (lf 9731948684)) (node (lf 130304812884133) (lf 6346391609265000529936) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 8265006136212335362102) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 666609713886167052) (lf 1990891) (lf 1990891))) (node (node (lf 118207768879239) (lf 3252619) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973740197) (lf 711652312464211992) (lf 101716973740197) (lf 101716973740197)) (node (lf 130856783495310) (lf 698140415009931276) (lf 130856783495310) (lf 130856783495310)) (node (lf 1941677) (lf 8560262105793049591822) (lf 1941677) (lf 1941677))))) (node (node (node (node (lf 1204357) (lf 1949932) (lf 6125057704176870785044) (lf 1204357)) (node (lf 18143619768329) (lf 878288798419763216) (lf 18143619768329) (lf 18143619768329)) (node (lf 65424767508503) (lf 8264961083723387158552) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 85221680873486) (lf 14430134419) (lf 14430134419))) (node (node (lf 110510650499207) (lf 115457101795695841518534718) (lf 107756703318048) (lf 110510650499207)) (node (lf 999886538786652302) (lf 918841536971112478) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1007659) (lf 7527046288075924013086) (lf 1007659) (lf 1007659)) (node (lf 53332287348761) (lf 1062939682415673380) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 96216999387275) (lf 3244321) (lf 7969885242734605287460) (lf 96216999387275)) (node (lf 3825524745) (lf 963880277192015939) (lf 3825524745) (lf 3825524745)) (node (lf 1630403) (lf 954857687458938924) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 639585916024897544) (lf 14832803997) (lf 14832803997))) (node (node (lf 83418980840614172431630340) (lf 3211601) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131403384971407) (lf 783705508455759888) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 8265060184905422045248) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 7969732107153134878732) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 2483101701) (lf 16443547829) (lf 7231952420594004721684) (lf 2483101701)) (node (lf 84628054252200188107210760) (lf 734172511369134104) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 135801968418983) (lf 954846692342661144) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771141) (lf 882790749048438804) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 9597722763) (lf 3482023) (lf 972885277557686304) (lf 9597722763)) (node (lf 53328528777241) (lf 1008913530458210348) (lf 53328528777241) (lf 53328528777241)) (node (lf 4094074925) (lf 819742002056183838) (lf 4094074925) (lf 4094074925)) (node (lf 119311441764553) (lf 10402529328) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1187857) (lf 3440941) (lf 9003056033251550101540) (lf 1187857)) (node (lf 1400875) (lf 116556688949315) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 900815591442022446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1826975) (lf 738665111048454152) (lf 1826975) (lf 1826975))) (node (node (lf 117110136348821) (lf 3211609) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477613) (lf 8265042144118633463824) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162629) (lf 8265096220299510841420) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 6051198666989325418510) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 13221666949) (lf 1112522164304265398) (lf 6789140491931134230550) (lf 13221666949)) (node (lf 972878684850651272) (lf 1008913529116033048) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 466999) (lf 8264916049926136627228) (lf 466999) (lf 466999)) (node (lf 65426915254295) (lf 1044920335768289302) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 81000834017446539126980612) (lf 3260687) (lf 747687701318516772) (lf 81000834017446539126980612)) (node (lf 1400995) (lf 1008905279020490804) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 954849990877544478) (lf 4362592287) (lf 4362592287)) (node (lf 761931) (lf 1107986671658254392) (lf 761931) (lf 761931))) (node (node (lf 26940249612297) (lf 3473719) (lf 882806686598234160) (lf 26940249612297)) (node (lf 59926672416781) (lf 7822104113566684741648) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036103) (lf 7527172400960118521908) (lf 14430036103) (lf 14430036103)) (node (lf 876645) (lf 7969876220142187741192) (lf 876645) (lf 876645))) (node (node (lf 47830836371463) (lf 3178861) (lf 47830836371463) (lf 47830836371463)) (node (lf 1482805) (lf 7084252369413516525592) (lf 1482805) (lf 1482805)) (node (lf 1062962225558880396) (lf 828747552714588168) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1071986469458493610) (lf 9002749776382260445198) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 11208302727) (lf 7852597305) (lf 828752495148040224) (lf 11208302727)) (node (lf 121506572181645) (lf 1008895937198424092) (lf 121506572181645) (lf 121506572181645)) (node (lf 864792845495992472) (lf 7822284264148849655836) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116164759) (lf 118755510911008) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 6346382602072256233604) (lf 3424537) (lf 1062939679261065252) (lf 6346382602072256233604)) (node (lf 100617059360903) (lf 107214598553654) (lf 100617059360903) (lf 100617059360903)) (node (lf 35737953509409) (lf 7896026213243641315372) (lf 35737953509409) (lf 35737953509409)) (node (lf 1728667) (lf 127553751547984) (lf 1728667) (lf 1728667))) (node (node (lf 1543675923) (lf 3260741) (lf 972885277557784644) (lf 1543675923)) (node (lf 1062944631225090188) (lf 7084261372214724771856) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333745221) (lf 900819989488533558) (lf 57730333745221) (lf 57730333745221)) (node (lf 8929278100447367282850) (lf 738667307118886924) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118209782145171) (lf 3449251) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447589) (lf 774702707247513624) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395921) (lf 747682759690207244) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 9076861011850404134926) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 1204359) (lf 16577896691) (lf 7305649324896429572116) (lf 1204359)) (node (lf 48929945346057) (lf 819734301515366416) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730989123407855654) (lf 7822284261949826400280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 882783600545136654) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 110511187370117) (lf 794689) (lf 127550328537120) (lf 110511187370117)) (node (lf 18144022470681) (lf 1008913529518686238) (lf 18144022470681) (lf 18144022470681)) (node (lf 1548459) (lf 7084333437505344225310) (lf 1548459) (lf 1548459)) (node (lf 53332287332425) (lf 828753601303609382) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 9731956871) (lf 3326245) (lf 9002902910864219226148) (lf 9731956871)) (node (lf 3288637449) (lf 954875276826345539) (lf 3288637449) (lf 3288637449)) (node (lf 46734412161093) (lf 7084360467899201519662) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 7305586267904576503816) (lf 1826911) (lf 1826911))) (node (node (lf 117108257235091) (lf 3375445) (lf 117108257235091) (lf 117108257235091)) (node (lf 855780147877691534) (lf 7084369458605781860368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1044953874296258696) (lf 954868682575216704) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986815079) (lf 9076545758776975998988) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 4630618117) (lf 8523800691) (lf 7969876226739257507860) (lf 4630618117)) (node (lf 119307280507029) (lf 774708756306296856) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076626847213796245654) (lf 6346391615862070296604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 1044920335634071572) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 13624270987) (lf 3178761) (lf 972886377069330464) (lf 13624270987)) (node (lf 35736342700049) (lf 810743601377476654) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953559213) (lf 8265006123018195828766) (lf 12953559213) (lf 12953559213)) (node (lf 119311441666201) (lf 130852286480432) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 18143082831881) (lf 3457327) (lf 828753594659766310) (lf 18143082831881)) (node (lf 11611234443) (lf 1008923977362178134) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 954858786970566702) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510288977) (lf 6789149491433807593480) (lf 6510288977) (lf 6510288977))) (node (node (lf 7822230218758660702340) (lf 3440987) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11215908654132681342992) (lf 8265060158517142978576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100344827939109294114947140) (lf 1008918475173527628) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 78068547059726) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1006706695) (lf 7986913369) (lf 7969732112650693017622) (lf 1006706695)) (node (lf 1286299) (lf 711654507528044572) (lf 1286299) (lf 1286299)) (node (lf 4362543157) (lf 8264925057125391384604) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 10402267168) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 112709673787531) (lf 3440913) (lf 747687703466000420) (lf 112709673787531)) (node (lf 88255274414894044026257412) (lf 107214464335924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 7084333445201925619756) (lf 8523341879) (lf 8523341879)) (node (lf 680011) (lf 107762542051396) (lf 680011) (lf 680011))) (node (node (lf 82208726765350394861289480) (lf 3440955) (lf 135247849717808) (lf 82208726765350394861289480)) (node (lf 90673421184014633310388236) (lf 5829873768000938803216) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166964805) (lf 8265060178308352278580) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 1044909887320621064) (lf 1892581) (lf 1892581))) (node (node (lf 84023517546404981246148614) (lf 3342701) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 64325255864341) (lf 702645113209454616) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681671) (lf 85221278613512) (lf 16040681671) (lf 16040681671)) (node (lf 1639370194458083372) (lf 828740400520232974) (lf 1639370194458083372) (lf 1639370194458083372)))) (node (node (node (lf 13355835527) (lf 729145) (lf 972867685371379744) (lf 13355835527)) (node (lf 990895282651873420) (lf 107212853723164) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105565532897432) (lf 8265042150715703230492) (lf 105565532897432) (lf 105565532897432)) (node (lf 8191327264458147414166) (lf 747687708499165220) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 7527046286980775231620) (lf 3391773) (lf 7231952429390097743908) (lf 7527046286980775231620)) (node (lf 819750800901554310) (lf 918841539252813888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 96716463925156082222497824) (lf 864785694911365164) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6510321749) (lf 135250333057104) (lf 6510321749) (lf 6510321749))) (node (node (lf 14161191059) (lf 3211591) (lf 9076861041537218084932) (lf 14161191059)) (node (lf 61026184060971) (lf 8264852992934283558928) (lf 61026184060971) (lf 61026184060971)) (node (lf 48933703852041) (lf 8265096208204882935862) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693637) (lf 882782497342226444) (lf 7315693637) (lf 7315693637))) (node (node (lf 118209782145159) (lf 3359103) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702591025301) (lf 8264925054926368129048) (lf 134702591025301) (lf 134702591025301)) (node (lf 1513254010118275088) (lf 882790748511567884) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1648378493627318318) (lf 7969669061156398088212) (lf 1648378493627318318) (lf 1648378493627318318)))))) (node (node (node (node (node (lf 155653) (lf 16040911023) (lf 828743699054985236) (lf 155653)) (node (lf 7896026205551489900678) (lf 3506559) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424759956) (lf 7527082313574408159256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 972854493581082636) (lf 5839167571) (lf 5839167571))) (node (node (lf 13745036271623) (lf 16443613405) (lf 91262686642208) (lf 13745036271623)) (node (lf 52228882882575) (lf 864780749256523806) (lf 52228882882575) (lf 52228882882575)) (node (lf 1007677) (lf 7896161312436369653788) (lf 1007677) (lf 1007677)) (node (lf 1777753) (lf 828752501791981604) (lf 1777753) (lf 1777753))) (node (node (lf 25840603750411) (lf 3359007) (lf 8707691955289546227748) (lf 25840603750411)) (node (lf 3288653861) (lf 1008913531800387648) (lf 3288653861) (lf 3288653861)) (node (lf 12953567416) (lf 900814491930394668) (lf 12953567416) (lf 12953567416)) (node (lf 6241755165) (lf 1062977065811017832) (lf 6241755165) (lf 6241755165))) (node (node (lf 46731190509587) (lf 3539273) (lf 1044953867785797712) (lf 46731190509587)) (node (lf 61026049777679) (lf 7527046280379342618640) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 7527172407557188288576) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1107962482066194444) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 1597579) (lf 2007157) (lf 747678905225494548) (lf 1597579)) (node (lf 31338296188937) (lf 963849490866135056) (lf 31338296188937) (lf 31338296188937)) (node (lf 105015777091751) (lf 7896107267041817853976) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 85222083526676) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 900803497552822404) (lf 3227907) (lf 101160438923296) (lf 900803497552822404)) (node (lf 35736342749209) (lf 810742501865848876) (lf 35736342749209) (lf 35736342749209)) (node (lf 1466539) (lf 7379508364282998194206) (lf 1466539) (lf 1466539)) (node (lf 5973385241) (lf 1044926383417786406) (lf 5973385241) (lf 5973385241))) (node (node (lf 10671480971) (lf 3326247) (lf 1071946878650286116) (lf 10671480971)) (node (lf 3825606665) (lf 112161125810252) (lf 3825606665) (lf 3825606665)) (node (lf 97926681079912863791333380) (lf 8264961095818015064110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376054815) (lf 891787497707929608) (lf 6376054815) (lf 6376054815))) (node (node (lf 99516339658901) (lf 3539285) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959233624260750) (lf 7527136352371890192400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 8265060189303468556360) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 1044912086343614476) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 10000343173) (lf 69826975031351) (lf 738672804677025814) (lf 10000343173)) (node (lf 119307280490633) (lf 900803493190197272) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825655861) (lf 7895918118056491204636) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406036) (lf 738675561106538518) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 42333143932939) (lf 3457291) (lf 135247849717792) (lf 42333143932939)) (node (lf 87046200935750735069642768) (lf 1008901980485607470) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1548469) (lf 8265042151815214858270) (lf 1548469) (lf 1548469)) (node (lf 1008925627905638600) (lf 101163324801080) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 44533509398543) (lf 3424565) (lf 1107976775717486630) (lf 44533509398543)) (node (lf 1417261) (lf 5756068777307456864272) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 7527091336166825705524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709958095064) (lf 972852292208689160) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 30238247673875) (lf 3375457) (lf 30238247673875) (lf 30238247673875)) (node (lf 92487031301390908245950482) (lf 8265105194513416765456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114897932) (lf 698134917183275016) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541542600) (lf 738668407435853838) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 2617368583) (lf 7986815065) (lf 828744798566744086) (lf 2617368583)) (node (lf 18143888187405) (lf 864780749122306076) (lf 18143888187405) (lf 18143888187405)) (node (lf 532537) (lf 7084369465202851627036) (lf 532537) (lf 532537)) (node (lf 119311441748119) (lf 107760394469408) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 112709673787525) (lf 3162391) (lf 9076545771971115532324) (lf 112709673787525)) (node (lf 1026919682631049378) (lf 954863187500105782) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 1810643) (lf 1071964473856475204) (lf 1810643) (lf 1810643))) (node (node (lf 79724123619464) (lf 3408193) (lf 1107986671322398776) (lf 79724123619464)) (node (lf 130303739125925) (lf 7822122127965194256400) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 963869284760207412) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 6051171644292049518604) (lf 1990887) (lf 1990887))) (node (node (lf 100615985504407) (lf 3309935) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568007182266614972436) (lf 7526983234382605828120) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122059348295822) (lf 1107970729612066824) (lf 122059348295822) (lf 122059348295822)) (node (lf 15906676941) (lf 9002839848374808018958) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15973843176) (lf 972858889278324756) (lf 77978150488493595035746308)) (node (lf 13745439023113) (lf 878287698908119056) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 810731504266543128) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 1098963530625744908) (lf 16309199059) (lf 16309199059))) (node (node (lf 4899151881) (lf 15839494332) (lf 1044926379994693664) (lf 4899151881)) (node (lf 86441664369572614550798350) (lf 900806791725080606) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 417835) (lf 963856090620674076) (lf 417835) (lf 417835)) (node (lf 48934106603545) (lf 90170356006948) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9961448974183116652550) (lf 3490079) (lf 7969876235535350530084) (lf 9961448974183116652550)) (node (lf 3825606695) (lf 107215269642304) (lf 3825606695) (lf 3825606695)) (node (lf 614467) (lf 918828890439909420) (lf 614467) (lf 614467)) (node (lf 15101304989) (lf 630578717843881992) (lf 15101304989) (lf 15101304989))) (node (node (lf 29139004465157) (lf 3457357) (lf 9076870070726705397868) (lf 29139004465157)) (node (lf 91277957943849737030778894) (lf 7084333429808762830864) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128107668906181) (lf 900825487046672448) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 7231862344203410636812) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 1089541) (lf 16443662549) (lf 828743699055116308) (lf 1089541)) (node (lf 84628054144109948558278664) (lf 79173293203472) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 135802102669479) (lf 918817895323631640) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 85222083657748) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 1006739467) (lf 3326211) (lf 1107986671322202144) (lf 1006739467)) (node (lf 53330676293663) (lf 918841537910636588) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362575925) (lf 7379517371482252951582) (lf 4362575925) (lf 4362575925)) (node (lf 5973286937) (lf 101165472088112) (lf 5973286937) (lf 5973286937))) (node (node (lf 11745222791) (lf 3522857) (lf 8707836070477622345764) (lf 11745222791)) (node (lf 10920940896786848202788) (lf 1008922871206674499) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 112713432342661) (lf 864786794422992942) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321375) (lf 1107960283042938888) (lf 15101321375) (lf 15101321375))) (node (node (lf 117110136316053) (lf 3490135) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477615) (lf 7527172381168909221904) (lf 4362477615) (lf 4362477615)) (node (lf 1679437) (lf 8265105225299742343240) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 9076842996352382992396) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 11074117765) (lf 135805928259798) (lf 1107967979624333334) (lf 11074117765)) (node (lf 972861642219094152) (lf 963877532842246168) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558553) (lf 6715389547731715719196) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 882787998591647766) (lf 1761367) (lf 1761367))) (node (node (lf 42334217805837) (lf 3162383) (lf 1108015258624950304) (lf 42334217805837)) (node (lf 417827) (lf 900827139937992756) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 918821193858514974) (lf 1564735) (lf 1564735)) (node (lf 1008925627905540248) (lf 1062950677531951160) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 26940249612301) (lf 3359031) (lf 8781623047872106397734) (lf 26940249612301)) (node (lf 24741897609229) (lf 7084234350616960499728) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 7822284277342989189172) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101313240) (lf 7969822176946659196936) (lf 15101313240) (lf 15101313240))) (node (node (lf 30238247673863) (lf 3195235) (lf 30238247673863) (lf 30238247673863)) (node (lf 12282388627) (lf 6346382606463792283672) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 738675560167014408) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 738668409583337486) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 4765048839) (lf 958553) (lf 9076861016248450646038) (lf 4765048839)) (node (lf 85837127663781805736280076) (lf 900827138327379996) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 101717107974297) (lf 819740902544556060) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441649815) (lf 10402529312) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 95118293049477) (lf 3326231) (lf 90165322580004) (lf 95118293049477)) (node (lf 1368103) (lf 1008906378532118582) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 1827019) (lf 1044943975603830854) (lf 1827019) (lf 1827019))) (node (node (lf 9731948680) (lf 3178821) (lf 7969885260326791331908) (lf 9731948680)) (node (lf 130303739076749) (lf 6420178585559972954128) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 864791192469504054) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925315) (lf 6789068428839538032652) (lf 1925315) (lf 1925315))) (node (node (lf 118209782161559) (lf 3309943) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740181) (lf 7527046284777389129752) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978770662473870) (lf 85221546655756) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906480301) (lf 8781623034677966864398) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 1335429) (lf 1949928) (lf 738671705970737172) (lf 1335429)) (node (lf 31338296188951) (lf 774698305241579536) (lf 31338296188951) (lf 31338296188951)) (node (lf 30239992635415) (lf 819738703521300504) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929188018558074372242) (lf 738675560569667598) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 110511187370119) (lf 1040481) (lf 108856349163552) (lf 110511187370119)) (node (lf 999903581552459926) (lf 954849988058832926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94905178124558540946620442) (lf 7895981169550786134046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401673) (lf 1071946881670430756) (lf 5973401673) (lf 5973401673))) (node (node (lf 9731956875) (lf 3277089) (lf 8560181053094384680996) (lf 9731956875)) (node (lf 7046897703) (lf 1008916274136809539) (lf 7046897703) (lf 7046897703)) (node (lf 1663171) (lf 8265105209906579554348) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 639585919246123016) (lf 1810637) (lf 1810637))) (node (node (lf 83418980840616371656237060) (lf 3244369) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015105872015) (lf 7379508356586416799760) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044953874296258756) (lf 918839885556187200) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15369543845) (lf 8560027917512914272268) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 4630585349) (lf 16443416757) (lf 7969822183543728963604) (lf 4630585349)) (node (lf 84628054252200188107194376) (lf 878287699444989976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 135801968320663) (lf 8265105198911463276568) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 891797948303196180) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 11476770955) (lf 3514795) (lf 1062957271447273504) (lf 11476770955)) (node (lf 35736342732817) (lf 94568939765804) (lf 35736342732817) (lf 35736342732817)) (node (lf 4094074909) (lf 7379562407478526738462) (lf 4094074909) (lf 4094074909)) (node (lf 119311441764505) (lf 118757658394672) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 18143082831885) (lf 3457325) (lf 9076843009546522525732) (lf 18143082831885)) (node (lf 3154485291) (lf 116561319805012) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 8265060175009817395246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 7969732104954111623176) (lf 1843297) (lf 1843297))) (node (node (lf 6641530511650192507012) (lf 3277145) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288702993) (lf 900799098767605776) (lf 3288702993) (lf 3288702993)) (node (lf 44535388872717) (lf 954875279644983372) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 6051207674188580175886) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 13221798021) (lf 135805122822326) (lf 7231862349700968775702) (lf 13221798021)) (node (lf 237595) (lf 89620399243288) (lf 237595) (lf 237595)) (node (lf 3825655833) (lf 774704906270769180) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 1107970730551590934) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 81000834017453136398098436) (lf 3293455) (lf 6789149506826970382372) (lf 81000834017453136398098436)) (node (lf 1466531) (lf 1008913530995081268) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 8265105202209998159902) (lf 8523358271) (lf 8523358271)) (node (lf 1007709) (lf 891820483057057819) (lf 1007709) (lf 1007709))) (node (node (lf 44532435656713) (lf 3506487) (lf 972878680487821360) (lf 44532435656713)) (node (lf 59926403915789) (lf 7895891089861657165840) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 8265042163909842763828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843811) (lf 8560172030501967134728) (lf 843811) (lf 843811))) (node (node (lf 47832447049751) (lf 3195245) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 7379400274593406222360) (lf 29140480991253) (lf 29140480991253)) (node (lf 1062970472097464460) (lf 882780298318929928) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941613) (lf 9076536752677232869390) (lf 1941613) (lf 1941613)))) (node (node (node (lf 13355786375) (lf 7852466233) (lf 882795691481792544) (lf 13355786375)) (node (lf 846763051944411276) (lf 1008892084880957468) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105565532897460) (lf 8265006121918684200988) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804653068439) (lf 127553751547936) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 7526974222789667537028) (lf 3490073) (lf 1071946878650023972) (lf 7526974222789667537028)) (node (lf 127005875364007) (lf 900825489529700416) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362543153) (lf 8264961094718503436332) (lf 4362543153) (lf 4362543153)) (node (lf 1663131) (lf 129752774836304) (lf 1663131) (lf 1663131))) (node (node (lf 3422740499) (lf 3293509) (lf 1044942872669454404) (lf 3422740499)) (node (lf 1062952877763674252) (lf 7379409277394614468624) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933166948361) (lf 7896125297933001785398) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 747674506507845644) (lf 1876069) (lf 1876069))) (node (node (lf 100615985488007) (lf 3187075) (lf 100615985488007) (lf 100615985488007)) (node (lf 103916265447573) (lf 6641611576436974796824) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750363153) (lf 85221546786828) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324271) (lf 6051207677487115059220) (lf 69826438324271) (lf 69826438324271))))) (node (node (node (node (lf 1335431) (lf 16443662547) (lf 738671708118220820) (lf 1335431)) (node (lf 18143619751945) (lf 864770297789153296) (lf 18143619751945) (lf 18143619751945)) (node (lf 93696104730989123407855638) (lf 7896071238244798824472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610133) (lf 85221681266702) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 110511187435657) (lf 3162371) (lf 129749620228128) (lf 110511187435657)) (node (lf 18144022470673) (lf 89620801896478) (lf 18144022470673) (lf 18144022470673)) (node (lf 1548443) (lf 8264925058224903012382) (lf 1548443) (lf 1548443)) (node (lf 6510288981) (lf 882796796832153638) (lf 6510288981) (lf 6510288981))) (node (node (lf 96217938927759) (lf 3211559) (lf 9076689887159191650340) (lf 96217938927759)) (node (lf 7046832165) (lf 954875284275494988) (lf 7046832165) (lf 7046832165)) (node (lf 55531042086981) (lf 8264952088618760306734) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338135) (lf 738665108095631368) (lf 6510338135) (lf 6510338135))) (node (node (lf 99516339626131) (lf 3391829) (lf 99516339626131) (lf 99516339626131)) (node (lf 1071961176664260774) (lf 7527091316375616405520) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1044953874296242312) (lf 8265105220901695832128) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7047274567) (lf 828739301008605196) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 2483200005) (lf 8523800663) (lf 972858889278717972) (lf 2483200005)) (node (lf 101715094462601) (lf 783715955561054232) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 7084261378811794538524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206549) (lf 1062934734143586324) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 13624500363) (lf 3211529) (lf 1107994367903711264) (lf 13624500363)) (node (lf 53328528744465) (lf 819750800632234030) (lf 53328528744465) (lf 53328528744465)) (node (lf 12953559197) (lf 864777998329970718) (lf 12953559197) (lf 12953559197)) (node (lf 123709622493385) (lf 134150821412912) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 26939175854089) (lf 3309873) (lf 882796790993518630) (lf 26939175854089)) (node (lf 15772000427) (lf 117656200593475) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 53332287299617) (lf 7969741112153366380552) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7822230220957683957892) (lf 3473755) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466419) (lf 918813497277120528) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 8265105231896812109908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 828740400520101902) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1543577607) (lf 7986913337) (lf 8560027923010472411158) (lf 1543577607)) (node (lf 1302683) (lf 878288799225069596) (lf 1302683) (lf 1302683)) (node (lf 3825639449) (lf 783712105525526556) (lf 3825639449) (lf 3825639449)) (node (lf 103366625961301253300994070) (lf 101165472088096) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 95118293049483) (lf 3457297) (lf 7969741127546529169444) (lf 95118293049483)) (node (lf 99517413499013) (lf 864791188510081078) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228243487) (lf 7527055302971760164908) (lf 4228243487) (lf 4228243487)) (node (lf 1007699) (lf 972885277557686299) (lf 1007699) (lf 1007699))) (node (node (lf 82209907356971112272592904) (lf 3473723) (lf 1071975465952673840) (lf 82209907356971112272592904)) (node (lf 90673421238059478307651596) (lf 6346382602065745772560) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 918833288486420532) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 1107960283043332104) (lf 1925349) (lf 1925349))) (node (node (lf 87421443301523) (lf 3162479) (lf 87421443301523) (lf 87421443301523)) (node (lf 64324987297813) (lf 6346391613663047041048) (lf 64324987297813) (lf 64324987297813)) (node (lf 13624729743) (lf 972862740790706184) (lf 13624729743) (lf 13624729743)) (node (lf 1941739) (lf 972855590743572494) (lf 1941739) (lf 1941739)))) (node (node (node (lf 11208417415) (lf 7047159865) (lf 1044925280483049504) (lf 11208417415)) (node (lf 8117414155484147122316) (lf 774708756708950046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565532881048) (lf 900805695837372444) (lf 105565532881048) (lf 105565532881048)) (node (lf 9076798002144061571222) (lf 747687706351681572) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 7527046286980976582788) (lf 3440925) (lf 7305739405685070168100) (lf 7527046286980976582788)) (node (lf 1035927981531652258) (lf 954868679756505152) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 106115624304824) (lf 7527172396562072010796) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321741) (lf 1044953871208480856) (lf 6510321741) (lf 6510321741))) (node (node (lf 14161207443) (lf 3227975) (lf 972886377069412422) (lf 14161207443)) (node (lf 26941189316623) (lf 711647914417700880) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 954863185017077814) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 76971182915596) (lf 7315693605) (lf 7315693605))) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702859460757) (lf 783709906502271000) (lf 134702859460757) (lf 134702859460757)) (node (lf 1513262256791060496) (lf 891797947766325260) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1648386740300070958) (lf 8559964871516177481748) (lf 1648386740300070958) (lf 1648386740300070958)))))) (node (node (node (node (node (lf 90119) (lf 1958063) (lf 882786895388737556) (lf 90119)) (node (lf 7896026205551422750854) (lf 3539327) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002839869819446395028) (lf 7822230218754297856024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 1044920335097200652) (lf 5704933395) (lf 5704933395))) (node (node (lf 1677860873) (lf 16376496348) (lf 828753594659684384) (lf 1677860873)) (node (lf 86440483642843358226989070) (lf 864777994370547742) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516147) (lf 8265096193911231774748) (lf 516147) (lf 516147)) (node (lf 53332287348821) (lf 828752499644497956) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 25840603750407) (lf 3408159) (lf 9076626836764408348708) (lf 25840603750407)) (node (lf 3825524773) (lf 105561572507683) (lf 3825524773) (lf 3825524773)) (node (lf 12953551032) (lf 7822338316140471222316) (lf 12953551032) (lf 12953551032)) (node (lf 15101305045) (lf 1071984265065775208) (lf 15101305045) (lf 15101305045))) (node (node (lf 29139004497941) (lf 3375437) (lf 1108015258624950352) (lf 29139004497941)) (node (lf 91276186993368266130636814) (lf 7895981161854204739600) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906183) (lf 7822320312737077985344) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 6125057699778824273932) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 1335443) (lf 7852679221) (lf 6789149498030877360148) (lf 1335443)) (node (lf 48930482233353) (lf 1008895936393117712) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091735) (lf 8265042148516679974936) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 81372115107860) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 900803498022609030) (lf 3260675) (lf 972878680487821344) (lf 900803498022609030)) (node (lf 53328528793625) (lf 819749701120606252) (lf 53328528793625) (lf 53328528793625)) (node (lf 1466523) (lf 7896017198347805163550) (lf 1466523) (lf 1466523)) (node (lf 6510288969) (lf 1062940781927301158) (lf 6510288969) (lf 6510288969))) (node (node (lf 11745222795) (lf 3375401) (lf 1098968476817162276) (lf 11745222795)) (node (lf 7046897713) (lf 112158642372675) (lf 7046897713) (lf 7046897713)) (node (lf 97926681115941660810297348) (lf 819750798149206062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523603999) (lf 74772159660040) (lf 8523603999) (lf 8523603999))) (node (node (lf 117108525703317) (lf 3359063) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719405) (lf 7896071233846752313360) (lf 3288719405) (lf 3288719405)) (node (lf 13758980235) (lf 918844283602698312) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 1107962482066325516) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 11074084997) (lf 113039213249465437307715638) (lf 828744798566613014) (lf 11074084997)) (node (lf 119309428007061) (lf 918841536568459288) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813337) (lf 8264852999531353325596) (lf 31339772813337) (lf 31339772813337)) (node (lf 9002984002601856041108) (lf 747682760361295894) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 24740957921293) (lf 3178765) (lf 1044953867785797664) (lf 24740957921293)) (node (lf 87046201075363972919787536) (lf 1008913530592428078) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12684992669) (lf 900806795349000222) (lf 12684992669) (lf 12684992669)) (node (lf 8265118743802991411352) (lf 972878684984377400) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 18143082815497) (lf 3473717) (lf 9076626837863919976486) (lf 18143082815497)) (node (lf 26941055131685) (lf 5829855753602429288464) (lf 26941055131685) (lf 26941055131685)) (node (lf 12027736550504384708614) (lf 8264961099116549947444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709958095064) (lf 1044909887320358920) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 47830433718291) (lf 3408225) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282405043) (lf 963849493550907408) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 698136016694919176) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 6789140487533087719438) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 4764852231) (lf 7986815033) (lf 972859988790083606) (lf 4764852231)) (node (lf 85835946946058649289785356) (lf 864776894858919964) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362543129) (lf 7379517370382741323804) (lf 4362543129) (lf 4362543129)) (node (lf 122610110881991) (lf 108856349032475) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 95118293082253) (lf 3211543) (lf 828752495148138532) (lf 95118293082253)) (node (lf 1026915284114751620) (lf 963870386754863158) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575583) (lf 7527082324569524437036) (lf 12953575583) (lf 12953575583)) (node (lf 1810635) (lf 1098986071620747332) (lf 1810635) (lf 1810635))) (node (node (lf 79724123619464) (lf 3440961) (lf 9076770962947600744504) (lf 79724123619464)) (node (lf 130303739125901) (lf 8264843985735028801552) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745223) (lf 1008905281033994292) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 666609712812425228) (lf 1892547) (lf 1892547))) (node (node (lf 118208171548823) (lf 3342703) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025196665124454420) (lf 7895918115857467949080) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130855441318030) (lf 698136016963354636) (lf 130855441318030) (lf 130855441318030)) (node (lf 15906676909) (lf 9076626824669780443150) (lf 15906676909) (lf 15906676909))))) (node (node (node (node (lf 1106053) (lf 15973843176) (lf 1098959680723746836) (lf 1106053)) (node (lf 31337759301653) (lf 711647908310794256) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772698647) (lf 7084369463003828371480) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 1107970729880502284) (lf 14295916691) (lf 14295916691))) (node (node (lf 79791760533807327459983364) (lf 134156258083004) (lf 1107976775717404704) (lf 79791760533807327459983364)) (node (lf 86441664369572064459407374) (lf 900827138461597726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 417819) (lf 1008892086894460956) (lf 417819) (lf 417819)) (node (lf 53332287348809) (lf 972867689868099620) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 9961448981879765196806) (lf 3522847) (lf 8560172045895129923620) (lf 9961448981879765196806)) (node (lf 3288653833) (lf 918844280247222307) (lf 3288653833) (lf 3288653833)) (node (lf 680003) (lf 7896161321232462676012) (lf 680003) (lf 680003)) (node (lf 14832804045) (lf 630578719991365640) (lf 14832804045) (lf 14832804045))) (node (node (lf 46732801187861) (lf 3490125) (lf 9076897092324469669996) (lf 46732801187861)) (node (lf 96218744414351) (lf 7895990169053459496976) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502109321) (lf 7822338327135587500096) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 7305649320498383061004) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 872488965) (lf 16443662517) (lf 1062930883168043028) (lf 872488965)) (node (lf 84628054252200188107210772) (lf 79173293465616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 135802102669463) (lf 7896161310237346398232) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319301) (lf 828747553519894548) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 5033287691) (lf 3350935) (lf 891820483057057824) (lf 5033287691)) (node (lf 18143888220177) (lf 1008900885470511148) (lf 18143888220177) (lf 18143888220177)) (node (lf 4362575917) (lf 7896026205547059920926) (lf 4362575917) (lf 4362575917)) (node (lf 103971162662587912732344344) (lf 107762541953072) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 11745353871) (lf 3375405) (lf 8781623046772594769956) (lf 11745353871)) (node (lf 10920940896786177097736) (lf 1008922877850550356) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 117111478853765) (lf 7896107279136445759534) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827031) (lf 738665108900970504) (lf 1827031) (lf 1827031))) (node (node (lf 99516339626117) (lf 3539287) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288719377) (lf 7822320286348798918672) (lf 3288719377) (lf 3288719377)) (node (lf 44535388921925) (lf 963880279876485192) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257831) (lf 9076861010750892507148) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 13221601413) (lf 135805928259766) (lf 6125057705276382412822) (lf 13221601413)) (node (lf 972878684850667668) (lf 1008895936929988632) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543159) (lf 7527046286976412385308) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254343) (lf 85222218137622) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 80999653353768227677749252) (lf 3211535) (lf 1108016358136594464) (lf 80999653353768227677749252)) (node (lf 1351843) (lf 954862082686738484) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 7896161313535881281566) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627771322520) (lf 1071957876786708536) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 44532435656717) (lf 3408183) (lf 9076770953051996094502) (lf 44532435656717)) (node (lf 26941055082509) (lf 7379382255796850196496) (lf 26941055082509) (lf 26941055082509)) (node (lf 118210990497927) (lf 8265006135112823734324) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101296856) (lf 7305793433487435923464) (lf 15101296856) (lf 15101296856))) (node (node (lf 47832447000599) (lf 3309923) (lf 47832447000599) (lf 47832447000599)) (node (lf 16308953267) (lf 6420169582758764707864) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097464516) (lf 747682759421771784) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943819) (lf 7969732108252646506510) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 9597689991) (lf 958521) (lf 747687700647411744) (lf 9597689991)) (node (lf 85837127663780156267462668) (lf 918841536836894748) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719513) (lf 7379562406379015110684) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415255) (lf 118753161642011) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 112710479093893) (lf 3375385) (lf 972867685371478052) (lf 112710479093893)) (node (lf 3691372583) (lf 1008913531129298998) (lf 3691372583) (lf 3691372583)) (node (lf 864796144030826654) (lf 810742499382820908) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826971) (lf 1062958374113345606) (lf 1826971) (lf 1826971))) (node (node (lf 9731932296) (lf 3195205) (lf 8560181070686570725444) (lf 9731932296)) (node (lf 846771849111306380) (lf 6641539514444890226704) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729796874309) (lf 7896107283534492270646) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 6051207673089068548108) (lf 1990851) (lf 1990851))) (node (node (lf 100615985488019) (lf 3375481) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322573477) (lf 7895981166252251250712) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 76974068596748) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676909) (lf 9002983963562884136974) (lf 15906676909) (lf 15906676909))))) (node (node (node (node (lf 1597573) (lf 1933544) (lf 6789140490831622602772) (lf 1597573)) (node (lf 48930482233367) (lf 783705504496336912) (lf 48930482233367) (lf 48930482233367)) (node (lf 65424633159703) (lf 7379562404179991855128) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 85221681004558) (lf 1744981) (lf 1744981))) (node (node (lf 84122371432581) (lf 1040449) (lf 5369102368) (lf 84122371432581)) (node (lf 999903581552459918) (lf 1008895937332641822) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564861) (lf 8264916051025648255006) (lf 1564861) (lf 1564861)) (node (lf 48934106505241) (lf 1107975678689460260) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 87420906365063) (lf 3178789) (lf 8707755005684329529380) (lf 87420906365063)) (node (lf 7046750217) (lf 1008916280780783688) (lf 7046750217) (lf 7046750217)) (node (lf 1728707) (lf 963864886713696300) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 9076437670186895654920) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321931657363) (lf 3342673) (lf 86321931657363) (lf 86321931657363)) (node (lf 131404458746023) (lf 8264952072126085890064) (lf 131404458746023) (lf 131404458746023)) (node (lf 972888033719779464) (lf 7896161332227578953792) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1892455) (lf 9076536751577721241612) (lf 1892455) (lf 1892455)))) (node (node (node (lf 1409392645) (lf 1103514964915290292) (lf 8707691946493453205524) (lf 1409392645)) (node (lf 84122774184073) (lf 734173610880778264) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 963853891597418520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 85222083919892) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 13624254603) (lf 3547567) (lf 1098986069003108384) (lf 13624254603)) (node (lf 53328528777233) (lf 94566456254508) (lf 53328528777233) (lf 53328528777233)) (node (lf 4094009373) (lf 7527136360068471586846) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509769) (lf 127553751547952) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 26939175854093) (lf 3506477) (lf 9076861023945032040484) (lf 26939175854093)) (node (lf 7181033515) (lf 1008923975214694486) (lf 7181033515) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 918829989951537198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338129) (lf 9076536749378697986056) (lf 6510338129) (lf 6510338129))) (node (node (lf 7822122132367603810436) (lf 3359067) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416605713) (lf 7822338300747308433424) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162573) (lf 8265105227498765598796) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 9076473702282449567758) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 7231862348606289805445) (lf 974965) (lf 7305649325995941199894) (lf 7231862348606289805445)) (node (lf 253979) (lf 83571339976728) (lf 253979) (lf 253979)) (node (lf 4362543157) (lf 7084333436405832597532) (lf 4362543157) (lf 4362543157)) (node (lf 52232641372183) (lf 90170355646496) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 86321394720907) (lf 3326223) (lf 7231871364596804927524) (lf 86321394720907)) (node (lf 1351717) (lf 98966986276916) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 963857190132301854) (lf 4228309039) (lf 4228309039)) (node (lf 778323) (lf 891820488761327684) (lf 778323) (lf 778323))) (node (node (lf 44533509398537) (lf 3359035) (lf 1062950674377408560) (lf 44533509398537)) (node (lf 90671650296583557193433100) (lf 8264825971336519286800) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 900818889976905780) (lf 1646665) (lf 1646665)) (node (lf 942187) (lf 891787498379329544) (lf 942187) (lf 942187))) (node (node (lf 84022336846697872777953286) (lf 3244397) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 64324987412517) (lf 7526974227183351070744) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854107422429315212) (lf 882790748243132424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639370194860933196) (lf 7969741115451901263886) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 10134610055) (lf 860249) (lf 891802890870751264) (lf 10134610055)) (node (lf 990878240020267148) (lf 1008913529384468508) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845495992472) (lf 864776898818342940) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116066455) (lf 130852286480416) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7527046280383705464964) (lf 3522841) (lf 1098968476816900132) (lf 7527046280383705464964)) (node (lf 127005338427527) (lf 900827140743299136) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362543137) (lf 819749698637578284) (lf 4362543137) (lf 4362543137)) (node (lf 999920077649821850) (lf 130852286480464) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 10134659219) (lf 3342661) (lf 8560262135479863541828) (lf 10134659219)) (node (lf 1062952877763625100) (lf 7526983229984559317008) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 76969035431948) (lf 7852597349) (lf 7852597349))) (node (node (lf 118208171532423) (lf 3219847) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973625493) (lf 7084333434206809341976) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513262256791060552) (lf 828747552983023628) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826438291503) (lf 6124994653782087483412) (lf 69826438291503) (lf 69826438291503))))) (node (node (node (node (lf 1597575) (lf 16443662515) (lf 7969732111551181389844) (lf 1597575)) (node (lf 48930482233365) (lf 878307490117713936) (lf 48930482233365) (lf 48930482233365)) (node (lf 93696104703966975552176150) (lf 8265006119719660945432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327672045637) (lf 1044920335231418382) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 684626317392527492) (lf 3187075) (lf 135247849455648) (lf 684626317392527492)) (node (lf 35736342749213) (lf 86869874860062) (lf 35736342749213) (lf 35736342749213)) (node (lf 1564851) (lf 783713205037154334) (lf 1564851) (lf 1564851)) (node (lf 53332287332377) (lf 891803996086911014) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 10671497359) (lf 3227943) (lf 972867685371740196) (lf 10671497359)) (node (lf 3825508361) (lf 1008918473160097859) (lf 3825508361) (lf 3825508361)) (node (lf 46734412128261) (lf 810743598894448686) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523620447) (lf 747672307484590088) (lf 8523620447) (lf 8523620447))) (node (node (lf 117108525670547) (lf 3424597) (lf 117108525670547) (lf 117108525670547)) (node (lf 1071952929991475342) (lf 8264961079325340647440) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663051) (lf 963875881829974080) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 891789696731316236) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 4630683653) (lf 8523800631) (lf 8707836061681529323540) (lf 4630683653)) (node (lf 119307280507017) (lf 810737553325326360) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 7379409283991684235292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 1071941933398343700) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 7453250302387237781643) (lf 3227913) (lf 118753162035232) (lf 7453250302387237781643)) (node (lf 53330676293657) (lf 900827139535339566) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581245) (lf 7527172388865490616350) (lf 1581245) (lf 1581245)) (node (lf 123709622493337) (lf 135250333057072) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 44531361898505) (lf 3309875) (lf 972868784883105830) (lf 44531361898505)) (node (lf 11745452171) (lf 123156242088032) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504451858498) (lf 963865986225324078) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6510288929) (lf 9076545756577952743432) (lf 6510288929) (lf 6510288929))) (node (node (lf 7822230220957885309060) (lf 3490139) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 7896161305839299887120) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 963886876946251860) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 860261) (lf 78070694543374) (lf 860261) (lf 860261)))) (node (node (node (lf 2617319431) (lf 974953) (lf 9076536757075279380502) (lf 2617319431)) (node (lf 1269907) (lf 810737553593761820) (lf 1269907) (lf 1269907)) (node (lf 466997) (lf 7379508363183486566428) (lf 466997) (lf 466997)) (node (lf 103367511432038939215151126) (lf 101163324604448) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 112710479093899) (lf 3490065) (lf 8560036937906308562980) (lf 112710479093899)) (node (lf 125906229502117) (lf 900819991971561526) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 7895990184446622285868) (lf 8523341871) (lf 8523341871)) (node (lf 679963) (lf 972885282054144068) (lf 679963) (lf 679963))) (node (node (lf 82209907429036952849072140) (lf 3506491) (lf 1108004263508508720) (lf 82209907429036952849072140)) (node (lf 90673421238057828838834188) (lf 6420169578360718196752) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 8265096207105371308084) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 8560262102494514708488) (lf 1990885) (lf 1990885))) (node (node (lf 100615582834835) (lf 3211631) (lf 100615582834835) (lf 100615582834835)) (node (lf 93089501971846011145191444) (lf 6420178589958019465240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966907023) (lf 1044920334828765192) (lf 14966907023) (lf 14966907023)) (node (lf 15906726093) (lf 828740402130911246) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 13355901063) (lf 13872483031964266987576) (lf 1071946878649925664) (lf 13355901063)) (node (lf 1302559) (lf 783715955963707422) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 7822338307344378200092) (lf 499763) (lf 499763)) (node (lf 9076770979996205891734) (lf 90163174998043) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1171471) (lf 3473693) (lf 828752496758816804) (lf 1171471)) (node (lf 1035923583015338118) (lf 1008911876090232867) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 106115624304824) (lf 7822320301741961707564) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321693) (lf 1062968269717995608) (lf 6510321693) (lf 6510321693))) (node (node (lf 7748434236364146507923) (lf 3260743) (lf 1044943972181082182) (lf 7748434236364146507923)) (node (lf 61026184060967) (lf 6420241635954756255760) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485877768) (lf 8265105215404137693238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 972854491231813644) (lf 7852564549) (lf 7852564549))) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702322458773) (lf 6715425574329711493144) (lf 134702322458773) (lf 134702322458773)) (node (lf 1513262256791027728) (lf 891789700288266252) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1958123) (lf 738671705165398036) (lf 1958123) (lf 1958123)))))))
set_option maxRecDepth 524288 in
private def p36040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bc62c68538a5df142c3d2864f0a894bb68fa897aa5d725844c152e9801e006c31b83fb03754b9e42f91288cd308241248243223e4074328817325a1199633486650ded4b962179128a5c7089c83c52e1a0f2054c87649f18a121dfc30c85268d03144c2c289f08cff19fc3758680a5bf1ad4305867ca5bb206c3c88772a5b7002408552d98c36149a96bc50900d6157432c92cfa59a4b3c0ed52d58d9e152436452578f2218cc92b51af8a2246ba969c21320f14b46285854503b24b3e95d897ea59b1e9432c8544a59708fc03880a4887b1edc03a8554887710ec24f843ca593010c0b1928aa58f018c14081d8a58b1e143e252c393d62342960c66d0aa94afe009800f03f94af600781fea577278c475440b8b2602a2203c40b0932101a95cc72f0a9219e295bc707256b1ca43a351f3810247ca959c1e70e6219f2958c72b0e950816021809f003203da100c20500360802957d2af256241f418f90a8a5630c8c1959072a55f3cac79183211e394ab6167804d05c54aae234846518014aa62d185e4a54f05dc0da46bd8e0e1af43a352a58042037c8db52a38e161d2a49ac9e9126902ee2f585e3017604c21c5c33507154a863ca82ea8c6318c437b529f816603ca94ec49d092e1cb414b529b824a00aa181c4eb09da0c0a94cc4e9086d4a5e0bb81fea52b032c640529389ce1402948c17703754a3e0598130a51b1cbc37b528b816603da42ac81b106d2146428876510a9419e3459066a503139c28151c784ba471c37b419f833e4a02944c2d1250f1ee4181528389ca481a911c6e30dce178a3a7d22325051d363a786e30e9925464f98950a50b14443c8853b0e2618fc8cb5283a5062f6414e8be8a5070a8c1578c46a5031c4c8cb527fa4fa49fc16082ab17c149fe93e8be90552307a93ec2a3057a0aec65d527b86e20ddc19d80f4a40713b4901427b84b609ea7f7cfef05820af415b8bd2a4f302cc07a527784c2096c07a527585a60cec0155273968e2d141508b56a4e30df45c6526f89ca13f2936c11b02d9227e44f89790a8549ae00e8772a4d31e9c2a1c50b0a85499e37785e4a4cb0f1c255526385a21ed43b948ab924622ac4c08546a4c31ed403982fea4bf0294054806f02d549764fb88bca4b7494c4c8525992f227d445d499f93e6267a92bc5110b1e27c60248538916322c44f852558a12149229fc50b0a7d494e4fa8978a4a34944929908d060a41f2929c31d062241ba928d07121360c2c842524f8dd21bd42e8524d98de30fc1528bd4a49701c40505249828e05540a98fa0a48f01bc922c0750bc9490e03c92418102179291fce791ce2219473a523d8a121de42b78524a477087c30d8c30a4731cac3a35237903a1bda7b1cf6302a204dc7df4f639ec605147be5235906a222a07ec177036d03e607c801101f948ce2f982ab02bd46c627591b0a4631c3c29585d0a45f095c26c81c905151716418882d0ee50a5612e82948b7f16fc36985c4a45b197c915d1ef1211488e15e82b705562f2a7f7cfef17b20ad460f4fef855e0aec63a4fe58e2a22320dfc88b111a206c3c58772837306e400981be8a0f0b3c023879307f20ba2282c507092e1412054c0a9001e029a7f1c0530a69228e00688a3114123ce4f988f29fc31ef43dd8fe31fca3fc47f08677086a214c439881b1fdd3f963dd887d10e23f9c7f28677244548a63c38532a44f0b442158300a44b18dc36446398cd61552317c62f0c721bda911c43522c548863db921f903610bc429521d879e12aa7f5c17704053f8e7f18feb10ce3f827f1c86910ca3f8a90dc511059e015401552198c161bda2e4c78d0b9214ca90bc9f711c127764fa89dca42b1e5402a8536a427270c4ba51639036214a48dc179095522be457891a817f098405f49b593c626d23cdc7990f36458a904c5a30ba124169048904a4231ee4180520f85a20c0a906c17703f9482e09783a0a41327f44e241b18362067c01541ab833606ac015520786720e8213cc71304f148163878642a4071ccc12e812f052d47ae12d91eaa4030b443dd8302a3ff12f428151fd92e2232e4f588caa3f712fc28151f984b647a28fbc97313af278c471494b93d6275a45bc8b7129547d64fb896ea3e71eec18049a793fa269a8f8c8df138d24c64fc8930935b272c4d651ef916226aa8f6c9ad139625528f0c25b23c147ae38b91e9897a09ea8f3c7150bad479625d91cca3c725144f988fca3c31c64265827aa3bf0ce41ce51dd8eb6213a8edc2d920e547663d8884ea3af2ed414e8cc6a3ab12ec27e51d388e2467a8e8c0ef04f5473e16982d50955473619c8374a39713243f8888e916722cc46e815e91f7259446fc9f911f522d645a88dea39311dc84851c782fa0a528e2c3e312ca250e4fc8942a387145428b86f6a3831a2c3028626a37f181432f51bd878e46ee19c84c1095546e626181a5232d22e645c89a70cbd46de13d8277098606ea8dac2ef210946ce1df841ca36309740f28294a35f1e4429c51ad82063eea49dc9e9127524e64fe8938a35705dc01551a984ba0a5a8d3c60b0c8946964b191a393fa24128d0ca05121b272c48649fb93fa27ea8cfc4b909f946762608370920322d4480519b84aa031c136919982be23ec4fc88d884f3096c0d38278a32f096c13c51958b4a173a8c9c7d309521bda8c8c5a90bc5) (ReplayFast.packedGroup 6 0x449498580d492f3193436686cb03fe1c1c396874a914322842c9911f042e41e2470d35112f9228610480a5008a40740cac20b20f1029e89087531e660eec88880a70b26164488f910b032a031411e809f0026011480e861b16a605d45aa885b8c1618f6388864282eb193432792e50405031688f87531e664444285905900d619440ba82cb0f4e15144bd89f712de2284470863d013e00b40228043203a3e440b9861b001a064406285228c7b1944285806b0a8a25e44fa89b112f627dc47082430cd2407483c8173007e186c0c882a10d5d05d6888911f20b2194403591210ea63ccc28590db02ea0b443d7830104861034216901d225205cc9674195a2421d4c79991110776029c2c8910b0b26447c04e93190c7a4be486d87a700da3e4401d850b02d64c7c23c847b07a612e40ca83fb261a449c2a292ed13e1065683c87a700da3e4401d850b1d1a407413a861b04ca06545e888e305de278c5e7897f023a151432682008c7b44843a98f3322220eec053859122164c647c8803b013202742c9911f0a163a3482c806b0ca205d43d3854512f625fc4fb89e312de238447589f1224e41e41f2901d07f611e423e840d03b605c40dd81b50c7a47a21f2c03b02e6186c132819082eb444488f90590ca201ac89087530882142c86d82d10f5e0c04206842d225219fc966897f065e216c4f1892b224e23ac4f481db128e05d40b983e5203a0fec6045319a2220eec053809d0b22442c2c9911f1d1a058c87690791f9a019c98e90db0f4e0df49a9905926324bac23c847b07a64d5c80e8177241a0a5e101873109ce0a5a9abc0670a1600fc30d89f1224e4d5c2a2897b12f225f44fb89f513d623844d888d1032606543578009054204229abc64d0c9e44a48b1c7ab22c54bae3d382cb081a10bc1789129124a4bac97753199f9a019c98c535380ce142c32882810a8a4b444be800926a327ac4688108a63b3f3483c911f22223a3416887af244e0c0482c842d084a1944140867f05222f9a053ce8d263a028c0538049008a010c124910b203a3e4488f90790c3609945d7934b16c54c7698e9059047a0294024804500864d5a98ed31d21b61e9c03693511f224d4c0528049008a4d5e8859355a03a3e44746907926aa099488f8bd50c3609dc3898c22a6ab40747c88e8d20f209945ea82770e261c3436753538a1609241218097223e407483c865102e600dc132854512f627dc47081910c2e187430d912722161e1429cc5110a714d460218163014a41e47e682810cd14c7616887af06024b14216931ca61716e44059122877743fc1dd877525fa4c2a9a7c10d258625f2985d0ff0f8a1eac985534b8e2609da97ac6f10dda19e242ec85d224d0eee1dd893da1b64d3c87f43bba2224d2c7c890ff25fa0eea292c773068220041d043bba68e442c01d87af05a20bfc1bc850b0f8a1e0c89185b90a4a25d44e1893d21da0d4c97a83baa69743fc9a590db269f0c34876531792de27dc0369316a6974d2c2c99328a6971ebc16882ff060213a402190ff1d1a029405187c502c61e1487690791f9a449c279934b20b210d49a6c85d22514d2e0e08281052232d48e9845f19494d262718437093213f297ec59325f94d1e3d793458b224cba9a1c03f0c3605cc29381db12da4b864fa88e48ea74b843a948558a22013c42a53278c6a18dc993910aa6830fec31b8836a67f168c2f4533d8f8e1f6299dc3fb03714ce6410884ea5831eb4289858725814cde309867ca66b1d9c3b4802aa6673f34988c13b20f121562e685368b97172c2e386f68ff3188489346398a261eac2c386388eaf1e8c2a14753a242215499187750ea21d4c16887af05fe0c043e28379081a4ccc894931121fe489c82c805d266a442c3bd803522461d5c4059111224a161c448911f0ff2086c4f0808f13d622fa99ac58d0b06447c4239110a6671ebc1688301085a4cb698890fea64f1dfc893531580c24bba989c81f095527b6206884e90ab2154890484784361e9498a4757a62644a43d280610a16202c89290ed11220c9418790ff21b6489c168830105fe41642068379259a19644c089c313ca27b43fc8757108d4c4e3d590ed064a0c3c87f90db085a4c1e168830090ab4c4c993911f10aa4c1a971c85b224d2156998910b006a447c99690db00be0c4c87f885512de27dc45e92e3011d4cb63d682d1265a0c02998c7ad0b064cbe3c387c4a65b10b4994532ba4ba023a994d2fd21fd4c9e98993258f5a144c2c38555258a19ac98e5313a2224c4487f93132647436c990c30f21d94c7e2179306a62b018428586510a8a25e44bf89f513c622ec4759314a63b449c42b9128a63702d4015531992de27dc98bc97b24d14c4e030850b05a21ebc913830120b210342169129259a19644bc897f13ea278c45d88eb2626447c10d9315811e00140ed531380c24bcc969808ea6230c94876530f885a0c02986c64d0ca241647f5c2391fd54bc628892f0a617218c8945309909e206c436912690ab142401a852713e2186c42a912707f64072983c86122514c1646f8906a6070d04255525da4ba25ba980c27103794bfe01a89f090ab00d429389f10c2e449c3c28854a5fb21ec88f52fb850241e2978c05325e14be63d79226a5ef185c31a852722154bd62799078a5e700b401a8031203a442c31a85110f0e)) (q (ReplayFast.packedGroup 6 0x6562f386ed0bd50316888850b014e155c89080c5032a447c2b4855b041e3ccc88590db00924d1403687a7014a1eac104823d048644a482c901d0c9e05cc20b81db11d6278c4bf8546919b27d446647db93d627820cac50b014e155c8908e8d21da23b4124840b11c6029480e80130092010c8858f9107da1e5c3d787a90f56436c892912905960dfc0ca806d20b241e40b582650fb60bc4492896113ce1ff644887fc92270d4c3bd85b926791f6e206847908f607f425c811d04ea20fc62e4195859601ac0b984170cb20bc449089e311d606540ed43ed814e155c89087c50eea1e0c89183530b720fb44ba89c313b21f6a476d0ed22423ccc47687af061e436a476cf3311cb029c2af910b2242155c99740c5818a4442471c2451143011405248478f0e211a062c0c512790fb63c3910b0eea0fb401f852890bb010c7c847f9a5f6043a334c00903ad031610780c5223d0a5e09080a8841f029c89085690ab63ccc9a3910a818b0a5c82c80c522421ebc16890ff014e155c9968f33268e1f1417f8301258a442c3c184e9224e448c3fc80a5008a010c80e84071f220fb41ed85b9041e301c3348c048ff3449c82c8fcd21da43fc746824520f20a4480e8407050213cc1ed8505194503160628297852e1fe489448478c6a4bc23fcc86321fd10ce4fe895709290a5e89087af05a210d418040c5a2421ebc87f80a70aae031489492c510b9031687691210f5e0b4487f80a70aae03149a387c505fe0c04962910b0f060e3c219912722460a5c0228043203a101c7c8837307da0f6c2dc835319ce33a4334c70f0bb10a5e89087832246449c3b090ed21fe029c2ab8e8d014602940b18113048a3e441b9802b203a101c1a9817f07da0f6c3078ce8818b43fc1928f32814f029c06280751e66020499140c5814e448488880c5052e01cc86d806f1f9a43b41be87a700e2416402c9079028219a488f8753842e4d4a334d0ed1f9a41e40a0905905020df43d3866905963a342c98541041640743a982f1081a105c89487ab0f8a1d7c42747538a162474492891f13ee25844f5896f130623442a281090c9a000c3a986ca8a832f8c2a08bf88cd34bec3344297a2420a5c05344f79036213214bc29721b64c8479943ed8f0e1e143fc910a852f3ccc0628059003a01f403c829700fa4164471911f00f23f3406287af2222016400e93110ca2086c74688a109ee000c80e884708f211ec17e83ed07ea13941bc84ab072244949a78756908f103421688472251238e03e905925a6031497980791f9a01f482c87af2222016400e93111143142c746808f118225844c192cd0eae44a4892842d08f211ec17e84b909ca0e4425583ed07964074429864d09ed0a5e7e68f3322224c4482c8f331f9a0a5c88f82090f5e41e40b688a1081a0bf41bc93530f4a4c2489448a1a0b23f3483c82811d1a211c894842d05fa2dc42a0c4ed052113de0188541011d0a5e10492f320f204ec04785410c9a1964894842d10a103160628073127903564b088ec818b444479980c5265243fc06a807d052d035687f831321b643fc82c821925e6142c02c800f003601e47e6907902760a0404788bd117e03544fb89eb12de244c3a981b704c613dc1614753a64e4bda1ddc40d03ad03563d7850b00b222f446089f712c225bc4c192cd225203542c6910b0a8219341dd86170a4e191e3a885428a8323044b0898307cb142c2a040d58f5e4b1406a40c5818a01f486d90ff06263cca062cf33018a094402c90ff1e66416418990db00f23f343d78209003a4bcc04788bb13ea2334472907905020f9403c8fcd00b2103496d81d687cb0bf41bc810e877740741dd91270efe188429343bb8f0a206c41b8853078e131420040c5a1fe031414bc31321b5031603c9332814f44843a98f33014e04cc06287ad0b160eec96280a90146449c104823d0492090c024804320b2447c80e907922163e4414b91f707c9031605381330ea63ccc0628647013d031689087531e66029c4508133041208f412488e30146164406248e38ea63ccc89080a7114208f4124820902660124062c0c52215228687f92fd0266028c323c0431f2241e40a690ec814f1d4c79991210c8e029a43ac2d123e5191e3d685130b16155432392c10cee447c325d129258a4b8a323c7ad0a26162c2aa864d20b20eec96293310f8a442c3ba8647014a0114021901d264a447c10893548c8f442c284912704120924121911f203a05d483c861902e600fc5d7852712da25cc4fa89e311ca238c96383e51f9a058c7c843bba1fe1eb42c587c50f0a449c1dd8875223d0eee89390ff0c724d3214bc02d009227c488541758c8e1b9432540d5a03a43fc893840707b6300a053d1110ea63ccc89083bb014e0824450905925f2436c06a85930b22447c8858175013e0114491901c82eb1e9c03682090a163a3404c9079043e40740bb81750a8a25ec4fb896f052e3e4401d89f1224e0fec953847d03761c4c8f4429780da3a340b190ed1f9a0df4975847b052e07f206ac8a120b208240528045203a035488f8923843e41e206ad2f921b602a487680a500863e44022901d0092442c01680130f4e01b42858e8d20f209944bc854512f626044fb89c31192248c0b58bcf081a4afc23c847b023a12e413a80d518b12f3e3d3806d05960bc406ac37f074e) (q (ReplayFast.packedGroup 6 0x41c4282873b09ea362a1fec3fd0c814b363c68536a2471e74891486990d221f489a52c1a0f64ade43e907ca54b1bac37885e4a54341f42b19076a50f41ec2b09076a4d3035c015526182ee4a5c10184eb24531cb48d452158a721e447e952118e1a09da900c143029e3d924f4c9e92226158c89551bd80e2028c9658133237a278c8fbc19523e71ed440382fea37b002c8de89cb23964744220873d23e6434c27985051b1547ce18690eb23d341e48eac97d132a17fa8e5d1cb23a3437418690eea3971584875830d21b146f64e791b7a2660c5419390d2a33748e43958c04a26743c418690dea2531ed417f5127a24e444c2ac910ca24f15b42b09108a24b0c5486e51238a8644864be8995179f17fc39a86cc8e0f1b2c3668707256127f6206820093f30f6c89949d793ae00324fbcc1f17d20a7c5ec49f583fe080c4f9c4eb13d71ccc8d449e98af2158488a49e38f7615524e8c14302b23f124e7c7ad0aa9272e91c872b179d270e4339130938308449a1417da38605f22a3c0650a8d26fe03592d0937b096c8db49bb896e466a181c25d060526e628892dc9347142c966426b84aa09aa143c257050d0a3612b828c92d71c5c8e842db85920b6a136c25504d909be12a826e84cf0954133426984aa09a2290c5090a41148e28485228a531424294428f84ae0a3a145c25705150a2612b828885e30b2c17845458a161512449c881112518ee2b9863a921f25ac487490392d6240a47bc96b11ed256e4e5895a931f272c4d149619396263a47ac9cb11e922b64b088ac91af258446b48c192c22302454c9c3115123564e188d4914f27a4453498d93d22632495c9e9125523764f488dc928b27cc4a2492993e624a24acc9f912b1230e4fc88c2931327e44c4495d93fa2572058c9fd016125364fe894c922b278c48a499593d62652464c9f7119122764fa889c8eb327443ac49b7939e1d62370c9c10dc126664dd86e092bf26f4370495d936e1b824adc9bf0dc125664dc86e08c132664304449592be125249fc95b092923164ae84949187256424a43c5927e0f12058c8c30161229e46280b0801b229c00648a5914a003244ec89d001922a6454800c915b22b4006511f84b64d2a3abc0670ead444612392e8a2171ac495b440b8492102a21ec513087943fe2b49314a1db0b3c95050db85a2498283cc06d24d13f8e2888fe2a0b313948ea45c98a2217224c0c511245105fe12f817e86870b4c1a142ff85a20bfa17ec2d105f909d612d827484ef096c13b427d84b609f2175c2cf05d50ba616782e885cb0b3c17242e7859e0b9a17dc2d105f514d628885348a77144429d45558a2615521e8c2d507a10b8e16782e285270974149429984ba0a62148c25d052114de28885368a67144429947b780fa2602197c7b7065d407603e92f89f9b02049004f918a224852799c71523953a36015876705fd30260ee802a980f23344b64377822200aa1b9c37309360dda602c6e70bd1300e403881097f3060412749e18dc212544f089be8c7700fc31d4677836a008407943ed8b12144c335843c801743b400583ed0622436a1f6c67700160fb487f89df25cd2f463718bcf8dce179242ac78d10a92dc639686cc93db13a48de49e19396257a180c07305a249843da8391072e0c024efc0730bcd24964b0892493ab0a04056810a86030c044e6c423095523464be89eb11a2042a4d5c5a30ba92676024858f259526164be92c3021d2606168843524210c0e1688303052125e620992d692eb1bc4341496f8e5e19f24abc2d1085a1ee417e493d8e6624b62d185e292471c5c95245e785a2179a490c9c7123f27e44ce463b8a121de496c461591f613ea0bed2370dee05f430a46318c7618c2293c5090a4d23ae26284aa91d301f41688435250d19de33b90ec91cb1e742a1477585a21dd2450c1270055217631a82470d95206632d87f98dc226ac4f989ba8eeb10ac8f946779e660ca400545e78f724c3a1f6c8790015031629586c8814f05cc10881da801743b405385570bce002c79980c500ea4484325901d2662442c28487ad0cee09241f6885d014919de89080a70aae03143d692c5224e21b488f464b84862282005d3210015177e03f92c08aff177c37b432f8a2601fc33b85548017031489087ad014e155c86d80810bce0b44180842d0a7a002c220832f125a25ac4c2864b0afd002e053808d018a020489087ad0bce489c82c805d0aae4b1489382d1060210b48948819081a0bfc1bc85130aaa193499887c52216201c3ba87830a12449489187a10f8e1fec4ef89e113ee27ac4e688e9001517ae2ab92c48bcf179c89087850bd5179e06291210f5a22ac053400b8eb2002c0ed40c5818a0164888850b22422394799807100e601bc82c90db1f9a0b2c3d387f90f521eac8929129070a196420b85e68ff343b44728f3311d644840539111268a442c2ad911f0492102c2ab87c50ebe03140378fcd00e6436c038905900b21fe44f6841722511fe61be81330f4e0b2c178891f13d623443fc491d8502043a2a3c37d0f4e0b2c28588ed13c2279c4f5896112fa247c46b854705e2075408748eba1da23ac87f48ed8f8e1fea475c0c511ca3ccc039830d21b5239689088e50f5e4c8a472c8e5222122ae2ab87c490df27dc4ea45eba24e21bc87f45e791560bc2107c5a30ded) (ReplayFast.packedGroup 6 0x744433806311a227547ca8f8f1ed23dcc7c5879d02e60a042a18979062a25f44bf8f971f0e4b0c95d8073021e075c1bc840d251127560058b95138648045b88209048a092496b81d110ce23442da89d4a5cf4b9c9684bada61a4b424eac00b24022f44904816b175923460318f8d221e41d488480ad0f3a0a04468854290cf3dbc82b905526ba02b401d85b500ce034446388cb24a625c432341d180ea10f44e789e3264207447e38fd1062a3f0a0e8c43b13aa018c9789325198632b40e892f310ce3e52979c509015a00ec545c10b15164d82978d35f21ad4b5e90092d725e64d3498752d7a5ae4bc403192fd0ab23e3480c9075015a00dc13282810216233c46988c9122a03442f782c4a5fb018c8848f8f20ee4d8c01d85b5015a0a0406888c7119a042a978d0570ab2415296bc075139e278c97e92f1015a0b2c03292d726be14242b7803b20424c8c0b9810b26c34b0c452535fa21e0c5487d52d7a0ba15bc82a49c3972a2dc4005912713863d947e48fb51f9e32847e5806b0ca24adc7e8800b224e4daa95bc03b0f3a4b449768544994301d44e78ca11fa13fd632186f10ba1270e00589c3172a449c9b04baf8c362eba4e1c00b2402270c5ca912726bd3e4e32886532239301e4ca89709387002c5ca912716e201d421e89e325f6270a433cf8b10ce3e5a4ead05d20a6219c82f49c3801648048cd932113aa090c21d92d7180e3e4c4e1912a9f274c9c95b4c07a08a416c82f904f0e7a10446b849d59fea018c9b3910d22563e4c83d89d50076301c968536780c64c9c83e8fff20ea3dcc837863b02e600dc28480ad05964c32993c2810e7a33127facf6f20b641747fa935d20aa02b431d80370b6a4b9e8fe80d0a24f449c03a89cf25ce44342b7912a972b01249938b951eca4d9c122824924ae3ecc7dc8fc71fa6101c13283db18be447c13b87170a694d9e5b88b95264e002c7e793671fa24dae7e78b711f6a4d347e5865126d3002c7dc873d139636b29b3cfb5009208246508fcb00d619443ce854512fe26d490a873d1f71485635788710c2e4852650c43d10ca3f525cad32700922dc465087870a724d9c122824924ae1afc88f800b24024c845ca536799424c9c9b0c00b24024d349afcb7113964d7a650d32716e232849b08049048a092492b8bd104ee4c849b386bf0e564aa429a5367801648045cac16b080e2e545b18bb316ea4b041508fff07b642029aecf6f26ba41129b0cca113964d829b2c72d05254d8e7c7907704ca406a9b0c00b24024c9c5b8935f82d64d5a9aec2651fe927567c989d520b54d6e03282cb1ffe3dcc8228173006e02b4451535797622ecc9ab9359a6422dd29abd2e326aa0a0439e905aa6ab41ec3289044a24b4d4c8929351a0a641cc87e935122014d4e82790d921ba4d448375125a24a0c5482e907d222a4d4639e86511b594b8e889873d20ed4b4e83e887d20e546be31f91ae99434c9c0248b7100ea10f44f192fb0aaa1d6c29b85a30bd21ccc97182450492495c203843b264a32b46638cc319422114883486990d24b4a971c00b16e24c9c03a843d13c64bec2aa875b009214dc2d185390bd21ccc395920126a205ac5ba8bb30486447c5b192e305424112971c28125c54d46127843b25ae06b49928ca0a69b01d44e753438f520652993d34300ea4c9c9a5c1950f524d129a1d327139e01243c385390a6e1c3c0ca880b13554cf687e856122014cce82d856120ad4c9e5b8800b266601d403992f7264e4a82999c04902d6028a439cfd125b6092492b8fc710e63f4a997c5a7017d4cb674586f6a65341742b19056a64f27a412492f9048a082498c850b0ac6019c82e8f9521be40842078173050202b401b82cb03ae4aec0064ca188a63282992d2c1264a4ba2650c45f19414c9618a9323a0ba0a0483e53218e660a4a98fcfd51fa24c764338fc6a63327a488a92f924ae21cc88d5315a0b615e482e530ba04215e480f52e9a09e0a0483752c1a0a60a0483951bd8b6a4952323c64724a92dc69858b7100e24b044e791bd008a010c02492e900152dc603892c1139e46f402480130016449c11f81ff040613ac5b891a8a623436487e830d21d54c3e7e585591f914c3644e896ca5834b04985c071237a004c4fa5309a22a436418890eaa5834b0400591bd00260124021930b008a4ba611f809725d248069008fb902723dca974cbb117a24a944e582770c862ecc5b18baf0d0e3e4c83d8265203d4b068de801300e227d403892fb13c60cbc00591bd00260124021930b047a08fc04b930923364b5c960920125d14c2e03892e7259e278c4fa9309847a08fc892d101224a44aa967d2cf222a15bc88452fd9f2a15bc7c652e78af215b488751bda37a01c400592e7139e028c05292cb026608f44e5910121fa41cc39e85611b5a193c88387b723d24352973d2cb25cd4bee3d98554a5f3440c2b190fca5ef3f442b18fcaa5e73f442b78fc8a5e3437c2b790d6a5cf46f4038800b25ce27a405180a5026608f47e3910120e6440c87e80670e7a4bae3ce91d50a854ba639e8bb2a5cf46f4038832f25ae4b9611e80a4a5c741f483d886521054b7683e857920f54b6e7e785791fa14b6686e857921bd4b5e88092d3a20e219488152d18b6a48f2967c5630ab2443a8ded1bd088201c400592cb20f64b044e792871396)))) (q (q (ReplayFast.packedGroup 6 0xbc41be8e831cfe41c419890f70502082c10b89270216330c80a90ef000602bc32b8655108e2574874861f0eff1dfc29349c3984a235c0ea828105e20df48384985930a235c087837d21ce08548384985850236b49604541a0f225f44ca80a902662f3c7c3443d838e4d3486c90eb06fa2dc403680d5015204cc98890571d1641dc1408541042e4c8421e911290bb217466181c91add21760e781cb1959071e0e38fc31fa20c447e24777984a1944365cbcf1f9d071e0058b7101aa071c5ca806300da02a4099816b00864c249288867014a2614140820b042e1b2c86f912321b91b2e031907912f625f48fa92c30216043c001837d21e24054877911121ee1ddc365885d0c2e149c874454197c6150414882ef09d630424c2cc2511ae194414092e920f6448483c48d7a6422f8a0e3c0d500da2dc4005807525f602a40528133005a01240218045038d235689586532269071e99088d500c6235c4c28cc3151a071c54580ad1ee6082c7b4498580c64c8c14092e90386072c7b9907505962c4c0568bac91af018c5228be305024ba47b9907f26b602b41c288cf0219235682e90551ede4d7405685b525cd1ff627582988e0f01243c38536887b0a0403186cd0e6a002c0e8810f11aa2794383820b2036217488485b3222e1e0c4058547087a44643fe911c8e0f2dbc5ef40d580da1c1c06a48d182860514838479f8f3e1e9c88a40d580da002c46880d525b63f3c9a685611f95234689380490bfb01cc05245478f561f1221ec7970f890356036800b16e203544f480a90266449c02487870a6e16b4999928713aa05ac42a843d0ac243748968547225e1ea43e2443d8502018c00590d925c60df40e8c10f0bfa235c4cb40d5a24e012403a80a480db03540368245049207447d98fb91f8e3f14279843d0c763f443d792c5080e3f4c1ed85051a9518ee7e383271f8910f67e38fc5061a3f0a0e8c06d0492091421e80d503a2010c5b8863b11a204cc04889c31eca019c6978ca521aa4b044c290e6994b32941408dad25d132960ca93210f524b142038ca5088a115c65693491969270e82b901b20ee43f414093110f5e270c962840722360f6c65248d18492002c4bc88d11f2a41cc6d6906e91a30924697463b8c7623427e4c29109d613b417d4f9582860a049ac4f8d897a465a439c4e7052101b621e806d1f962dc47da8fcf0ca203549b44555807e27c2036c06d087a03545b88873012215547b2c7af05fe2dbe40381948aab2dc406a843d10e604cc036800b1eca090c5b780671f0e155483d90dd21de0a044c2d07906fa26122aac00b0ca206545e889cb264215543d493271b524b147ff861d21013e1e822905b209e330639e91e896df415c80d907716de0a043d592c5268a1f140ba911b22121d7c3108853198210a41484f659eca47448804f65801634bc4e5932126a64d449938dad861a41c2697d053209e0c348284cbfa0b6193c82f4b6fa0ae444c83b92e31f260a046d69365198501b6036843d0c7701cc8fb406d887a03540e8804304122dc40058b6f048632fc7da8fb31f723f447e18fcf1f961e7c03686510e7a15144bd897f23ea26d431d92151f9132fe21e80d516e232fa5cacb95209d32fe00589cb26424d4c5ca8cbf13f327e48954cbfa64e49425cad05d06224142439c00b032a272c9909357172a050c0818873100e34ba5b7c43d01aa2dc45b74ca189d60a425cacb751986050c4394b6f8016272c8924873a6aa41da21ec0d516e201d421e89cf13c621cc1249321263e10ec9928cad236e414c883841721a9279e1e4817e90e72dc406a887300ea4bec4f189cf087a002c8cd932113ce4944993912b21ba27e618890ee93cf416c82e886520bd21ce6508fce81ab002c06a9127048a092443992cf032a1ea49528bd1258a192495886c490e701d44e789e325e215bc899910281ab002c06a887326964bda439c075139e21ca4ead0ef0ac243aa4bcc073014514d63d584f681ab035429a8245048625e24e1c0730f5e0c0a4bcc00b13d24cf49a391ca8a6b14d406a934a8a6b25e406a8b7100164a8499481430502002c12492f924ae101c5b893210a6a02445b793190ac627e4810453583a2010c4e1853525521cac36249c3832a092428881d100861afc4e185370eb6201c17f8866938706545b89321254a002c95081d10086270c06d886705a21ed4983802b079a05fa4e1c74116f525e606a81d10086002c4f487870a7214dc3878555832a4a943d492c50c8903560e8885500862dc40058075087a273c4f192fb0aaa4c843cb875b0a6e171c2f4872b01aa090c43340d584120354468c24910cf46dc88190d50622439a06ad30b25ba4c5496c81730502035489591350e7a194c66a40d580c615e48969131225e1f1c20b83850ff6075c06a89e683a308245b8800b172a270c122824924024b5c0e888671eca3f247d98fb90b6a09945e88277241231e2433cb71172a270c12282490016480410492d703a2234400582452402219c7b98281264205ac5ba48d180162dc45ca89c3048a082412492d7240207444bc88d10b6a002c12289792402219c0ca8bd1254a4c843d49209197e0a049628fff0c9242043108da292f3480443380631f1a406483a9109015a05cc01b82810a164c8454548d180162dc45ca89c3048a4804104824925ae) (ReplayFast.packedGroup 6 0x1edc17f930720ba4c8c1bc840d042a043c46788d3258647d495d891512fa075c161854302e200140b982630ea240842938045048a235a434c61f06051d4e03683030016155c46a42c78016050c2ab8a8d10d21cf43dc87b705fe0de43a9910321e213cc16347538f3a21f43a9905291ab050c033874125d5219e878887921cd219637786f50bc91e7e9768756858f417499182150d7a0b1c48a88d28cab18fc29d461f8a7a0652290c64f0e7a32b2181c00900da0c0c32a85210c3e277c42f911c8c3f21e487e4541816a0d0a290c00900da162443c910113be217c89843038a42002443b861f222a1e7c2a087af20ee01cc80e89df06051e7e00488770a4201b430f91150d0a027443d90fd203a1e7a30fc00900da162c30f89c300e61eec17f920320fa1a143ba89df20ba4c8c46a821717cd187e004800b028a01b42c58585221e02744e1877504864c8c30f4303a0ae0c0c14082171f262f9a35ec0631239195632a91150b26444a32ac5890b1644aa290c52121d601b42c490ee8217042c83e452180da0024875858b21e221f443290e713be43e210fc0d50b6a2e52085d2d310ca277c84140098016002405780091f8601b410f8fcf1f8a164c085421f801601b42ab80091f86087c7e58cc11f71087e7e2858b02170c447e84009843e019c005800900da155c468865520de042c86f85930b22437486b873d0bfe264c4c891f524a6150c3ab83e50ea2438c345880b0a4216cc870410ba0de019c2ab879d0a8625ec4be91f5258626542ff87350e7a43742c790d70ef21b2430b8527000600fc085901304fe1af497446558016234410f8067001201b42ab87a720f225f44c192c3124a219c2c98591124e0df40878655137e272c83d828120b5272e0339079130624943d3837d05e210344be92c30caa0434001899512f647d44f885ff0e7a411420b8ca4937f41d41409054924f41e44c1892512fa4b0c468907121de43a439e89270b6643cc4e590510ca2085c14089be93971e9c0338655070a261640590f490cf01b42ab821f001641e44c1892512fa4b0c3d388d100ce0024433837d021e1954188932290cf01b42ab821f00162344838907912fa26545e746558caa043a3bbc77b015a00ec1a980d323fa4952032c37d028a019405685b5021a109e46689910bf5087e036821f21b22dc42c589e8843f0024036800b10ce164c2c592e322261ddc036800910ce164c2c5931121d60df4889907700164b8c2c8807113961a6410f901b008a109c930929702ee2cdc59d8d3d09da26124e5c00b25c6272c930929724062fea4e5d109222641dc00592e32036272c661923a930b4c6c1cd486780da219c984858913f1219e032800b11a201b42ab886724a21cf443b90f126460df408788cd132217fa433c867261200244c289fd040211ec27389ea93fb10bc4eac86122692616188886510e243e491090f68cab09fc4fe82f0801301b404e800b11a2002483786550b26162c86e90d90e7a34ba32ac00900162344036855721be2614033879d0a8625f44ca8a45162619524c2c00900da43645b885890b0a275486b823d1515002600588d100da02742ab80651b6e092411e82430012162c2c8879f20f225f49618dad20f225f44ca8bbe8f3f002c468905725c6309483b40099b6e090c11e806d0412155c00589850f3e00224c2cdb7049227e46db823d15162614887831121d136de00588d100da155c43385930b164c4483c897d132a36dc73f873d21de0c348804e7fa0e20c348394db78bfe002a6d6d0ef20f6416c1be891c9a971c5c7c64d2f995a1944827823d10f643525dfc00b0bfe1a4434e8bbf19872f449528642995b272c5e24ca5a106458c8404427801644247c785b5252e49847f58427085e46a488e86e30dda17446dd883d1b6d30961408c11a642272c5bd4bdf8c2e1cd436449d5a1be275486e4bcf8e8217fa32ac0670aae082400490df21ba413c974879d048a09242a1901321aa25fc0b992bb08a6075a004c20900ce155c83c897d12fe4b0c95d8009048a092432a905d264640848818173081e075a32acbcf028619525e7cbdf062a4c9480b810f02e62f3a5efc31520a50026104907b20b6050c140810b021e00245e7c2ef03ad2eb691e8b95980e17ea5b8d0d90b124372589c23f047a2a36895887922012a2e036809d001621dc83e93230286187c12189c28c3f002c83e873d2042186c9908b7b0c3e2de24dfd32117cd1e7e29e879f10ee26fa522c00b148a17fa4dfd05d264640843288173137d291639d800a93d321dc86f49e58e7a17fa4eac87d21a9270e43d9102930b01b42c288772229249e83c85f9a4b617e246bc617036d21764f6847a8eef1a1483b90570502085c99089cb17d11b2e24d827a8d7b01c494b465787f6190232ac31520e5187e39586bc8a8321ec87e443d90f6439a057c9d11f7101b6057807300da02a4052804302d5071e92d85fa834306840bf40d580764b42057c0af038e4d347e58fc316e23ed406a806d20f225f44ca80a902663ee4005843d042e1b2a21ecfcb0eee002a057c1c7269a03540368b71015e413c974906f11ae085c86e8bd125621b32057c43d001601b45b880d5038e02a4099934d0106150483c8983124a25f4961897b23ea1e9c03387bd130a11044e1819526421ea442e92c5081a)) (q (ReplayFast.packedGroup 6 0x347d7804320da46248b0806f0146027c2ab803722a201a406791830ca21e9c2a2897b23ea0c348b4824320860c140c891372316141c2c8918f0aaa45ea067d1610b160c448c5403780de00347d780430146002401b91830b16204201bc06f001246340068faf0086028c2ab80b320da4624784806b0ca21e8c2a2897b23ea00dc8c585910ea61ebc8bd913705fe1e040209255071e16b407b9279098e0dc201bc7bd102100368c4800d1fe6033c03780c122c2028c024804722f644dc1b9834f06ee00dc5c140cf801a3fcc0379161019e460c2c5918b10220c440049150819f462483680cf0a7a194433f81d70322462a0ebc0c10b2245ec8c381710b6a2ee20c8d161064e0c741b340cfa2c200de0a690cc801b41b48c49161015a04dc0678557032209fc00681d7008a00dc04f41d780c6458403a80732306454432887a706fa23842a2403781fe458404a8243219a3f24148916909e6454427684e724e1003613f9161026e02b4836904302e6084401b83bb00c62824505800d114a4aec96181d703b20424206865106f20df48c18fcd22a10eee8219161026e03fc0608095219a3f24148826522a2125c276837d04ea2d7a0c8c0cf20da46240c8809b012a21048218173006e0eea420d1611e12090c8b48319064e0c3489b87cda3161d4c8a843bb812a08248b08137015a018c06083bb208643341408265141e28445ad800d2422447c95d8b7b16f21a1c96347538f5e1e243a8d30705fe0ba44f682e6877708240319161048643348b48281141e2844193830d1146462c8a888e70f5e0eec9834191819e458409b80ad20da018c8c48191230619fc3288b55042e433234bc79505d1064606085850b1645ec8c5918702e2142401d85b501aa28845bb8b5112da070c44e40cfa2c204dc07f80c120da462406781910d2e19fc03a80a1008e011489b837320860d3c1088b488d2f41b434b86ad0d2a2d5234bcbb1169e072c5ba4191a312064434b8bb10d322d3a34bd1610522125c25084ed09ce0dd43a88697170e2e9c1d48b8e8ea32d2c5a683a91691064683691890cfe1cc403a867d0142182c024804522f6410c30d821116a5033e8b0813701fe41b48c480cf2086090c866916909e60a040c8850516e50646148829326ca139c3988ba317521a3c5d340cf8412458409b80ad20da018c0608173006e2fe48668265032244dc1b982c9069e285406788cb1149064683681732312011c28380a3231e01d430e91830cfe06442858651144a275a35ec79505cd191e038823d013d18ee02382e28bb321e48c545d380ea15062c580a28a431cf40a1828103821a1429e8c1087eb1ccc14a43778ada461a1b3d13722d2141c438918e8607230c0edc94f083905c62e986e70bb102be3dd812105fd01b60bb8377252d00261cc91288007002400180af00150026001800900da155c1818fcb06ce14847da806b0a823f3c328863b13be3f544d1897f2576065470a80730f6a0c04983840d014e3ecc02283f5013e3ee40b5821704e2076c0b881b48c77000c2a08fcf10f63f1a2a0c06d0012000c2c98fd10a823f1c4ef885f1fa917e618081948a83000c036859310f23f42290c00306063f2c004807300da002c3db8fd50a423f3c2c98fd10a821ed4983842b2639150618181948a433ee42ab87b71faa193c39e87a523aa14fa1b3c06d00060d9c7e78593049218ec7e8436780060d9c7da8fb900da02741818fcb00161a1439e86511959109e23784fc86cf000c7dc806d013a0c0c7e58009001608fc3db8fcf0a423f52181c303001201cc3dd800300da162c7e88589084e3ed417f88071f9e3ee410b800b0e7a466c1b38c34884f1dd47f04303801201cc3dd806d05fe0274001858b1fa216241818fb5100e002c7e78fb90e7a466c5e283678ca63f5443e85e71f8d0c0e11e8fe0858f12ac161c3670f9a150210ac4e309fd074601d85b5038f17ec4c9899123ea494c323410f80ce1d5c1c0934e82170f1c20040058742129419f802b02fe1bac37885e880070024036800b060600144ef80032106042c2c9886120f5042e033855713be420c3d2854312f647d483e810b10b241ec840858f049241d43bc88d125d61cd436486170c6e149c01f8ffe8007002400289df0606019c005806d0aae000c2c9901d021e25f42a183e5108232fc3289130821f01cc3d782ff06f2050c961899513ca043a001c00b001200144ef830300ce01cc0368557038e163c124861f0f6a436c98383790856000c2a183e50f3a210489a40038286019c4bd897d23ea4b0c35e810d20ba415400192eb0ef22f7c29341c78016050c002830300ce00240368557038e44ac877879d0a8625f4961810f06f20e0486d912e821f1af4087905b04fe08f42158200838f002c0a18009000a277c181806700da155c39e92eb13a90016036800520e6071c2c9887b20f5071e839887920f900160058303001201cc0368557028600142c987af0b220bfc1bc81c70f6e187c40581d1221a416c89686bd0b66109a0e8c14300ce1cf443d90fb220a4b042d981d0838f01b42ab8303000a164c2c8800b0286019c434880b042a4434898912d0f4a16cc0e38542842b202c39e887b220e43ec88292ef0b6617e2002c00b02860c0c033800900e601b42ab82c70b1e1d4c881910f21e213cc43191350f72) (q (ReplayFast.packedGroup 6 0x1cac9588bd104621b943738075030217a401592fb0cda05fa5dfc2ef088220fc2104a0b82d605bc1b7806f14152ec63f680eb06e92e0e5bb8b830e1a362a4ebcc7d01ce275a5d3c2a305362d8c1538bb3171f1c349584b8396f22ddc4fe8b83182e32d41518ba297072e0c15482a5169d2e0e5f182bb16e92de625d84c716ef49345bb82b1053e2f8a5bbcc17053632d25b8c72d23612d56150829f1b152d4e25f8a8c96a31f542e04b4ba46e20da5a4c18704d52cde0d991969627146c3449178951b13942814a8b839e1072522c3bf086528962598701019a28860c7826e942304741d04a0f8f5e0bf2505c047014928263c982e493fb039c13d49f991be23c24f5c4e308d6467a4f4c05105c527963c482e493af1c348fc49d58e1a09ea213c4e3084d272e065810307560a3491988dd12150e9627489cd0749270e11b9296937f1e244cec04705cd23ae2c5934c8eff01dc8d54377906e0f1c47541c7933618aa0c9c6210efd00360c981c7001200348a8400980f20022006c00d06ee3d824c8c43312820f8a1f9c04b07e606f48e7926892df10cc497835c86cf00c42ba83669223013417348d58f2a24420c9d161001a3d840c9830f22a1234e02888d2903f1cc48d44423801e0ba21ffc81f07a10fce0259300872f1e5402a8750872301f4913421980a21e4c1ff82e8832700347b08ff322c225bc8c59187132245a40c98219063644da10ccf09038e1ed4983842305fe0e5c1c884ab0f120fcc26482e4832726448b4901d20da23540068f61027a016c00780812306159418d913704321e2446982e9011e410c1e983f9117a22fc0b9918f242e26540c985fb0c2e18842d6853b22f5264600683251ec125be00683291ec1249e1a184aa923b1f441a149158ed61d7441b491180aa14e2473c6670cc61bda470c0550ea5177602991ae8a6f1e1c29b457f8bba15fa46bc995117d23560068f61005a00cc01891372086234e3c488d187ee0ba2466c78124a9231e3c091bc914b0f1c21c486982ee0a52420c58d0f8917e6385888c83af1eb42c192c4838f00347b081c71082462c0eb88691f5e01342fc48699082462c016800d1ec245841878325063605248a89169226e407402a805120da45ec821805d041a023c45f8995230e00347b0814910d122763d685870f8921a62da85fa83af075c89b87890aae00347b09161061e45442ecc7af0f89075e00681d71ec108660068f611e121e24174821920da176403e8752843300347b08219041a45a41fb90428a6f160c29b4841801a21047b048598f760bfa420c32922c11d5e3d18061005e052c0328542838f00347b081c70bf344dc0ebc31b22c1071e0068f6103ae45a40e385d9a2a20dde187916083af00347b0832522c1071e8c69161230e00347b08f0902ae0ca48c587890ea640741748059010201e483683f723063fcc8218565006208343ab8065a4b2023a006cf0922c200342ec91690492019402181c70b12164c8c5831d062244dc8a88073013e058c2fc819187e606420e3c065008600342ec916904924584052807500e601bc8a88305062244dc8c5878926861f12032d187001a17648b4824900ca01242c7925e80cb45847d7815103ae41b48bd8509007616d40e383771fe602b4031884100ea01cc8c191510ab20192420c1d720da3ebc00685d922d209248b0864b014a410c0238173226e0b241a7889d118e034a1bbc00d0bb245a412481d720da01bc32580a5219a410c023820b06ee44da0e3c00d0aae16248c1806b038d075e7d7800d22c226748bd81d70aae164c8c3918b043f054410f41d7801a4584965804703ae44da3e6c23f249517662ec91611e120c64186913703b24542334c99f1331191e3c982e88b0b1ebc9624069878e13a421c40378dc619f2006c00d00ea00dc034455589824732034c8110f66462c8b08c0305fe01a201bc00d006e44dc2a0c7890b1614863d687c4877706b48d340cf83c205fa006c00d019d0da60ef9274801b460c8c48369001a461a162c07125c900367848037226e07648a89183001a04cc8c48cc12199076602380730ea504263c482e6819f033c8c54037a2c204240ec8591006d076600683bb230e04240b182d706e645847d7834f03b20b1429041d9809216142f088110f0e1c1c0ec8538877745841dd852183ae41b2279c60b25190eee7f981090092003409991890382018c8c390cd0e7a0eec279918b0f0e1c1c29c870f0a4215848c1934d0c1625ba290c1c1264248e499344f3863a45821ddc5570b0a16448c192eb23150b160e09189230619fc32885611a01076638789aa82130764836918922f6433410b9161060a4544039831d23161ebc983840d05fe0de418c916900821e0416b800d230e15b40848ff302c63ebc1b9817106ee0d3c2da809d19f904268c4873d0ada085c006813305020424488896d058a0d9c29389f104c6410c30b918f04864cea084c063119a4b84334810886ef45ec16b91611f5e0dcc0b8834f0b6a2fb20ecc1d722c100360ec800c86d315848c343678c36149a0ecc07122c23c240eb9137008e191c8b48327061a1f320ebc31d060a0c648c59151203a45a201bc31d231500360068faf008600dc8c18075019e15048c5419186d20b8a067c191231101a61889150806f00dc8c4906d1fe6461c29090cc806f) (ReplayFast.packedGroup 6 0x45868b085b70b6637ea8b0ce010b723b6a8a8d1370b2245068a083050636373a8a0ce7b061e373289bd137063a0c4473d51379d220c147525135893a12a41ba835104be0984753913500560b3c1828e92a26b127425483751c121bd437485110bae3b8c89b91351d2544de3b082e686a31bd412f86e904c20b4401585110ec2175c1a88e09226e0b9c74951378a223b8c89ac34f155a44ce2da8ef486a31ba437a85110bae44cc37486f50a22175c1a88aad226a37ec2d98e00a26b144489a51338ec214448998353155a44d62dc85b71db544ce1738df0a2630d446f8428983960a22897c711098a48d21cbc7bb01020e5a527c2c1149d44b61fc82e4a253033413647df8fbe1f943b94b6f8a9204bc5b747cf8f9e1bda893c2d305a20e6a892c6ff1691448e8f0804b20d9448615c82bf168944760f881f70055446e30586b30c85446619f83a0a22f1f8c3ee8772a22b20bc4198772a2270ed40438160a22313ac39881f90529443e38e871f1b3d1d963b2875b106d443637f82b71eb5442627581e50521440e39881e7052543f639881e7052943ee27581f50521438e1da808b02c1436e3c885dd0a7203bc13e43618de21bb433e435b86c212041ad4fb38d6a43324bac72f12ea17b27adc4b7018e09b2698c71f0e4232f25bbca4f16ab2d841508b72949f0adc1558c3c946f45d47ad855f22fd19b651b82ad149d16be08d855303290c0e1818fb30b5e2d543368b8f16ed340e302868d0c4d2d5615382ad182d19b66c582a5184d16be1818fb30cda3ed45aa85af055a436c8f08d0315ea355441284af01821c64265906d03020ecc16c90211a62251a836c71920d9436e6618b549f2712bc1d490da99871c64265888a95ef1c647c94af58e3246e22d7cd8b05562e8c57a8b5515ee1c648f0906d01ae03840cb802b0556330a1d1c6db0b5e18921cfc3a309420e7a80cc4c32031438609088070741437e1d390db866a0d7286cc7e90b9d435e386874aa19b069c3215081907a2e9a83fc0e923c141b62659196a02f03a413b4c118d721d32181c3030cda3ecc7da8c109a6324d4836888c98bf40847b2835698b31ee417e4c11a0ee12fc21382570a0a2a34281844108e213346988c5f202e3164608907d89660efc4408335107e24fc4a88be29a63141423884bf151a109c38c91e1232e415406081810faa34c444a8d331aae41e46b94d319aaa34c46b89079874e3f8283bcd03112a341283ac61302fd41b63ea8360a0bb154c954505b897e109a82bc4bd084d415625f888c97ab1c9c270884517a9413e03c82faa08b03341ae5043928a0f8262fcc5f05423552810c4b305b2117c1f4501b8b5602fa62ccd310542316280cc1a504e9405e63e82a11b61404e27291d29fff0d1c1ef4ff3885601f490643039f6619b4181870b0cda3ecc958830297ab075444991a1051d0c0e7f98bd5184e340c25e8db109c2220412b871911162a342828503232e34c422083fb09c60cd46aa8d71096620fc0e483bf06053fce153889518513fae03e82fa9fc312cc1df844505b20f7c7b2836098cf1e3c1724bd598ce2f541508c2698cf0a6c1538c7a918b136412b893f118a254449d8c669fa7254449f4fd1877e11241f04fcf85ca3f2e3c9878f111d3f2625f8fc38fd23f927dcc0e923d53ece7d98cc51f6b1c2c95846df87c625044a48433131e1b7c3134fb3912a331a7d7c69d0c4d3e563ee81be9f27132c4464f8f8b46173a7c3c4cb04f13dbe3ea888c9ed30d741f18f65928a24ca784c11902d932d640381210bd130fe0c08624974f1814345865e96eb16ac7844a6d85e64a62336cba70cda13245368cc505720b0461f8c2516e91f863f387e10ee52e9e3368cc7174e22546624ba78cda2e9c65a4e158e32340625d8a6a921b11c4282466d8cda24346808b8f1c293d86384874681b3038c06c802a9e13045405f4e7f8dda175270acb551b6f13245364dad8f1a14e26b7c8b7134934be8f6841c9a0313245aa8d8b0e3227f41558ba299872e8c048926c998325444844cbf8f6a0bf25b1c07907412436486829f055a0aa45b18bb3098e1c34535490d899219b4536890c995b183c0bf4bdf86124502481c903134924365aa84c712192d565aa8c6f055a31ea486cb550266243463d8bdf23c124365aa82ad121a31ba57bcaf7055a2c5a633c41905020e1a336cc670cda2e9c6d882a1184a31f2633c66d18ce475c5c78c7c994b12ec2814c679b620aac5da4bcf8c1619ea336cba70cda12ec5e785030a0a1284238889517661fac1ba83711112038c3234c2581ce4782608cd710542319a5fcc5510ee52f8e177841a97bf31ec0738bb2979f12ec14e82ab18f609e46d584e1084e140c2828d7109ca11042388d311aaa040c1d783bf105620fc177841b129e254c4a1893b070e12041f187190302465a5dfc83f1add2e9e25d8a6c97071ae491c4b79835a10125a7c0790055282e49d89528cdb19b45058b4f053a0aac5ea8b8f184d282e25d866d141629b63858a6b8fd62232505c4bb184e0a845ea890d8e3227f2336c209054a0a6c1538b79174e2e0c3368c7b01ce24324ebc4e30a05243610485030942282a336c20913ae140c546849f0942138c50580e301b2039c3a686850a0a110439384e114da29ac62c8c6703922efc4aa890d11ea0a3c07f816d0106))))) (q (q (q (ReplayFast.packedGroup 6 0x26477a87a182a216d45c245299dde3bd42da855919f914960eb849d09520dd41a887571dc610b46f080471d261e040228e3d15561ba437a85d71c1214942f08e21026e1e8477a85b519fa14a42b68efe8f4302648998b848a4b075c1a8842d1bc2011c74984a90dde128c379830506320c747538ecd1e0a1ebc3ba82ff13be162c47583a10cfa092414b442d83ae1274254837506a2005400b842d06523c12216c31b1d261e2437a84a909460c3c1928ea71d9a1ebc17f842d0ee61f4c00485248eaf01540248e9306a70c6c6f041d786a2127425483750dea1ba40eb87570f420d4c45789d30092175c4ed809913ba3b6c8b08151170927761a985b9170a0ebc4038cdc93b71bcc3748049008a190c37a85d70f420d4c4ed85b919fa341c4ee8e390ada38da4eec25b189e186c1328e7093b71bcc3748049008a190c1a98edf1db645840a88cfd1a0e2e14351809717d9274e24e84a906ea0d440eb875713a61e824ecc0ad026e034a4e9c353093a12a41ba86f50dd2274a457c49d09520dd41a881d70eae1e841a986f50dd222bc4e9c5d51bb616dc0a889d8915f1e841a9825b0092011445791871c66398c0a6826516ba025c5e6830506320c741058e9d1d823b8480e8e4a915f1ba437a80490bae011402383530ef616e42948e29060a47cc715452984b6313c13280470a5202642c98b85226e04dc0a880091c3914a64e98cfd008e096c627802d226e00244ed8bed030e06242948977115e1f0416d8e9093b7025c7b18b8493a70124023804513a61ea496249d384b6313c24e86e9094e1bcc204864919ce063c68347a18dea1ba46e28049008e01142eb8aab1be20c7470387a90f4245844e985932589274e6f48dfb0dd21bcc70187d98c86186c68347a19bd237c46fd849d0dd2129c3798e0d081219243d0476b972a49523abc75703ae1f641948e070f52381c1a88015002e1274254837509460c3c18d83251be637c44e982ff0f121daa3ecc30f001237ca3abc6f50dd217543ab814906a6020c24e84a906ea1f644ecc16f17091f662db83291de51d5e18d8757010645041a98351093a12a41ba86f504be1ba43798261243601443c485d7064a1f648968649061e3a747158eab0b7222ae3108d068fb30c3c74d4757864a075c3d4814906a60d4400a8017093a12a41ba84a300120bfc3ec87890eae1dae3b585248eef16e43bb47d98012020c24e84a906ea1bd437485d502d2002c2db8b848eaf00243d4801704be098490d878924c610b470c8ec10b7222ac3bb442d894e1bcc2f3875683af0d4400a8017093a12a41ba86f50dde128c37484a70de6464c73d839d085a0c6c194832513a6075c74a8f070fb23b3a4e9c4a70de637c47038df70fb31e243d785e70fb1075e37486f506a21bbc37991930952128c73d839d085a0c6c194832503ae175c1d0849d06ea05248b0835302422e123fdc9d9242649523ecc7730eaf44b441141d7802a005c25386f300aa014c6f88e911d0a38a43d787870bce3aa43b98823258a075c2ab8e8b0eae002a216c4a9094639ec1ce86e90dde1bd4379919306a2005400b84a7085a1f6428c9187063a0c646ef8dd30f5e1e1c2f387731046075c2f147d9885a37141a9849d09520dd42518e7b07421bd437485d71bae16e40909189170910b625484a31cf60e840908351008e2aac37486f50092175c24e84a906ea128c73d839d1c7e096c37786f3085a461c6fd831d06323b8476089df203a102c7748e4b1dbe19f43298c511a1203245c3442d8952128c73d8351008e2aac37486f50092175c022839d06f200b424e8375085a37c42dc8b8502a2002a216c31922c210b23d0c62107ba33a2216c77b0f8e096c62787d913a627644ed89dd242622bc3fd852905b61e5c3d0818f260e38bc2168e409c7f1bd412d86e91c16378c1a98049008a175c7728e3f0b7239da8c4cdc502a2376a8c3d18700aa01246e651879bae011c744518382ae0524700517b88564afa8b4d17b1dc944d66fd85711c013aa612f825d041208841068e851c8a10ac0fe4e7ba26a39ec7548dcd22820ca417f87af1d213aa673d913522820c6c18e82ff0f5e377a73dd1351cf637c418e83051c0e45e46f94e7b8dd21bd41a880490bae12742548375226a3aa4555804923063a242dc8cdd06fe45a473d518380920c7418291830b723b848bc8e9ca3070c143be80450f8e00b412d8cdd189e1f641d789db170a22bc04b916905b62fb40c38e2a9d533a5418e83051d5145ee2b88ef6a26b0d4424e84a906ea1bd412f825b0dd2098490d80510bae44d47728e0b1c7e16e41a98e77989e099473b4ea99d523c1c8bcc7af05fd44d637486f504c2097c90d85d706a2011c016849d09520dd489a8dc5061e37cc17f87af0652381a89ac353226a16e43bd891319ba27641bf921324aa45a46e785711d4145a617f91638f5e204289acdd7061e3a7417f87af06523b82898c57d1db53a361688e8c95572aac8988e0895570d3c1a98e9286a3127425483750dea1ba41a88eb91bea44d42ea8e8106aa2aac2db8eb2a26b12742548375155b097c1308aac86a344d424e84a906ea0d4437a86e90baa458c6f98305062237c40848e06a2c7097c1308353155645842db921b1d420c14005489f8aae227a556c2e7059e1d840154aab84be09845558aad0055) (ReplayFast.packedGroup 6 0x3b9476f8ee90eae392a3a2c6ef0de619f44bf8e031e0616d43a2497f8aae25fc7078e550b6a017410d88d78bf6235c047497f8e8a16d47058deb0eaf194c4488bc68e8b2ee441e8bbc8c731bbc379867d0dea1ba42e88dc51bb6375c6e491891bba37942da86531771177e32b93310e8a1bd43ab86e90ba2019424e84a309fe177c6ed8de31bae374c2b685b509ea37746ca863912fd177e37786f50bd21eec8c1916913b618e42ef920f0242292c2b88ec314923bea525cec11dd2292627a88911755276e4ed8edf0ae23bc24edc5750af63b6a3abd1351b891d169988065093a128c4ed85870eae13fc3a283251bed1d1637a86e90ba20c9437486ef0e8a3b0c7608ec70b6a1cec4eecdbb112e364a3abc9db0b0e1d5c6ee49db8dea1ba499885d100ca127425189db1b8a376c6eb8dd30b6a13fc27a8d8493b709741818065064a39724e9c5470cf9177e25184a70c72177c21c497f9122379232bc97f0dea12a437784a304c209744d1839d0cae17a24d1c80b011925fe10f80651bbe0c3c75248af864a3b2a420d17b1ca51f6618d83251d091d5e43d8dd2843f087c12f82610eae486c3ec857722611f666ed856f1bad1d5e03283290bd5195e0b781308c0303345bf421f80ca0ca403286011bae371410f8dda8c671bd437785e2821f02b409b810e8c03019412f8261243617ae18e8dcc8bb3014c953458580c21512294c7c924c50b86342825f0dd21bcc1308eaf014e38b4321861b0422292c524802a814f097c12d86e90de606dc32b81b480cb019405388771d6d01960538eb71bea097475a82e10a523ac43ce80651ba201240238eaf1d021574190830b1d5a3a64759824913be03548bd8ebf12da3924929806b0cb21512032c02d06460cac2b5831700c23a047568e9900a2179c7168ebf0b0a08241208e5b1c92051c03289a28b0b0184016825d0eae45ec72489a3041a0192294c2e1005a029c75b8df50b0a374419185291d020144716458585c23ad40538eb70952128c02385891d020c841858ead1d3209243dd80a921c20bfa294c25f04c20c8c19583171d023ab474c921b0eea10b47578e490aee083475980d502964caa292c2dd06dd10b6030805f00ba3ac474c87751c910f7619583231d5a234474042e1814e3adc12f826105c200ac16782d106a33a041858e9885c33acc0538eb71bea1bd412d86e904ba144475785d10b6a29bc54980d512e226542da856f1cb6053c1508600814f37d437a825f0dd2098405382e1005614442898eaf1d623acc2e885b50ab22c441a88eb50b2637440a5816f14450d463428eb30dde1ba43a2873b16410b861708eb5014e02343c18df50dea1bbc3748eb306a23abc2e885b510163aec59288911d7e18e42f14351859e3a0424e825b094e211c2c68e2d0a7218cc75e840907ba10b452f42e18d0a127412d86ef09461ba412e87451d661cec5398e5b0a062a5c14f8b0081a3097c1309334814f029c75780d1002a005c0468df51d66493c2da81d710163aec7598eb5093a1bbc37487450e7636ec4488f951d7d03460688dd1014e3abc6fa8eb3029615c417085871d6201840e842e1811a1e0c3e281d78dea1bbc3d487ad0bc5034604680a703ae3ad42c98eaf0f060974759889d1d62156406841d79d5e011c0228e2d093a12a41b78df504b61ba437986850c36190c759924f0b6a15b42928c7f1b46031c04c8bb6814f02343c180550092014c7408dd1014e38b2068c3031cb5029e37786f3063e0c247568e990bce40743d793071d7e3924206805d10823ad433e8653014e4aec4bf90ff1d62160c4e7408d895212741ba835103ae3ae46fa808d1d5e01540248e811ba2034419183091d6e3a643c3858d0bb103460248dd100a638b475a822300aa3a041aa825b0dde1bcc191831f0612034475b8ead1d32179c80e87af1d7e19f472493070ca631445f78d0f031e11b467540d18092374402a8e8100a61ba4379852f0c8a0c8c1848eb70b0a3a62046c1d71bea3ae41a8802d093a12a41ba86f504b61ba437985190ef616e42eb808d06aa3a0402380511ba238b40688eb50c8615d411183670c3625dc63f88c1018e023c5db806100be016c7588e99015e385a068c0511c5a011c6e88519005a096c37486f305c214a492a897112ee232c46082e50f263af432486211ab231fc063818701a10b860238dd105c217ac2bb855f1d6e227475845eb80a238b40238dd1005a49544b88977119623042f580d10eaf051c72d40d1811e001c21680d08bd7014471680471ba2087472d408d8dd21bd428c85d703ae37d475c85b90ef60d44016849d09520dd4046804700a237447168757115e3ab4110832b06263adc74c87af0bd633f492a897711821f642c38eb11d6601840a5808e8fb338b428c86e90de61f6475a48af8eae22ae3c9912c8eaf38b428c86e90de63af432488aa811b1ba437a85190bae075c6fa8eb90b720d44016849d09520dd474085251ba2015c3ab808d07f6223a3abcdd11d020c7c75645298ae23aca046c5b90ef60234104824704723ad47248e5b0aea01740a3932b24a902362dc825d1926096c5f681b9011a0c2467e8e991fe639240e5821b1a121acc75a452584b6313c0228e2d085b099472d41d786a2127425483750dea1ba40eb8e090eae175c771842d1bc2011c55585250a52)) (q (ReplayFast.packedGroup 6 0x49ca057ca3313c20a140e086ef0de6029404f806502c602bc1a8858b0b2619ec053821100060c141708eb4815f1bd412f86ef04c20b4405749e1850a28cc052874505a22782519c6f50dde491a1a8d13706a127862c8915106a30d4475b42858dea1bbc3c782e706da491c03242118de61ba432186ef038219ec7518e9f1d3a38ac328861b042230ba141c283050a27822afc4a9093a096c13080f501f201341b843538abe150a046c6f50dde0d4c2f2808d1c122924027851114663a4c5328ea7060a3ae2532c25f04c20b44040802a9497012c07d4a4994661ba437a85cf06a602347048a4902da12a424e825b04c2010c1b880fa949328cc0468e09095212741b88a4686a73ae45198e93011a3824254849d06e2291c0b18352948f1bd412d86e904c203e4079804f0b9d28ce0468e090dea097c3748261009a28cc7538a472436173c93b8eb91496058c5244a4b811a3824130804d0dea097c52382cf0056144c9334a47948e1bd437785e51d7201bc6f08a33061e3a9a524c30f1bc1291e03a8de1149228ce37a86ef24860234704804d059e1bd412f86ef04c200ac28985e5011a3824130804d0dea097c167802b0a261bbc00485e2811b03040468e21149628cc5238de094973a9c03c80649467023471080c11465074612f826103a102365258de101fe1bd406086ef0bca01d40464a4b81fe1bd406086ef149249040324a499d4e291e1878eb894871c9c1464a3380de02324d1c2a1196d034e12d825d1346096c12e80d294472dec14d8b66943f235c5d48a13912e2f2246bc89511362eaa10fc21f11ae019403d8632941b3adc2b58eb08cdb097c130825d0606026404e802b04b609743368a6514660afc539466d8cda290c14d8a848cdb0ac43364859810221624edc96509f5087e10f88d791ae202c03286f50dde276c0a392410f41276e37a86ef2489268e4d18b5b055a2d9a4d1c2b9053e2dea4bfce5b1cea0c4472c48d79016019403c806f028e1e863d08e9906523a923d0c30f062e3ada10fc6f50dde17a20a3c065001e12a424e8dd1028e371c03c821f0f420dd408491408f43087c03281471b8e01ec2ef421f80ca051c6e380791b9e37441888dde828f019410f8dd900fe37246e880811b9e0df425180ff09520e6c0a3421f81fe087a0a3c0ff026a09740b28dcb05022db209ac7a100ca235c6fa8147026a37440378e1691af054c0a681411b8a01bc6f347a180ca396c6f681370292384c0378dca8eaf096c12e8a0d14260a7c50f40d396ee2ea2061c0d3018615742b98eea81a73b5c77085671dbd030e776855b1df9019606991f300c902be01585130bc901963ab80af01a60b44032825f04c2030c77986330a2600ac023831d0015030e05780d305a21bd412f86ef04c2030c02388d68187019405780d30eae030c37a86e905a21d142e884a9093a128c1b7863310b20e844bf89a302421e824d1cee1063a3a2246bc02b0bf7144c2f140c3868a075c06188d683af011c55640c385a21d142fd80c30ade381c1a78e9081870b443a285fb04be098406181d70a2600ac016897f02a20d3c2da8bad1d2125fe6f8831d1c0d1d5e37a80af01a6023437787830f5e1d5c2f148d79c020d3c00545fb8bf637ea003c5b5000d210672b83191cb9075e37a86ef0dd21bcc6fe834f2659034e0698065226e268c0468065015e034c89b81d70f0618cc3abc58b0f891d1612f82610a2201240154621901617a22fdc34f1d11087e37a853d24cd034e069826104be486c37a86e90ba20b3c05780470056087c032808d0bf618846f9465794a629dc14d8a9a8c43098412f82cf008e00ac28986f50dde178c188880b1c0d17ee130825f059e011c01580d124361e3c2fd8e9d008e096c37486f31cc618842838ee705d20fdc719864904ca29c4188861d1dc23b7c2c987c48c430c3476045fb82a2096c37486f304ba16d42ac8a2314de2a4c588809d148e0a6c72c8311061a39d472e859311a6190c7388e250c362c7210fc513015e127412d84a304ba37f476b85b514de2a4c734826505360a7c71a8a4715f6090c27e41d1859e011c01540d39d423804057806504be096c37486f304c20c44182830d1de6002c76182cf2436011c469850700563b6c71b8ef90c92188453882651cd9030e29e8632800f156401d85fb03a2264c00388c901a502be032808d043e02bc06185df8dea1bbc0c2c80b0bc5030e37a825f04b61ba4130825d1c0e377c7798eed005e460c2b2850b00c2177c32b834f1d220b3c90d85d10b323b8463c8b0f1622030c01580511c76061445e808f061e0c94104820d1d4a21047654185a3ea228c0c285228caf381c6ef8ef31dda460c2ef80610aca00bc37a825f04b61ba4130831b1d220b3c90d85d10b323b8463c8cfd162200ac02882dd1c76354c0c3818f011e497429145df84be09842da86571dc102be10f806504be09840578ddf0bbe195e90d863986363a422efc065043e02bc7798ddf2306381c130825f0a26195c168802b005a3b842b885b506363a440288e3b0c72177c72946398eea22ba2efc05d041a235a057c08d101602343c1826104be144c32b82d1005600b403286f509521bbc25186e90de64cc42e885df0eea216444e85e7074219f44e780af0c72460c3a28ef71de2393c3ab8efa8e8b1bbc379867d0e8a) (q (ReplayFast.packedGroup 6 0x3426233844f1825341e0f2866c94e71c3c5394cfd8a5605c2675cbf119d3119c7bc4ce789a2134c64e4cdd88ce2fea650c1cf045d31e6177844b2275314661a81d517d1313e091802a97db304c6bf81cb19612f2e201840500a20b9a3e9c5a90fa52ee619c84c123be0e842aa837105a202cc03c855f05ba1d448dd8767176f0f2401543cb898246ec8e783cb0ee52eb644e8d98972b02bc2044a478de2178a062c599018a166a37ac6e90dea291c2ea4b8789a6133c6584b8587620edc6704109809a042259bc4d1166d2dde0e082ed083d179e03c85e696c709ec8cb804b25152d7669583af1f762d3e6958d6b209e2d2617783af21092cde2678d24964b052c7bb4b1d879612aa588c10305192c3e64384831b652bee1e584088bf714542fd4a69898229a2556d1a509f52aae027853a952f00841014a939e424214544c07305f52a16246838894e714ac2e74a7181720d0a537c52b0d8205d2534c37107d612aa532c1b304f91bce38986f294931b048664a338e4a0a32513c4d30519283627584aa913b130c44e49fd83aa1c9414549e3890636ea4f0c7ff10061dca4e9c4c3232d272e39785e885bf130416f89c386720dc24bfc0cb222525ae40088050ee51b4e26e89ca87471b4c1d1495f8df63eba491c563256d23b600889228d031e4434041d78546075a1a9c06106a5231e3058fb28eef0acc892460985824482144c725051104de09b8776878b12d45a440398072231a166c50f0c11096616683c48163096405848a784b2229a3a3c4b70e8d07fe39a81fe919b010446648cf8aea4bfa0c9c03f0325232603889c2915f131c4fe489d8e262cda0c8c04d032121063d1838111d9208e12d896a8fb312f413c466d8e6619b2210c78f08410e461f8839086a31e441a847a18a26299235ec0550d7917e625f85f88e0f164438347578102278a3aac05521d91d2e27390fc8e8f1c1489447458e0a1854894473d84f6448c07b46f3a32e09ec05981b08ddf12bc1db84fa8d0314cc38b90da8cf31c0c7ad44838e0a120a336c4ed025e0a6232ac1f9194118e6916828a8c671c940e5828a8c631ccc310c11f235117ae0f284eb086d129e1ce83a101662d3a251c0530c6236b2248c71704f5123e3f88fe489070324136442d8d3a361a210c04d06da0baa20fc421090e107a1fbc491091e257a1eec4850906257a1c8c17907fd0dae3c7836b05cd0d460298654841f23ac397858b0f0e1a04383870f0c16083a170c70f0b4613ca10fc07102ee08dc10140a784be098405341d785360a9c5b3408da3ea02320e8c0770261061614f8d92828f007c935410d85720ab45e540ad85422f4a053c2cf009a00aa046c77924a900be0468185014e1e8405680af00ca02040c280a7015a02bc03287a100f200ba056c0ad1d6e0c8c74040ad865218e2017c0a70dea1bbc01785ec814f061405381471ba2377c05785ea805f1f240c284a70de61e843da81d10722075c194831b1dda387c7298e910a16018409e878f015e0194703801f001e00bc056926305d20b9c1fb83f9068a38ec411820d02e6255c1bc810d119e4b0c46488a312fa22fc4ec875506a6023c2d68ee10aae3e420ebc18503a228347248eb11d6e10b4191879d1d02150c3c780af1306019409a8df51182003c017808f07ba083471641d183a20cac1948eac83a322bc75b4185830a087c057c04d015d06163c180a70dea1bbc0c281d11ba2373418c8dd31016075c170889d0bc50b866f288611bb90746053818503a23a043ec87831016075c74b8633113a218474741d1863e0c6c756880b03a2075e25484a312ae2d8c2f341d19d7e074442b8ebc83a33afc3d792c5101618cc2c388611d6906168a08e991d020c246e840d18096059a061c237013d029e51980a6815f1e3c1b682e6814f030c25180a7093a13f437786e900ca010c05780a5013e155c3a5825b0cda177c0c240af80ca010c0eb80c30946029c24e84fd0dea097c3778261015e00ac168835103a2164c06840af8186128c053849d09fa1bd4377851305c202bc3ab45df8bbe0a7c1568a768bbf29a41508b0485c3096c12e8678815f02bc2f241d1814602bc310418584b60974069ca8914ba0ae454d40d184be096c37786e904c2097404e874701a607fc170802b0bbe2a6a061c0c31cb201cc0538e5b00ca075c42040c3814e39741868e5a814f1bbc379825d014e092411e8a3303a20b442f387450cfa061406889e301860c0c91f40d185a2179c124825f04b6098412e809d01360344015930708de48fc3ab86798bbe2a2415a8a5c8bbf0a741548a6883ff096c12e8a4f01a5061612486ef047a1bcc2f3867d0dea23ac0c241d1814e08f412486ef0de607fc0e887830b16274c47541d1946607fc28981d106a10b8612d825d144e29cc14e8a9683ff28cc12f82610bbe07fc90d835083ff28cc053824910ca02bc2ef897f0b2a097405183030092030a057c16300c9029e37a86ef015e029c037807300ea01c47238e49062219e2053c0af04be09740328043014a03440eb89e10b22164c053873d03fe07f421782e08e7b1bcc37486430dde1d1c7218e4f1c963944711873d247527861a883911c8a392418e8e5283af0db40eb46799ca6202c2f642e18dde1bcc2c585930cf102be057800f00860192142c7831139084612e825b0e9e) (ReplayFast.packedGroup 6 0x46a40e088f309d608bc22a8d6a9d17031c25b883513b636846cc867911f22d744d380ff020632ec39991b122064c846b58d9d038220fc302868b0e46197a72ac03d1c8733e4716c8971a3138366958e03912e35026ebcf791f7a372e947800f253d2d7626f8335075623e447f893911ba24d41c3815b06120d5a5a7c70303121a94316422d810608b25a4c4d709be360a587c733236127e625b8679161d246642186050d16075432f49179b8a0d5a42ec4dd09be33623bec5e910061dcc3ef87910b9d18e619a893506ad16161d783b519c1153642186050e4a18e2240cc1f169231d21b6c9f904690da6381836c86cf4a3c0079278807b00f424083691d1e0d9c3ea802f10b90d9e01e833909020da47478e9509d211ea16dd06d07f6330a01ec7eb098222247478e9706d2120484e84c1068a0f4c09983fb07f2400c1b8907106e600f4169833d0efa0b6c48b891924a6484c72a8835002e010c02791151e42424c3cb836721321b3c36485570c9a15342c29094969306246cc44818fd63a3c4ed836908da12046b58d2b169e2d745a4810305f632ec5efc1e32641149629290f117be3d1a292ce93062e0c8c869448186723a2a1e5c70309620db60c4826a86d304cc1b4836d0796120429289ed1bae39741928dca8a4b04cc1b4836d0796120474785251a1242445dccf2302ae4292292cc1f1c8635aa240c3390a4a01bc039839a87970db41b48e8f13b62c1458084811d1e276c582836906da04cc7018f330fd62ee42aa855f0795202640493070735380e7478e0286db0da424f84ed09d20db47068d0907724242706ce8f0266307c6b58e0d19750db61b484e9093e3a3c26089db15ea35ac63a8e031e66100c6c980c908a63de41b688889c0736846b5882f08a620fc84890ad109e1eac3dc90a90622421a240c3c71c5a07a453643699d1e3a5c240836908ca42421f7c4a507de0dc2240ce8f1d2e42442408a9388ca11a460f44819d1e3a5c8488a9309d6133426089db15ea34ac6d08cbb18ea040c58889071216237c46e893b0902123c6c94481890603242408e0295272a4c4ed8d0895273a5c6958d6b15262d2274bc3b9075e34aa74ac4c114d20dc437483f9111d3956260848f15ee22241fc927a87d713041f58e549d273cbc1858f389d1f3a3c8fd4e918312340a747c50509421fac745c4c11c0f381c4444e89802e00a40db47ef898220cc3f788889d0b1fac4074e0d810e072422890471c1a3c8a73fc6ed1cf7037405f4e77900e0e7a73acdcd264139b62a581948fa71f843e987728a4b130472585249cd320f46bf4e5b8aba3d5a292c525013d39661e384369caf0ebc1778f389cab0d942554e53852a01dc8d44e51898206bc07682749c9f027c725804504e9392e021809e9c93021c7a04e4780e207f2722c2ef08a644ea6e8c5490e5e178a27ec8511f6d10e60ab8fbe86d3374426084fd1a562c1409983af2122396c54983c709560da421c87b905fe01e487d8fbb020632ea1b4d09115260f1c03e82ff0f5e426c190832b20e23c8416e83691c192a4e17682fd15261ebc195909a9ba3130427e8d2b098213f45828133075e2d248488e5b210a35ac18983c7086e3c840388e0d03be3742523c72f148d390e04384511e453906037809f002204c271fd2bf00e2027a18fce3f063e0c4c8374e3f9e3e0c1c78e4e3d929a23e2706c4c100e2383404f4e3b83ca17ac21c87b905fe01e41484e0d85ba383271cc071040538de22a8c1e9c6b010c1b74e339072224a716c13313da3724130802f026a00ac3ea80f10abd374626084ab1ba206a493a4e2b923e23c2714c01304053896039930687970b7c400880507951f9e19c8e0085bf1f9c16f4e0189da3802711c68d237d38860e4841c9c3f070414a4e1d81121ab411a4a658e262992707ccbf1c1d3866393922e92eb01f44ba4e17a54a19ea709cc591f9a0bec03e867e9c1f3f3482781949bef06046fb4e0d808a1002705c935121537ae2578dea9c130ce426287eb111e381e1fc83709c07056c18983869c03201c9054dfd85de44ec41f8c5922b137ee6e691a89bef03041334df58c2a099a6f9c72f0ead37c641c87f31125276e44b89da9bd7100425582d706660d5a6f4c5f121c5291e523867a93b72bd44ed4ce78a92165a4f1d1c3037d276e0998de908da276c6f88c8f1a3213147e180c7076e03e47bb49db8772276c2628fc3191e350468c8dbb09621344232874493b70ee46f483c709821fac444882f106637ac6738c8f13c612c446f846513b537c64f683b91cb537b607f83869bd709740f285eb09d612ac21c87b9067a051c17f4de99b06133c6f484c51f86323c68c8dbb089e12c41db87449bd3133c2608c8f13c6113c25888df12ca379e1dc84fa9bcb13ec37784b118a5278e64787eb1fca12c44f14de3809e190a6f0c06f00ee09326efc241052937762a481949bb7079c3364dd98dc639fa6ebce5b13d92c463938b109813078c6044dd380de028a6e8c4c10956100416e9274916722cc4854dcf83ba32b26e6c12b25350e0e24683830835228626e828c825b04b44504dc984be0f248dd4c4f8d760942094c129189d28ce08184dd1465371e7c98dc5926a23fa6d1c48d070d361e1778c5a9b0b0b7493c4d59833a06bc0154bb985be2ee26a9c0f91aee320422780c71ef1)))) (q (q (ReplayFast.packedGroup 6 0x9da8d5c4ad095e33b28d3d123025119b60fc866ca34b1c4c2794bdf9b9a2f7c01551a18316340a756c8931d8e3ab420d519ba33638628cfc90912a238828cdc90912a220fc710519389b213846c1518f866a12cc4614e21877e111c710518d888e0f8a8c5c011004206ea8c4d06d224606ea8c3c4cb25010f5e49888c307ae0d62411c73304b6473c38b88230b46471c6fd5183899212aa773c0c11dcd45ee25a8ebb1dd545a6011801d02614586223841ca2a31834429514189ae2912650c699194144de25a82551282252421989010daa0f12781c187096a095489983df0daa3c0a89ad1e3078944ce25a81871dca0f12898c7eb123a2222521cc75183e290c0c39047200a4afc953512d877e0f82602c6e3180944a67bc90a502a24242734c83f1cd1449622383de891f132424743e7904a0f9a753c7231d4d44868888d9ca227062c64348fb91f63baa75dc18f1d7543fe02180f4a1db139c65250e38fd2221a86dc4cf09aa360a866c1cb045d410e821893e9ddb1fa4776509d88b6118460f4f47904a3d1a84ac8511c6e456273bc81b109d2dde3368b771ced406e388888a9fe7478c1334fbf912e34aa7d9cd4f1f5f225c6b34829904e20a43ac4f95831e3d8e41583e29bcb1c543f485a31bc93d5e6a7846718153d1e3ea88869e73116c27d4f07892e46a2782c81b0eca213a781c945127d2fe625f850087ab0f541ab467797f223f21c9c04b0ced02e61c980b89dff23e447e8433128a3ffa47ac94d08660ccc336812f03820e6c1768418831b23d44a44183830606344564efd868e125277dc2f307353be61e684aa9def013477ac78905d13bce02382e89de307b439792de9ddf250c1f04eed900e204a775c4b50e06063c1354ee9808a06d24fec4d913f93b9e19983748d2f015434b4ee591fa25141ef4cc183aa1c9420e8cc10515112e2258d4708ae35aa225c4450896353a75dd1e307c5276e009801b013d24761ba837109030134323403d826600f4262891d0e3212044ed84e9078e096c255833f1d361cf2758c04d0096100248ec48116a6131401e81331f8603e448e8eb11eed276e240920313b53ace33290989d3f38dc7348d829c6f20fc4218dc293b73a7c2c289db1c6e3a7c8f0803d123a3ddc7598ebb19f232ec63a8d6b1b42364c771ce191dbf4c143a34e9f93b638dc6848edf20da060444e803d1d3e0b6c8484ee1827e3c8274fceb31d3e3aee1db8e2c9d3f342465d8d6b1b4236645218e190d4a33a2521ccbb183e07246b549db95ea3b8475d89db197631d401e8cf9018e12047588e9b1b261d1c47c88ff234623744038f7d1ad613646d0883f14863e1409f8e9f10a13b8657a8edf826600f474d80f89db712bc1ac4e299d9e38a407b4ed781fa19c2767c019001e03da766c72709c20a2a765c4c5106a1c444474ec789c2290a75ec7c30a9616622ebc70f0bae1bc43244d099a123af2761c6711d83011c2004dab9d821ab43528daa9d8330c43508c269c6f12e454684809a13342471b4ebf889a1bba75ecd091ad53aee80984809d730cfc06f932e9d6f133c27d4e178e5e385a73bc12f1ced3ace60f83b717e13ac61dc83b519f13abe0e781c919a93ab617687f301fe0e7a755c52b240929b60fa8a6c9d470cfc80d439d85a60b441ce412d825a3a8a2d4c5a909e53aa666084188ce3100433882e69d4f21144494ea583ea07bc0154ea3873e4464179802a901320241d04ea18e1e48622c2c7150fd226aa240c03d0902161409982db1d3603e448e8f769d3713147e1491d9d36314c0648d0a817302e448e4dbd8d4a36f274fc16102b617c407f8ddd1b153a760c48f6a9d37031c94a4a8b90862a2a74cc60b0c92191435988549d2b184c37b4e9388aa210c8b34dfb8e66470c6fd4e8b8f1e100a674c90917f323cc11749f58bd206542d48bf88ce310043c98404890300f4282848109862bdc3ea86711b42350468c89db09a230e423386ef12ca24c47c980cb1f8636ea338c8970a0a34ac01e8cf916022c142408cc3105e2bdc3c587d50e3227e4261825b02663f0c6c980cb13c233a465d873320da2bd48f091230e7a06749458019016e0a4c4fa86f70ce217b2674c33509be040c5888907121624c446e893b06b6056c1848386970b262448f85bd0db6188a3bec5a30bd21ffc3be4a0d878e28324fccb8513f234aa4f9c18120d916ee351851b0c461b6c2dd4481807a120426289f30a0a31d44ed8bd918a604cc5ae80f91902032c6744b5d8e2a3a2a4fcc3b1075633e24f9c9f30a0a1314240912f1112222c3ea871513f22d72745c7e9111d27ce2828133007a1314240888b0e2a03e44f949f9896e031c1d5833513f237166e2835c9cab11a404382349bd701bc04f4de59356173c027929e9baf1cc414c4d5389ce474a240c505090233ae63a8cdd912e323a5aec133007a03e467c8d0b13b6032467549f3807a34ac67089db018e33747bc4481906a1314282803d0266383472a80c707563a2c24089f309a2354c1e38b5d1bca39747bc8fbd1bae259494f84eb1262012c6f54b5d93e6031c25b8e930cf22d742338c389d27119c61849f3818e12dc60f8da11b322d741b444819c1a0eac25b80ff020612042688e8f13e6354e25b81331a121d147e18d529d1f225c66c4481983e12046cc8cbb0d4a0da4399932111fa) (ReplayFast.packedGroup 6 0x2a32329c83516f100ee3bd803a8c3b1874824865321791876328864f2099186e30d90070c32403a30dc61d0c3642da2efcf9101d61af2069c5df01a54b9638592e4872f01543d08396a5e7092405240c380e2030a92ac06711c900ee01d9254a5e34c5c0c952ef857a1d0a468c05111a1288e3a781d714462d5a976d25f24fe2d5c5d482a516f54bae7f7860916ae2ea41588b6690df21bc3eb52558b724952691cd23107a349a974cb5523ae2dec5d4829f16cd27de05689f725cf4b9c152829b18e94b9e65d82b1188d4b9625f888aa1bb01cc86e52e38ab216cc3bd854300024952068c04501a14b860c4867706d14b7e38492b0a5bb0ad424152db8e5a139c14a52d9839248bc2238ce889030fe424049138b060cba3fdc5b900761fec48952d7a0e6421c1848f2291f723ec27d52d385b2117487352d184d24b3e8f88742a59712fc44452c78df61c7468189210e854b0e982828aa48b0f14982863296f30f1c2368b78a24f22545b44fed896a09aa7eec4e1051d108e17e82fb0eb6108a7ebc2e305ca003c3ad930692331c9448c4a498e262922476c25b11d93c4e1528f129d4713649224dcf8336373a3bbc4b50eed049e0938ea2894f12a401787d5093a0dd2002d12700090a0e12b828280ef0e74253406d80ee01b24e0c50913811d1625b87449a431d843e24c9ba5aa16643674a5d89b634824d1c9a3120d28e608f816c946b28d452e82b3147128d615082a714692fbe3558bee86fb0df47eb8fed06fe3f721bec37d193644fa960c4b704d94aee2f78d8ca56f006400780fa819f066406752a18e3e1c8438e8cd6a5371e4429d4f1782aa050c78b52978e3e1c845be4fe99eba04ec7f44f1389a618ca450c10311413b86397867a8bdb1bac2f64aab8032003c07945cd8d561a9c61444398b9a2aaa09ecee1027a10e478947d38ee60cf43e95295898a223a947c3ab19f54a1e2d585e4a4f73f3432a8756a4f316e47be526b859e49aa6c2c4c106e236141ba509b8e32223a532c4c314c9075e39a81d68343183c0d050859e42426c18b9084941b097450652778fd63b2a939cd59232d49c6258826ca4d70b4c1b84d8f8dfa1bec6c74c91912a3632098cc91077204c2924cbbd0bde2ed2067c613019d365e38c8b6298ff1e1c29c4b5b96b6306c3498d9696b71a7c3438c1c968f073c421906a968b1bfc37e86fb18fd075e3a781d70e6a1d3c5a382b316b5075e0eb82a1168931a641f8c68999f1a4434e8cce9e4f2df41538b5887df13041f74f0f896e0ecc3a24f0b8d221a746df4d89898a44544474b25964a3c3c924814f02b23c32592cf0b1649173e38a85ce97c31f8c3f4853a8ed716cc3bd876a96d7032461d43c98d4e3622072c0e5005506861e481a0933b1e3c4ce40cf8792033a09ecee1027a0514793413196d60ecc64840118022003c09849a391be09b2086c10d134631c2086c2ad05723102056c10d015a04345f082b31879043615f810c815b0a9c05652598f1a14ca555c78d1555452e84c908b060a41ea895c1a900ad30be3558c2ea1bb011c0514fbb920a0a2a770cfbb1dc2425a7afc0cb018e3102617c691185d3cf60238dd29e6b06a40cc8dcc969b2d3479a830b06463cf279acf35062e43725a6d12b1ebe0c248a546098e6a18247f78b6105662d32785cf0b1efa05247934f0b82a2055c7854b25a12e2c94790515d8d221a746cb514d879206640bf4e5983ce1aec33d4cdb80ee01e472c4b55949e2d5415c82ad16b52dfe5bf8cda976f473c5db84aa99b7496466d83b517190df61c0837d22992dfe1dc8b7e99370e148ae4b6d96da0ee464d4b6d96da0eb45b94c9b875e326a248c0e90921324664883b516e549863559260885b1a9c216526389ae2f8a92fc73524fe498c92f52678dca05fa931c2a7057e2dca930c69d18352fbe3488beea4bf2d1c1568b4c8bdb1bc42f64e578116395a617c69d185d2dfe1d683b316fd497638e865a952f006454b5259875e0e9c5c0524d8e2622ba925c11f2205491e08f910891eb13b447a52458e4a075414752438ede1d8441b524189d618c291fc4d509a6336277fc255031e3bfc7754389874e0cd41c4523b88f2141291ad2ad02e148ce64b829b17e148b638885c5111545ee415917aa44f30e4910ccd90536323a8cdc4db2335188639984e70c41486e1df918ea40b0aa4654519fa55a27a413a51699eca0f7a628c25b22d12fb66288beca2d31c644f1509d89b2467a463c713118d3abe8b492050ee531467578c509eaf03b40d182749e8742747ab4f0fa4923c3c0a68f42a43329dc15a8b04a42f191c174878f1111485611e829487a30ba400d875f07a1484e4ed8e38a417011c04f5205828e009409852018312357a8fecc61056a353a8fbca0918ce221a8f9cf991e1a0c5c7d24cc1a1de21dc878482190420f4221dc4d919810be617c843a944312d451051a7a0da065c8d3910894431c0c5104a8585de114c5428be2a3d70bec544807d049547a612a8257188d477e259896ea35f1c5c0d191aea3af475c15a82a9188d475e63a829d1975387e3998e1ea3a3327414e8c5aa39720944434ea789b63a9a588c4df1621444e0c391128baf282463392ad0eaa27a42eb51c79412319c44451c3818247828dfc2d920e146f67bc92ad20e546ee1df917aa36f12b41f151af81de)) (q (ReplayFast.packedGroup 6 0x32023b6d0850eda3cac187908c8edb0ca41888f1e8ecf1d9c61d82b317b91d9e15082a7179901a623680688ec3196485d45fb89d6079423688a48a2b04748844513933e262a069c6c30e99005e00b85fb01a514462768a1085cf1cc456340d395aa034a132c4e305cd005e00b826508031fac4094369896e0da2173c46b114900a62708632804b04841cf40179f92005c3b387610f8a0b9a00fc77b0ff5005e2008017004a03ec014801f05ce164c0b740298a2609940ca85150bc61ccc3b687670ec21dbc01442e784ca205200fc5110a26165c2ca89bf04ca1db43b387610a2a1dbc2f181950e664b2400f802996a63aba00fc2650a2a144c2f18733032a374491185110b2e17ec0698029003e005c0128121013a3a348fc8a3505ce452a518c5630afa3d3a2fdc2650bf5264686a90e7061e3cc2132c2651f6a034a2adc4e723f50b9e34290b70ab5099644a8a3104ca0b9c3a0873b216a2a8456a8af725964154388924313d624344c88af285cf2b5457b92cb20aa29ec3888b352486243452c8e8905660624805426595aa202c1328b290ec200a400f8017004a100453d880715963a343f58ab901f60b9c06683a71f123e941858f98946309945948017004a28c45828b0d162e098c06480f515c12c5e2008a7a95c309945948a310be63e845828a310fd62ae41d58ae0961b2ca451885f3002e009458687eb157203dc1db80cb1f412c1656a8265165228c42f980170a2200942008a7b01ea0adc5594aef89724a02570c80715952b6e34f917295ab226c44a8b0c959b0ed416c8f88958f047497b4abf8b6a16cc7c14637998618dc8364ab3a16249e48604aa9813a05b2526c6ff14992a6e9678eea8ad715ac7a8436d86d206241b64a8f904a195a53bc98d139129361598a4c93771bfc15b89ba94d71fa457b4a5383164b62526c74323e21dda482c9050e8528ae26e924493231c8453d8a590392115491789071212237c4798777045e2b6c0c4912f1669156e355869114991006661882515ee1fac7e4871909961d843b7802520da2de439e818123f614148c384cd09c6110416d93410ab610045548abf16322b845668a8f09660cd444083bf04ae2642200d0b708f1034e8bf8b0501a629dc51587d915ea1002515d17f160a034c53b89c3897a141428182db09c611e2338c7031056470210ac71909962bdc7e182148caf13243f588888a2f1324535440585b20ecc8734401a486330a132c7151a4108563f5873c81e73bac481862681a7141407982630a2600a400b851101a606d41218247162d034e10a8b5301e62b5406987670ec2007c00b82e905fe0994200903120520c1481144018ec21dbc41b83638e22340210ac50516a603cc131821484cb144428b88251056416459742158ec2005c1758ab3158e2b5406987670052007c17f82d9074e434c80a82ef036a11bc57741b78fd6270a079d12f04c600a400b8265042a06dc079846b15de0d8c56382ef0ece007c98380d30cae40021b1c029003e13941b1811d0522159c10143638ece007c9838aef165e294c35280d300522a6c0fe81c91fee3fe47fd8311061e1b3c7fe85931e3103ce10a8a5308d212e40698767003e03cc5779307204e0bbc9378ac681e7034c7178511206612e43b080170ede0f1c271840506ee1004338836306ca03cc7b690370b722c8210ac4b908e2085400f876720260bfc56384710ede2bbc177884f08a62d0c8a3426589720f4c515900f055e099452946578c42195a069c18101a627cc53b917514a6061c8be8ad4a30b1fac57b4b43907e2d0a58bc55b0b2e2c5a8c0c46b0429405e38b9016a2fb144428b883520b31c443244e59861e427a069c0d323012cee1df8449108610ea31ec45305de451a069c0d30ece1d8400f80170ede12fc5a98427158e2bbc907890d0a0a0ba45a1884f04920bbc41f914521ca0c6c79f426594562b548078471053a45f2079c5150a221fc407591e681a727cc53b80f3030218f4597818f01a503ce0c0863d165e03cc56a818f20da29da079c55b162e2bd407990b704c9214e3988e5884cb28ac0c08a7704ca4864238885315a909960c08b3a81e729dc2ad8b17030203cc13291851677403c429c18f0c7a2cba132c55b162e4864129809d145503ce53b855b162e06043b3801f002e1dbc012874b230a093c59d81e515de214c983884308a642b48a3826505de3eac563905901e5034e2ad8b1714ee2a6c0699185201e0a745155185813a094a069cad50ab62c5c23880d3216e403a31ec5110a2e18f28c0cb0522ff225c5a1517da5262a6a202c3c708d6101221bc3c708d6138c21b5175965e0624529431f863e4b5a8b9c2b303124b4286cc2b70e8542de2898511216d348628a851121b1207e30e904a8acf139c40f455ba2e6144c69085670ab615cc2b6917e8e931cb438687488acf144c288856722de15e48b545678ace15848ba470b8e164ad28bbc6e3232d195e51a8656a2e7155c3b387610a2645cc8bb87c5230145de28991730a2245b42b7917ca2e7155c3b387610f8a14448bb91730aba46128bbc5630ab245da690c5570ece348297bc4ed235117ee39585fa9cb7062480645778aee396a85bc09d0b2d42d628985150e66047c2f2500f945600f456a50078b6e42d24e6c4251399192e039864a9f2308f471c4b79897a) (q (ReplayFast.packedGroup 6 0x21f48564ad18dda1bac9188df71d552b26381818f0c4d2b063888ac09587132c84d4ac18f0a1e0c4434abd88de21423e4c29305221b8c3e445fd808e17f2253c25f01b2129a55dc4e9100e481a294c4e906720e6c17984c90a52036412f8ef88a5313242748339094e4874294412d89d204b2296c7170a590eee35a83ba8823136420842698e0609a2338c18f0ce115de2b785768da71c8436940c3808a030a55ac7311ab10f2e15883ca91c7164c4714653898a194a557c56324a92a9e25892dc954b1c9c7ee4aa38f123bca54ec4b71dfd0f5e25983d6950b135c542439d84ba37ea096c39d02592a5e54b8e2893eb1cbc4fa4a8b89862cd23e9c9e10fa52a0e22a8a8a950311546504a7f819637a21c1c4d707051b4e15586d2949f293c8eb4a7d89b23882432c2e110ca098412f855301b600ac298924e94c3138c8fd4a5f8c161acc6744a5590aa007251dc4c91475290624b8630947f1f5457b4a3d88860efc8db4a3b8fd649aa0dbc4c9036d17e606485f8942312d424148b38a9230ea3b8c3fb08ed1da62328f0e8ec7070477045f99656040c459454d8c0a03ca20bc721245d104e1d484fa882307542a64307912a2c22169c71521c50b3e0e481fd8d4a4b82013c9011df9008e44d8b36803b1c6413b4015802a0b4c01184e509c6139c3b4801d004e1dc442782cf156a2a7456483a7060e24340fe430785a20c1c238841314a90b3e3b8802309c61da4427801505a61394273801d004e141423881fd0822284416882cf107e105c51e81c920be0c14831441785a20e9c1778a3b0392418a208c83f0821104e17781c920c11046168914520d20bbc53f81c914790c1e183841308224192209c417082644ea183d159082641a200ac2d30046138c55384e309ca2af41d38af1060e00549728aea860f138c3b88769109e2bc416790f9059e2bac42f88910bf22614878401589c61dc43b4884f09ca2af41d38af105a2005457585f9106a1fa45728be115c60c1c8a2913d107a218428d8ae7227e1adc56f430786120c1c28284e3106a2b942738a8308e20fec520906d0d4a298425b829b06d90b4e01184e509c6139c1698a7d15022a0c3b18a7e85a7008c27284e305a62b5c55a8af115921d8e16882cf074e0bbc16c90d285a70b4c01184e509c628fc5518abb157a12cc1df82d9088a0f844a0894d0ec63a945604763957a1da43b18771059e213c41f889522722b0c8858836947f2cc451f802309c6297c7da8aea94bf1dc401184e30ed2213c2668a5f154a20fc1d3909e94bf220412b83bf1f6a2aba51fcb311f6a1d8c3b88f5115a20a9c1508a3f17c6297a7a8c88104ae008c27184cd15d60efc557d18f155d2bae44a8aea96632cc444a8fb515a12cc601184e3099a3ed44a7889516612f8e3ec883719852cc6575883f08920efc5f14b2b8e420aac4504aaf912a2aba169c2d300450b561508eea85a72094972849705a6222c388889515ae20ac59842d3904a2b44415901b1655019644987f31025008e00a82d3003a0b5401184bf1ea212ac01780650faa3f9407d4bb793223d04184913a8d3f1a7c5db4f83908a3c7a7b6c82507c53d4612d84cb239d3d3e1d591ac9e6b41cc843830521213c7e1df91609e33110c8dd43bb906a0eea78bc0cb0192315277dcbc9107e2e7a758c03d17650e861d0839d025103d600c800f01e93abe397854925513a960ea8449108613648d9454d8d1615326e8c019001e3742746c705031209a428d88ff11fa26344cf85bd0db61892705ce0b06b93a2627692289ceb047c9904e5b89da04741484e538d42146c380862c8b771c042dd4e2f81423c8a6e8c72d15e6045c1494dcd8e6646a472986f29b130b6483d4d598c2607c433e47cd9c72004c3e64d21818e3714886482389ce208a674c5491dc1248634386050e86248431345298672481c1cd91cd0a520dba2ecc6450bb2190266dcce9051503ce381818f01e5104e209840f22891046834841120c1025604d8095005530ee95292b89813158c2fb925b11c9005e059804b002d2f7e8d487c9892e09ea0dfc7b1111a1f240df4bdd88fa42423d9c7c90f661dca5e6cf171fd114b629680ef0ba12ede1598e5a96b7077c0f480da96871c847dd87428eff013c21c853b0f22223a00bc0170efd2cd600b92728fa7005c3e94b2f802e3622594c0171e692c8600b8bb69633005c9164b17802e3562586c0171d492c1600b8bde95e7005c6044ae1802e39d256ac017234d04b600b812c8efb005c3be49f5802e27d24f0c01713c12b2e00b8dcc8253005c09446f3802e1bca03bc01700ed1f8600b87e092d7005c4b54ab9802e44720d5c01703552a8600b91168fbf005c3ef4a7b802e44520d8c01703610fce00b83f281b3005c06c4005802e0012036c01700d9296600b92748b8b005c2e241bf802e06fa3b9c0170ee500ae00b802a946b158c8ea92548407011403881770406442c0dd48e380e6238a3b3c7672466314a508ca7f074e29f2426c75b109909a60c4826889471754251920886b7005c2748339078e27b46e48261094e3ac40158cdb1df5039616c835a81b7005c06d80e4914b005c070926881a3005c068802b01ae06d20c2cb5b030914a600b878f0a51029e00b80a700c91fee00992bc8edf225444d8d94830b36646ce868d183d04360868ccb030a) (ReplayFast.packedGroup 6 0x2ca21cec01516310e5e00a8b16872b0054628436b802a2c321b2c01516090d3e00a8af2865700545704327802a2b5218ec0150ef90c6600a89f4862b00544f0430d802a0e72183c015159504a600a8128860300544f142d1802a1bca162c0150fc10a5e00a896a84e3005455c41ab802a06aa111c0151541088600a87de8433005453d41b1802a06c206cc01501b1076600a89b8834300542e24193802a1dca015c01500550646989888a826f29cc3788eaa80ef09d413b84970dc60a5200aca3b002a3ed403b412784921d32087c72d21ad03464218004815f1cb495140a385b20fa2040c4c3092101de03b8307160101e655f8f7a80ef226c44b8b3e80db115c787406b819a371c3a3406981d21c5c399811f17bd01565598abf200d00ee2769182801b1af40288174800b00148658055217200342b790c4803f45dc14a400d803e0034796401f800a0cac865400d800a432c10c801f001a00ec847807300d2433c00290cb1cf202bc3c78047133a427c7c282e90ea20dac1b283270f7642b485e83eb139a043c54483951f8101a684f8005219639e41948311063a0c9c796908f210642b4023836b0601007e00290cb00aa42e484f832906220c741938f2d211e420c85680691f0a04dc00f87b51f8101a628390d100d200148658e7903220c04867806b217a162418a406ba18a001486580550f3242e2034d09f00d23cb4002822280d30014865821900d200ec8478073000a432c02a8047213e0c9c3ed90ad2192141c162864b0c3a05d430d867f1b5101a601d908f00e60014865909f00d20c743ed8047210501a684f90c900d600ec84787570c9a37cc03982d100aa42e400290cb0ef239e443a8859081a13a405280a303da3bc40348121209a19f47e080630c262704015901107e6049a035c0052196011c2ef4041879a41d201dc00521960c4484f4039847e1f32002c005211e0e5c01c803b1e5a015485c8789008e150485e806b2192164c03690110082092428380a50f8a434403787a903263f043cf90ce80830014020908e80db001484788d300830104856406b80763cb42a090bd007200148478055217201b4469850700d64042036c87b215901ae97890d08073155c01c90830f1201ac29090bc80d701543e34041861a427a01dc00515ad00e600281a0800f02043a94005800a3cb48628039000e17f201cd0c51e5a055c84f4007800a3cb480e904d00ba015485c8571000e0104808803f011e22f48fa819321a200e47c284810f2900e602a90b9007200ec841800d0fd622aa003c0051e5a01048088221041a42b480e904c800b015485c8041202200fc73c81d921060014003909f1f823e148628055217216d41a789d902d6232c18c8971215a00e4205856d2191001e0028f851cf20764841807322f21ebc71280412022427c862834f00aa42e40a88007217a23ac2c582971de2048403590c904920c64856406b8ada2eba002c055217239e40ec90830f0201cc8bc87af1c4a13a420680412022010c0028009071e058c03b85d312f2027c85e85570b26077c864904d00d601e2002c04300e645e43d78e2509d201040368807000901e630e89c080db39e40ec9083203a01e2020c7af05a2015473c80410c9a1f5c79688e300e6389402288eb219245e4274861d02ee08dc06188c9086200ac03691a9067e1bac37186ed095602fc13880d107fa03f2020c61f11a6420c020917900e614dc796404180aa42e430f88d321061e04020901d209a1f5c79688e30c96090c86485570b1642f403583e512f647d429389f10c2e43441fd847d16f206e23ebc61f11a61e5629b90828c3f187c2fe8f2c8c3f39e40ec908300f342b418c909e80ab187c7968079219601549a3908e80ab427c02a807921960c1484188d3129501e603c8219a1060c7484f407980aa086403c861f1e5a163c18a461f80aa0cac86585372106234c2fed0ad064a427a29bc31b213d0e5e3eb908286570ca484f431590e243220d0c7d7211d01e602a8079215a0684841832306163cb4325908e83431e54468407980aa014c1958321062a3cb4841908f0bfa1e5446a81ad05d1015684f80792196187c84180550a6e0e5c7e0806f0342163c3edc32710dd068603c90cb0a6e432430f90830342141c3ed41a18342432a3edc87121a114de29b8f2c8f6b0024867461f80f20c74865439780f2432c1cb85df863a420a1cbc79500aa03fc03c90cb1cf214dc796861f00e60e5c3a890bd0f6a019c86785df0aae2394087897d1f0a1f6c05788410019177e86e85df02d5187e03c90cb0622423a29bc07904470ca486541a190fa432203cce79213e01e485e820f1e5a2a8c73c820f1e5a020429b831b210501e686280791f82019c84f8787202205140d087a90f8a14f473c85570b22163479690c900620c3c111908f011e22ec92983e50c3a01f480e88e1215a0c6484141a18c3e01e60d0806f00f23cb456bce59211d21be97990ac8343068484f453780aa160c4e7853705c223520d0c86f210606847968e7911c22a8e187908e834339e4470908f00aa26fc2c887071546374c46a909f0982252c16281a114b22ec24a5c30d215921be3eb908f213e4d1c18d8f2c8faf0c1484f47c7a172156486247998b661f1c3cc87790fae4b8c437897a8433086486847d78f8e25c44a587d690fb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28bc7dc8773041607ac3768e4c8b7b1c64305883503661acc32245418e32047c1498bdf2246035c13843f780ea2cf21eec61303e206744f3426185c21504130825f1cc6046c43e407580ea09f67da879514e901d603a8fb514d61b1c1ee8a2904fa3e1c3e4427d9f6a2c7c284827d20da068c0d3819704160fdc12b8edd153208ec19543f79f6a1fe45a0427d8e321424286898713360fdc13e87a887ef3ed4284850f0302069c3128b2c87bb01d453586c707ba41b43f0871d0a12143c28581810346069c0cb87c904162c6c312899b134e19740e085090a1e14341958a9104ae0aac732895c87bb01d436387e10e3a1424287850b0a1a17cc37e906d0302069c0d291e1018216f446489871316263456789a7128a0f741fb925d1986209443183e28fc3132c38c889b143a3e3468091b923f22d4c0c08a151432030457b8427142e1f5483c8a1a84fb3ed406080cb04fa131c55846c780ea3e1c363473983be07a421846c780ea29ac39c91e120da448c06b81970f921b1c3f08a950a760d3c599887311322bf23f0d06d23c2060406085090a1e143431289a1131a1f5c3d48a908faf41b48f080d70f9b448c42046c7a0da065c0c091231f6a1424287850b165a2a6431286c713362d0457689a70e46211432d47c99f6a1f345968701163d1e6629d87c88e7329ac03a87390f321f3637d86fd16351e6603a8a6b0f32261c4cd85090a1e14348f0906d018206043128b1b0f5328fc2e147998e4a095c287850b0a1a269c4ae865d23c241b43b9820b0ddb142428586ec8e731c9412b8fb50a12143c285850d165a2c7c8f0906d04161c043b981810c4a266c4d3895d0cba1bb67328ed9050201ec70d420d84f6125c29d829117be078c106834e8a77045c29d46c7a2120fd429dc111005513d627681290521122e284850f0a1a1bec334407580ea295c7da889514a101e61fa84eb0e260a448d481ef0dda10c403c86c687eb045c87d407580ea072c1fa8a5b039e298c2758e1e87eb01d40e781cb0a76122c44d81c1150e2b7427583f48917072c27a40758a76122c3ca807509eb461c44a8a9e80eb01d429d87950a16143c38e865d1352262439c850920da13d46618afd0c6e18fc85944f58a16143c38e865d135e23dc8368181045e448c66184cb0a1213d4535928521251ce615e82bf0e721d04284850d23c222f43cc4795912a29e2245c50b0a1e1c7432e89af121e095c153828b09161f5c37e82a71d9a1ea47e48b268a7701d47da8a75165a14ec5a046c78362447a29dcfb5113a2b4c29d8aed0d8e2a644328b0309c647fa363cfb5113a2b4c29d8aed099613ac00a453b8e46136c42281cf0f8e111c1df8d2e841b1bb403c40759f6a235453a80750c2e132c10591e108723f92105c4cb0e321dfc00e805306a214ec3c68ac280eb3ed446a8a750fc2185c32685090a160834363879522da3d4c03a820b0e022c7c26584911c9d082e39188810a12143c3fc87d71336189410590b28f2b193430b88d28d8f3ed4284850b1dba3b546ea85890d8d08367da879511aa2a6453a87e1041a1c0458f86170c9a3ed483f8a290f9a0aec30f8b028f9b3ed428486c92165083639186170c9a083446885090a1e142c109821d0f9a1972106c7231102142428787f90fae266c10648d5912a1f82106c20d0c49234e7da86c891a33ed4284850b1cde399c4688e608fc31f8453c48d18b021b1a465c2ef083d1f86284850f0e32132c46586fb0fc226844c68af70faa23445358b2691a3142428691c30b85232e7da8b409157062c45547959f6a143c286825710ca1c940e58795135226bc8f7891f121e232c145848b13321bec3808a7516062c7c25e8fc291973ed428482a714ea41b40c08cc3104a18a2464c5090a1e143446447f98a1e1434440872312b91ece39184e10f660a6c31946619102143c28687230ff2198240cc8810a1e142c2868723107a2062464c7010b7a144c31248bd818216f23ebc50f0a161f5a455c82b0c5122962d184f30c16098412f88a503d6154c5e748a5835600ac298864290fb14c40154871838239d2437c72712b919a63348624814301d405048658e4a1e549158f129083065c1b248238962116430a83c48fc330fc8cb47df8a5e446a3edc82b01e51f5e30689a90cb91f4e4c685c28f9b26a448f86248cc3143c285883d0cc11f1e287850b108a19823dac2570a1e1434370890f05151ece48491ef0f291ea6766828b09a62c2a0b3c09d02cd1e7e2d381aa8f332be450e907f14cd1e56287850b039619723c7c08708ba08d2316c4b924c918a631486d10c591e26765883517291e061e3891108111df619c8499079a0dc48e6804d00551de626b82ef075e0e1a307c3c51c7a3c7a306c50d0a1e25622cec52b0d821c3c0d38a49026e3fd4307860d0442037c04a87c30b391b2e22784550892300203cc4310d9602fa02ac05500f11dce0cb84308ea301242c887870e0e0b8429c46f38e5a192e1b582948c3f12f4411461b8fda47922fec4cb1b2d177e187831b21c9174e7588d548b8b058c7254015802a3732294c0150a51129e00a84a68a8300544324017802a005a29bc0151ba1025600a80948a4300545ad4507802a1eca0dfc015037d0d6e00a835a8863005445240db802a036a205c01515150ff600a87d287e7005459743eb802a) (ReplayFast.packedGroup 6 0x67c44a85ca8a1f01d40cf86ff0a12143c5938b33156e188c48187468c8b12fc1ce461b8fc64b2a306c7110342221a130c19f1136067c44a8b0a842f2adc06687470fa623fa0e3c0c10faa26aa0cfcfb51682067c32241a7818216120cfcfb500ea18347da821715da01d412a850d0a1e2d041308a51038e1d2c54c87271102256c4aa81a7165a20fc25f871107762a340cf8ad2842f3ed4130905b14a1071e10b861b038e25047da8b3904c229440d38b2d168201d412a88190cc21a1434a81c1162a02741268251030206b4220846f15a62bb425a83bf10da0f8a30dcfb50c1a01d2130c2171f6a2d0403a86211532098459c86990f65098603a8fb5042e188454c829b034e2cb4284861b0e0a098458f461b80ea3ed410b862115320a6c0d38b2d038e23e41e2912f15a5085e7da80751452085c306c7051f922c7a10bcfb51682220403a82550a1e1434333895d0c1a23e44d4821714a219a459c861b053a1a0230dcfb50cd22ce4286850f1682220403a82550cce257447c821714a218344d4861b0d032a647da8b4109ce1ccc14a91b103821f1c576461b8a1a143c7da8b41110201d412a866712ba23e401e8ad3096a09b40608a11163e3d6c55886e1121e2c4430d8ac48cd33ed4286850f1682220403a82550cce257447c821714a21b84487895b140a069c596860b0e961ad454c84e1053a2c443da8ec71eb62b140e080ff15624a0c3978df10cf9085e03a8fb5055e00f410b46679f6a069c5968b4100ea1c6c393872315322ce43a5860b14a20abc01e8ad3078a061c47e88f308c2387458a86b30a924ae45e78839038207e457684db0c1d069e7da80750a12143c38181a714a206243348a29055e00f45698eeb11fa267c333466980ea3ed40d38a5103121c0c284850f038e266c333c6a50c49071e7da8b410cd2188454c41a79f6a069c4868ad2834f01d43818fb516820954415818f034e071c4cd8a990ff21d2c59c45c780ea143c3ed45678b4648c2285c7cb1119037e35a80de842f0f1456941a780ea1424287818f0c55067e1df844924c62b1206fc70f114901d67da85671682159c7da8a7500ea037c54c84cb033e09e452886990b8e2ce20cfcfb50ace29d46618af70f16037c54c80750d0a2cb4352868b14a22ce457a9111106e3c1440e92b281bf3ed42b3819f14a229d403a8af701be2c5434a86a116722cb446381a714a9037e7da856714ea330c4128af709961c640cf8a5100ea1424285889716061f648dc8b2d23c241b4213868b087206040cb8aed1e0a2ce40e3883f0f9245c42a780de833f159c7da86451f6a159c53a84bd00ea1ab458a869916721a94596850b225e2b4c3408a29249a47840cf8ab10862199c2a7809315da07ec10b46819f6a159c03a86a5165a44bc5698a75198620b457b86991672182c3568b150d0a0a8c111919b15da212c95c41c78a12143c0e3866984ae143c286888110dd086e398825b0b463abc37b852d0c260c1a10bc669042e086c7924669a092089c78d45678ace1e52324c3611395159e44a86490b9601d21fbc4cb07ee1a042b3801c81bf037c077802a8c9301d444a8f870d56295a2eec04f2509172e34e8b32841b02740b740e9a02e03a438b91af032e08322e1c0b3049a3784021802a822f0244126407780ee440c0d181970a7501de0f390fd220601dc24f8497022e465c933843087ef014c2ee8dad158509f612d84f30b5e16ac0d8407580ea22541fb407587ee09f403a8fb51672172c3348a510c922c0c2e18a2905522a64881906d2246065c18345c39f6a1424287850d20da478457a8f87184a41fc0c080c115a62cb45588b1f0f9218944d089a5131a22dc2e187d50d8e2b0a324cfb504fa0fdc03a8b390b963ed43348a510e962a6439382570fb2220483681811f921922334cfb50cd22c0c15d82a514522a64376c7310a8119a68f080c120da060438c88811f6a005c54c82570e4e0a8c51488af1f722ac432485bd15a612cc334894520da060466186c7904a4082334cfb5126641545a987d521be2b12333c4e104ae22047da83bf107e29f44a7918f151a2b12324cfb50a12143c2868b2d0f9219a22e5cfb51672172c3338a5108ce11542308b030c922bb2333c7190b963ed422f91b915a519264f58ad28b973ed42e58645912e2c0a2dec60b0e2616f441a8ecb0366299442a86488b973ed412d8509097a191452887d90e3241b48f085cb216610e457b45cb8a12142c12390a32142198c33385cb0efd1916322906c8cbb070434146459f6a06043228a990e4e197459681b315a64b64576871304b61424285872f09e616ac0d881fb0aa62f3c31a90ae8cbb3ed4284850f0c2e197431287c91f7228a401e88ab15a51976393825711023ed4287850d133626944ae88f70f9208d47dc8087145119167da85c7912e005c581456788722b0a1fbcfb507ee2d02245c01d0e323a6456143f787ee09f444d848b0e2614245858cc3002e1f647e48a9f14ae0a9c7c6863706a242ca245c89b07ee09f4284850f0a1a2c2c5998cc3002e1bec4128a9f0916188c12b87211336257438c825b0a12142c8f0906d1ce63994735863511ce171c2c08fe2802f1cc42b384e723c241b400b82948917122c52b82a7057a2a7c3108a2e891741b40c091e10a121d2c3ec8a9f1666095c39082ab0916)) (q (ReplayFast.packedGroup 6 0x13400e41eb808607aa52ac72f09e62d2a528cfcd241e200c0ca4809a3c241b4767920c814f0ce405343d187a22022524c6ab16b128ee5e18b9916d221f45d04a3780aa12ec6528505094228dc3f58e06946f0154517cca5094212ec898467f96b22df45e18b9914a62e82215c85912ae10ac33f4a29920a1cbc42c895708561a0a50ed09921160c3c7944a1b912a317250cc2fd197e458a3c1c815102606543c185490aa21f1248dc91b0cfd213e4278e7715f507860f089f4942f48bc693455f897629a427f43cf89c64872162c5490d05029e17982c5014e12aa09ac02f026a1f542af42c5879e0bd416244f38e2213ca50ac6ff15b526863af91dc833f168c3f8819e9237184442740df8e5e037a0f9c54917a101060f980408b37357441f8d448623431c8458311213116562ca859b00924a6a12fc25f123525d67e692890cfd24167e6904f197e0bec62c897490a71c844828b2a80ab1cd450f848f00aa1fbc32b882f0a2e0c541fe85512445015626487eb0cae015441ac3391239015644d85170e221b9c37186e50cae20943f58af7106a1dbc2f9842d0a921794429801106ce4a6c02a485390a62682216c42d112a31dc6cd8d511b1a03cc36b869a93eb1aec67449f19b36354443e8d6c8d371bfc34d8a9a93cf0efc0c3918c8d531aa45a149e38d5630822aac2970aa9203e34e8d9a87771c441dd47538b2a01242cd4555867213042aa83711b0a203c07a82dd0ea5278639783fd125b0c542a8892c93b31a9c5da49d78d5630b2285cdb5031230b2180c50b060127366cd8d511dd631da4d0d111134100ee19c803a81771aec05d49cb84be3a52029c04900a609324e0c81d0d05122e0d0848a84371c5c10d49b988ee1b2c85349b7a54a1a0a4d0c6cb08ee42924cec0830469266648a8ac28d971b2c4c540bb8a9202ea365c6cb08ce116c5ff498b8d96303c2308d4290931a745e140378dca00da0a3c84b1092051a2b5ca370aee15ac8b5498789aa137c52e48ab8bea17cc6d340bf8dce02fa0f5c045003907860f581e081bb037445549798fd647324b8c69d0d5630ca47bc6fb11ed25ae96a868292b70f348c141298e6213b48d4829503e204a24a5c6fb0dfa332247bc6fd1b6920d641a918511ee24f41509126927b22545be4927907e2a12488c45324c510661df82ef083123de41a9185056e0aac473c895189107860f0802a8a9f153c2cb40bb817607ac5234835a1da20d446b48e1912a2eaa41ac8350582234e15e8841912a308238dc3dd1ca20cac18381f704e2296438d483591a620d41b2d0fd093e440c0f3812506ca210483a48d391a62384472c2c1056e238e44a8c7691c3235c469c74b11a6449c15988d5912a2d62469c2b7057a234644a8bda8d0322bc25f87eb0cae1a048e6926f090206da464c4e319491a062e3848f0d02199c3f088951b72335c69f83af0bf11f8644a8c8c8d0343b44574669912a3592333c8af097e171c38c88c90d021f648dc91f920da03040c090551986109c3ea878b106e206c5a98fc91a024ac433387e10cd20aac6b18d151fc235fa3f0ccaf192a3f8465346698de6001433488290ff21b4c3f04681915e12fc4eb8719115e34044648fc90bfa2d4c2e388d110a21a04002866910523d3c3fc48d1a5621bcc61a82a319a905e644a8c36804300840bc892691931c6445784e71f1a448c1864869985e36f461a430d8e6621a418648af9f6a22ba463c82f04320c5475e8e6d0a964b2403785e3003a16ac1cb48bd88b2061c6fa43ff89560ffc66148af915e367444b8dc2863b168c91b831c915f226c3cf47538ea60e7a456c6fd0d36146c3a18a770b7d1e7e44a8d9e826f33f4539813715561e7a323c69d1a1d03c679981b709921fa48e6804d01e2191a1eac931095a134419a83d5231d22ae076802a915332347758dbe914b4a9c80248a39b3e20fc6b4487d877e11248bd4873876a3452414c8291a2d21be2768339098e20d400f84f502520d3c73f91a8803f07740cb801e90cb12d413645f9855617cc2fc48638182376241ac4c71ead1f2e3e487ca905320fc679481998d23232406c8a1260a44323fccd3f107e348a334c66919ad1f866dc883f1ae901d603a8828830701d40c147d380ea22b23e5c075136d1d6603a87588f9301d445447c780ea228a3dac4c70c5d1ece5df8dae8f5312e454647958d4a2b2202ac05515651a8e2cf85d485bf032415785f10d463a32078c4ed04ba1fb4260833905be155458e80f1052e37241d0477f898618ba00ac4c700291df60948eb88e3716ac73d4713877e498a379cd7f10a238dc00246e1876a46fa340c2ab057a2f9a334c83f195d199e1d783b519bd198682782fb00fa21ca317c70d13aa465c025861f89d61bcc0599228858b0b143be45cb85b614122e3cfb5178e22545e244038faa100c16b835e8a1f4274917450d89ce1ccc30f85fd235114263f5873304ba3ccc38a85850b46173c91b87910c5e03c418a83fd0a72152c49e42618cae1fac3f7882f062a0ff43e1880c801b0b8c504800c842f467c838419f8e2a175203ac2611f92067c44a8b2700ea085c82a87110b96143a03ac261033e01d4150855b153d085e03a819f0dfe142428687d50fd6085a287c19f112a09847e492cb20aa2094388850f166632942e3850509422b641fc919c8b97) (q (ReplayFast.packedGroup 6 0x12fc019828319de2a8c6a4428389ba1c841e288f923460a34145922f01fe07043558a4d0bde17646b94033806633bc19a84b7074e1aac55887d5150d00ce25f84e309fe110426e87210c9a061c1e284b511f223f48d188f3128a0a3414580ff020a041c0e186ab046a020c0b48a870faa0b0c01783cf0956088c1de879722f644cc1f182c90066209c3e98075059a220c2d0833705052a1e82a92cb0e222a1a55fc055112a0d8c68086570fd625c45438ab98fde2ade4178ab3862a204a543c765104a13743908ab31ac22a1c48391a311be247c4e28269169e16d43a14a8789ba2a1a559c721078a23e48d18a87902e0a3454392c495631d1c0668dc495570e9c8df44198832318a551cedf245d1af63ea90de8d5317bc35446438d7a27a43214aa185de3e6234dc5ef0d350b4622888ca84fb330c38c872f23fe0b4413e8f8d09c6141489186cf07f606ec9488f05266d2a7e1d391b49537137c440921a94e347fc271923a817302e48c88a70817b1c4427985a901792a66446888b0fba1f8c4178219152b0c543ef4a91894247ea286c50d19992a2e41292ca950f03fc0f94a7b81962daa53cc6ab17d529de3558bfc948b1fcc515c7d51025279e84b90c306fe42224f1d2b702c92736636874719ed2086614851b18651f7e3e1881485a31c647c6827d22460b42312c4b7019a1bf40c486250b66437a1f8c60b2572297c38884bf04ba139c0f881f909e616a42d5834304e212ac29787df10420fc432049c1879e20da300c6010192032c62546018c022d7a4dccf1716d203345c547df8e221f7a4dbc6ab0d4e1a746114979882a1252455c8ab2491214e15588528f2b20ac3ca48238562208a3c4c4c50f111bee38e86fa885710ac709492184b64692470c4b513cd1436310850c8c5b138c31647cf89b61f3a3d0c4c912f11a0651b86808b8b01bc2e240078f42001a09ac13302691bee37d8920840708dc10148b38d264b1a3e7c1cf1f050e8627683a08f3312dc690435b89820d6a32ec6ff21b1122e14d8a2a872b132c1ca431989921fac447422d905a20c418c40559136015205ec0bd06850266270879880ab015404c822d09160c0c2f788e11831122e04c822d015a497c13e912320da0b462a4872f0996330c57b85bd0eca24541119291072a270213ec4cb0e32096c2d4848b099616bc168827c885b1cbc4db422d845a22546ca422d813234c402a85ef0be61cbc1168a37171a2eac5b98ba31702137c2a4879911f21d1c5b0871909962d8c943873c845b01542f78c91085a210444a8cc304b61c6457b87e30b7a2954378854909961cbc04c8d310e6a34b465e89e309ba08b407f811b051a242447982d11aa211846cd88370316206c32e822e845b16f46a88af70fba132c38c8ddd14ee200c0df880b03820e74459828b0416366c4848c9b031623cc11645bd95ee1f743f187190a2e330c39785bd0416231a216c0550bde324444a842c8f33152439791a313f60a3414580ff0382377495287f31c661a0a304c0ff038217660f98a76885b015404c86fd108217bc6988d2d197a278c216860b0e2244bc52f86b3137239c42ec92b8885b137463b8d9b031210b407f828d120e237c3a389cd04c233ea216cd9b18ee095458385490e5e19340f98ddd0bca145c3ff88030b3e16ac67d89f10e8e03340dc88f91ece40247138fb112ba03ec08381050c0e00b41f287d3130502663cc809918320af4159842c81331e6439880550bde17cc04c8a370c122e8c10a85fd0a924a1a04cc731023e1bb473a87cf0a9217942d580988f9f305c1598c6e813305b404c82708f331dbc02a85f311ae01542f78c91023e195437688410e6209742a481f31bba4a9428b87cf100627c444a84771a5a31dc6b689e319f611543a388f90f3229143598ec893e3131410c888a8f3327c463b442d974a1bb463840559136296c44d879900aa210444a842c8bb3176442585a9034110b66ca86fd09ba1c8439a89e31686214c3a181c1143e27144e391a311be262448f828d01fe10b438c84cb19862bdc41287d50fba29dc6c685bb1b360684401827c94ef1cbc2a48ddd254a06fc341442d98ee10b43e5c74719f5015602a8a668a3b147c28e87ca8917200c1ce427d84b61c642d4819504fa15442454319862a0c6202ac89b00aa296e44a8d2c8a831bf453b405580aa1e6439a8a5b143d015602a87310f32047c2a086550ede1bf442088e314f244bc365847714f63b1447c8895148b09546b68cfb1aa2135c19a84b7148929e63b7884111c6498444a86fd19f6366c3a380cd031223fc47e8adb1d1a26344cf86d90dae32444af85c103e63d1a02ac79900aa29e408f842d8fd6195c28b881303e6209438888030ffe08642164a7b8e8e0f146724a79984a015253bc0cd15b529d626288331111234e0c48d4c8f33226c4694293862a301213ac73107ba09d407080d70a7609c414942758e620f7413a879904e214ec05f4a67912a32f2469c89511a6210415982a718ee1bb465e4275898606bc13a48e1854e32da469c8d311c1296e44a8a371136296c3b780cb1842278c5338a6981f23df2533c0cb14c72bdc52ec7d511b325fc37e88d911ba26244e485c10db21d0a52dc89519f5295e9478d2c817f46a425080bf17bd02860f580a085d70e5c00e414982923c8a028c2eb00a2) (ReplayFast.packedGroup 6 0xe3609088070f050e264038ddc86a30acc1538c4886870f143a38cee866f0484184c807223205ac0b682cd808603ea134c26917ca0a845eb426985660a9c620422d89ae0bbc1c441cd912a2ff202ac895193d005e02a855b002e1cd40e6822d03ae28dc10885fd042a1c6457b8cc323c202dc3f187dd046b1cbc52a92370dee27c418a85510bd908b60e68055002e1cd413e80b9912a02e20e8c4bf0cae1fac1ba848106e1073600b82bd039a225479341cd802e015439a827d038b0acc15388e681732f6c1508bea803b1d1c2f792ce802f005c05886fd003902c644a8d36803b005c02a80b1146e22545c98bfd14ee338c2f980cb003a298c62e401d819617cc25f8747003a23fc46f8d3b131a271c38892ef111a1b645a840b1802e015439a855b04fa12fc44a8bfd14ee317464f8721016217bc69980b919c61d1c25b88f911fa468c4798945245e349c27189eb09fe347c22082d9030e08bc1f481c11056297c69d40b98a92340432b87eb06c61b943718d3b102e204c3c28261062a347c40d8469096a0b3434140b18e421d0c52689c51a3e468c4f58a16810b22545de4017802e02c4897805514e20212058c89511ed021600b86fd0dfe00ce44a8c82805b2254686401d8be603240c48a1504d21b6436b88ff11fa26344cf85c1066e189a00bc895006628dc00e8d0d066a2ef41d58c2d00aa275c01688ab0e6e17d40428c8304b6005c38c8af7198614342de87d50fc622846ae8a55120e242423084b30b5624c447980b906ba36d40a5818b046902165918c2d018e3d6c25b879911f223fc47e87d511ba24d44cf905525960d5c38881f3104a36d428580ff0c4e2d3c0ad86db0c0e233401a808501621f4c4bb402d866a0eac4298ccd002e320c7ad879911fa237c3ea899f138e415496587430e22209436b8db50a16189a00ec033112a0154184801d0da600b40e28beb002e2f6a0e2c055112a00cc184801d01961b4c2f981c5002e2bdc53c8a5c838b015444a8033003a0c2406585f3146e29a2016c30907560cd451b82630f3203e43ea90550e2217cc4b889bb01fe032c39a81f30d9e3e8a00ec055112a00cc18484bf146e2d6400e85ef11561cdc39d802d16d2096c38c801715ee330c2de87dd0fc629542d583430172270433f40b994be0744116402d8a921cbc5168335097e193412a8263019a1d1c25b80f911f223fc47e89012346267c1468b7d04ba139c1a88bc303120e8c1c68ba11476135c22a92e1038207340e2829901fe04ac09280b9114e2c84255802d077a1f1c24a897b07ca37fa1c6c25d0e5e195405c8a0d09562e641de846122f50d4635983f0851b152426e828d051603fc0e0819503e606fc216401d80aa22540198309071a2da400b8b7d09ba2bdc3f187d500aa005c94b8b7d19861c6412d8b59097e29243a18b43138a271c0e081c92346262448f8ba1051a03fc1a8801d01820b0c2e0862d0b3e29521a8c72f1986209457b87e30fba1f5438c825b146e06041a8822d178616ec4af8bb50c06152446386f7085a1d94180438d819a1d1c47f88fd11be26344cf89c716b229243a186d90dae17043ea905525961c444128bc30312257a184ca3717e628dc5c585f30d56214c64c801701f226e41d78fa0806722540198c2d00aa156c666872109ba275c1848c8323fe138c83685051af2060422081c919b50c2644a803313ae01542ad8ccd0e42137461684bf071a142c18489eb1af2072422a8cda8613142c6da8263185a35740dc83c5096a21f4230882b11fa0db46bc80f3128a138c30183e909fe0c2418d8a2920490e3625f912f06c61c446ae8d0d1116061c1e2882506b323f44a29020859b070497042c99ede2ac2019c0550ab6225439a803317d629e41418c99059209f462442c98ab61d1c06688f911fe23f44808939126a26344798945133e0b24655912f13d6334c659818908aa08bc16685410db21b5c2e0895f066f1f5454542cd8382156c4f58cb309ae44bc66984b704aa0cd425f85ef198e2a642ec8549244603fc31287f30dba25e41c642c9896e12fc0c382c919a61c4435e888c859320ac81042838ab638541b186570fd6209455c8c4917d6334c0c48cab03720f1425a846101e623f41b686d7128a267c52683e9169e0c6c2d9902e8067015425f88950e6a137401982c905062fcc3a3827d17b50a0e70a828317b50b2639088f911be468c4e3828d051603fc0e085d9185217342f7874285071c8425f83630cae1fac4b8882505062ae4606428398663bac0c788f911fa468c4cf828d051618a407f81c10bb22082019c4dd0e42015425f88950e6a00cc14182c9225e27ac4b883371216468c49d89c50e8617bc2e58c5518fa2a640f9854901fe488c3f983a707150b2614187210e6a0b2419b890912a20b3453881c909ba115420c42cd8e6a0b3219bd22f059b09f463642c98e4212fc27191ff238e315463182d9074e1aac19a84b30592241c8d18931138a0d641ab85b70e850b2626e8721051a0a2c07f81c10bb2002c2f78c7c8507137470a828313d631b40e486a904c231f2141ce1506c632244b8872118c6294c5308c6c806713743908055097e225455f8033225e27ac4b88283245e072422a890719b6237c0c487471a250a0e131872119ee27346be88f90a82468c2f7828d051618246b940338e42)))) (q (q (ReplayFast.packedGroup 6 0x206c10243018b2a2d4c1808be90893156c2ca430197e22fec26e8595185612fc2248c0b225e00f46188b5713d6304c2088c35187220fc393872f04fa2f643a388f9234627ec04c8ecd1d8e224c3678dab038203fc3f983810c923ad41be8c050bd21ee4180444997f6137412b8607182611241df8c39107e1c9c54d89ff120e253c4498ec7070a106a303c4b3066a138c1d382d90bea47fc5ec45f5819a245c3a34595983e152e44b8c388a17047c0b544878992223c765891c882f0ce4274895a88272f4c60d818f18010f161688a0b04590c2618483c486bf1b4445c4269815a1dbc4e182688043309403c802084d309a4056855b0edd0d0e5ce80c719e109a61a180ad04d21dbc25f8033073a0d7c89788951b6a10448c08d78873b2254666435f83961a4c44a8d5d0eee061c23086768687005c05688951b710c8622c84ad09f50c2e25784d1082502b644d80ac8613061c33b42f78be6214a144c6cb08ee411a0e2c2d9074e18e20d8c1cf108a388a03cc11d00f104b6403812c815b02b400b8735038a330c14491870d561e7c0d882bd20da235c91285ed10a21dc444a8e931ad906c62de879f0d562bdc3ea8735112a06c450f85f3019623620d8c5ed03610a2600b81c519861cd414482a70e7e41b4285922523fe138c1008851112a335c5a38cb28513005c95081c5112a270c28580ad0b7a005c3cf86ab038a2bdc3ee8cc30e6a0a246a8912f04321b2417b85ef1b1a1f0c2a5859485ef366c661882513e61bea144c6fd08c20a246cd818b0caa38ac30342899986209437e82f70bde0a246c642f788c212cc0e582d90e862d0c4e384871ddd0a2657b87dd0fc6105c66141c5838a0a2415988950ab631da144c1c5002e02b437e889505121c74349855b18ee106439988f911fa237c4d388f3133e271c3a185f311ae047c17b8d51098a44bc6cd86050312257c41288571116196c29e8bd085ef061c2308a81045e35b40e087fc8513156c3cf41c5838a005c056835f0d264a8437e82f70a16225420c88f911be468c4e382890c661d0c07f84cd09ba17cc696830911ad0bde00b80ad06be1a4c39a84bf112a0bdc4dc80f916a63dfc36486cd0e2244bc82a888b0fba06843e18f81238e3dcc190830b1ef23dd442f895700090bde39a82f7225e27ac36484b910a20d0c6248c89082231b21a1c6930dfa0d0c3a388f911fa468c479899f073a334c659818915010e760e589fd20d635f442b8e90868716ec689841119ed0bde25f869325421cd433f85ef05ee31546318c7d238e0b641a086c9037232240c5901e868312fc2fa42f78cfe17bc25f86930dfa0d0c47c88fd234623cc4a2899f0d3e12dc35e8cab1aae072c31984cd09ba13fc68f844105ee43849708341073a358235ec4bf030e118432a860719a61aa638886c711151a7e2dd8cef030e1184303467f897e1a4c37e8743138e237c1a18c5518c6471c16c800a8cfb0b647b945f58e22415444587e30fba105e4168a9503410d7e37e85f50f3e225468b8c8d19ae12dc3a380cd11f223fc47e91a3126a251420b8d8108d227ac6b282d9030e44cc1f4848d104a0d7c3ea92ca8507146c81d40ad815a1fac57b8283056643b44714283802e02b414185170e2230bc32b88250fd62bdc876889518ee366c302818901e622cc6a885ef06a309846c64283a1da1e7a07ec4a1226102b628b87110fd62bdc00b8735185e1b2433e8283015a142c0e5904b0ff603f444a8c770d3e366a141c5170e22005c39a86c9185e1fac57b86fd112a0d4414187eb15ee0d4400b81cb11920804825467d8f3e1fac57b85f50a2e1c4439a86c9185e195c41292a10dfa2d4c44a8c8d19ae36fc69f818909ba19f42f78daf04c235940dc88a9207e23f42d9899f169d19f65a18a4d039235944f58d8083670f1c0d9878914c912e625c82010ff60f1c2358ed68cab20ac8d0462793da0d6c3748e088c4b12341ef401589d60052304c4eb061b1c64891830d20d90dae092836a8c0f1a4c15390cc8beb0acc1538c448bdb4784891802101ae0dac72d407989d646a414886e300f1102e401881480f30fd403c81ef086226f40b2804504ed0fce891929120d906c642880d11ad900868f080d720da132c38c825b09d60fd421881b1081600843ee89988127046c0494017802e0fcc3b7450da0da478406b850c800f048440381951806001c1cf45db912a30b20ebc45509660efc0c58f62802f005c90181d68b9b118425980a28aa703643d04093812605b2286c50d19850e8e3c687912595075e0eb855307e60e8a2a9c89903ae0fcc42043a391363082102c72f0d0619f42a985db25aa129c27940e5876a03920ebc0170746081492f8b7903ad081610283f30a1516ee44a8c98840b0e8c1f985bb146e16f406585f30e421bf444a897f040a237489789c912e21d0a102c47d010e0f3c79182051ef116f644a889b19f516ee1d183f311ad16de0dc8f6687e72d4c00b4397912a2e2a17bc8050fbd0bd617b839e85d7096c26584e9078e12ac19f93030e320bd417983f304320bac1cb87e30f01150607387a08a1b06c4418882d02320bcc14b839e859b04843978cb502d605b42d582cc87470e8c00b450b912a120644d8cbc88331f2c63b43f1913631da1d1c121100e05b40b583a30b5e010c05243cf88ba4aaa1d1c1211bb9) (ReplayFast.packedGroup 6 0x117433b887088ff223c23f8827111e14c663a8cf91a9e307c22e847d0a61223e4138cf91a9e0b6469583a7066a12cc661906d23c220940c080c118bd21c623e9072904f209c4388883912e30e41588c8e90e3209c2658021092204241528e8e904f209c23e8a93112e346461c8d670a62323a427c4051951209e33b889708fa2a4c68c91db1acd0f5606d83d4904331d4224870504dd202639388f911fa468c04c88f31d8e362c07f86ad133a05b21afc1c10523047c1484309830e08bc1af83088fff24e44a684b88ffb136c3fdc45f20f91f7e1df82571fa629f23e9c71513551f2e658829b18d51dc622387708f2f1e5c60547af98b60a6c64e479799520a6c630479199960a6c640478999f231d4224825512dd1bce6a082ef1b050346379878110a203446c1435f86be23ba3c0c8511cd200123bbc82b031e0d64775477188c2351a3b4c3690e8e36ca3acc86121f11b760e4845503f90f166358c5b03920f122e8c69910d1169e8978d98869b133c25784fb12ca09540c383bf069914c60c382d90dba40121efc5310ba1071e76d81c706ad0f5e3388d6f0d790f560b885d50a62169c015435591be4b0413386d507a90d364a188df04d6099c1ef83e30daa0d541a683d6811f155c04746dd93d241ca365c2b104aa12bc0c386ca8db31b8c14c467f88b24714190447fa48227da21dc47f087519de265919e80a33f2c028466fa48e3a3a10cc06b03061fac32b881310061ffc10c8fae82cb1b6404b81648b671fac55c86568b2b24649158ea287c302746274183821201ac26487eb07c2145c38881830b66225c6c18dc10b2a336432d89490182263c1ba8671094243f46e145b38cae209428b8711053e225c6c18f191b810f8603581090306145c37191b11d1e145c38884d3053e225c6a087371b810bfe27b82ff087d060e6128cdc822f28940c78ee480d738b4084806b0306045c1f088970cfd1446125866f04a50f86084889707c2360c14f874704c623e48d189fd059a370a201c3bd091a13142018888822f38b444b81168647253c4a888c314020ccc44987f30a21045e08b83d3089611d41918d8319b2376c1d99094864709fc19145958caa360a191d23f19b20a7c0364183821201ac44b81170a2a48fc68c8cd9053e1da208bc897191e028e38c84cb232e47843b980911e1101ae701810900d6028c44b8d671a322bd464780cd0e0a13141d484af1b0613442278745053e33648978dc124960cd46c18dc31c6e21443458605022e24bc4cd89ef06ba0d5c3ea8889104a188c43f851b0b660c8c6d8809d1eb9045e4a68676814738b403581090146225c6c18443077e13441e983350752045c14f8cd9019a0954256865b1b821c440c1896f0faa2904446418387a611d416c8df9255a3a1a051c897095a323c6c187191f0e132c8cb91e11b8206040608595066a0ea44a38935147e0d72035c10901461b7471688971ace0f1c236806b0df63362035c4c5053e060c03546dd8dba38b239bc3ad0da11b7644b86dc8df713ac71d46dd89a20ea436e829f248e336236ec45b0e89028e051810907c333740decaf51f5d028e7168cdd0e32132c8cb91e1018206042568af719861f544128f931266251422d80a283071f5453a8ab71111045e225874480eb060c3ac807507860f82071c0e301b206f408b46898e4e07547538bd5140203fc8f788450c0a197c3448aa91b151b6e391924b1b391b663188e75094207740f1834f01b22dd20b2ce75023e07740f180d902c91b4625883008d971c1406692c111fa25144808443077e0f7c77e87448d8f210c22981d5123247b446546bd896a3e52355c4b5144220ac75d469f9b3a1a4e51089030ce113f6752891909f919fe9018cd88cef21c4465465b8caa478c5104655831e1652316c199035200aa2cac82b147913f66cc912f1a9d112667c80cd18e90846302868b0fb504267da8108840b1c048e04109889216541028109144608445ab8be904ae2d4c70a85fd23c21c645fd821515ee330c5f880c109ba0cd408180b5016e1f8c3ee83ab0c5a304c4048c39107e08d45f684fc8c5b2bdc3ea8e1517e212f4271862d095630e460583bd1102477a25cc45305de232c48882811b4504262ca91fb0a0a12840e88bf10b2a2d4c5fd83a702110dfe4ff894f11260dfc20d41098b2a30e48fd84e3182620fc5f88be90e4e13342828b5317f6196c605912f05b612e40848655112504265f88c2b0b2a141416d8bd9019a2d4c5fd91fb09c6304c1778c39107e12fc3f98905102a1e0c8a28f990f56042408a8a4b109d12e66188c3517da12e436490668cb7165461c91fb09c6304c41f8b5317f60cd45f487271102141422084cd04ae30ac2598a9b077e27fc4a78433083a224c4978bed0fe609f44098bd90faa411232aca03127628044a889268c93480c4fb42859026205414292228c731f040458f10840b3ed41024633a4b2260440b460784462232218c4c511162234419882f052e088c40a87af073d0ff626189d3033a10c413d43019dd6115c30a42058b2a0c042ad8657104a0d8c6188e1517b22fa41028b570a0a232401e8441182646ec60542058cae1fac1028ab91815081632b882506c630c468086f90dca38545ec87eb07a63bac0c788f911fa468c4cf8c391026205c76687650f0a07048e083fd186a)) (q (ReplayFast.packedGroup 6 0x6ac6f1419b89d23e1c19b4171912e01d40b880a309661c4403c82091b4233646a08129247e116c14f84e905b20ecc27d89651262438419981c680eb117c03c8209014605c40d381d9074e01e47c3885d197601d419a84b305b21fa438885850b46037c21080c114e636741ab8d8b12661a543e088b1239621fa083c3cd033632b203acd93074e033419a84b300ea24bc16c835680eb03343938aff11020cd412a84b3234627ec219842111261fdc3fa82d906ae24cc49b8929128a22c4480882103020f6403a8aa50382041c12680830c760cc4196c7bd1981041e34286c110fe1f046c54075820e04141c280750f7e0cb2210c839107a3bc46ce41d98412225c0d3c2550966368466c81290752116c14f830b034e25920b8c07901463e1c67540a380f2028c0b8855b097e14147e491fb151a109c22084cd03b2351c6308ca91ab634746b3883f05de0e9c1eb87d525962864782914487af0e9c19a80cd096e0d7455887ff125d0b9e461894f122107668f481bd03b20b9c69a8d251a720334180c3bf0d550b9e17383bf153620fc4a7926285cf35dc1808d7a83b312cc6c18dc11b760efc16c8116837b47a46358c8f0ffa316a0b8cfb3037a112c0518079096607640b88d9918ea35ac415818f04aa0efc1f183d71282367487e82e71b4213346958881066a10ca0b8c07903b206f4051817119ba082444b8d831b823504094865b158e1fa44314171912e01e405181bd0896337412a833521b612cc1048d831b8204a41df865b0caa1fa4060894102e210cc23a875505b23a1a0f8cd8310fa37020decfb300f206f40ec85151c190766051807903b21fa40f88d9918ea20ac0c790211292263c4808a21018205c40b78519013a18a41a3c6a11b1507c644b8c8f19b2370414f877683b308241a38128837b028c03c820906f207640f291b109d644441fa86e3037a1fa47e1888709321d9417f41d986f2028c03c91e903e2220421087150fd23f0c4438499092e20943b28915112e366465d8c75031e1c9c23f8d9d03b203041ac8a2083b307b46ec81710baa0764378843f10b21a0a23fc7030d2619c430280c113361a8c4ae4421814607c41a3c8971b32364c63a8301905628940c78358837b04a444b8d99037a364a13ec72f1396036a0f8c85d096636846478cd91b820ea414f8300837b31d4224869e814701e438c84cb0cee41b48f081810ee6030404880a320aa2a342138cc30faa20943b28f0505fa06f46a38d1d1ace20fc17783a7228906f60de8d251a8220fc16c8fe10bbe3cda0dec4b320423d9486f40a380f2028c0de8d4e8147082483f91e120da04a405180c1030212cc7df833505b2117c1d38357126625141f4818d904a330a094cda100d636ea03cc1290ab6063464b807919ea33b47e4810914e21d9c8cd8d18831b07c40948fc9021212fc2ad807914e20634388888b104a09f463087971952356c7718d6684fb47a408484b3077e0d1c44084db04fa2a3441f87af066a10cc3ef894111c2311a13ec27d11c225044a491a3120238643a38cca868f04249138c8f0842478c470418d94e23f2408484bf0ab606341a38c610f2e32a46af8349896e1b721a3c4db110247a408484b3088e0efc1a38a8d107e1ebc19a84330fbe250462386bd19a10d1e13e876911f223f48d189451c3223844158cd084fb466c623418da44e359c223818c83ef21a40fb41f182523f24084855b00f207c453887ca83ef1b247348bed20d507c609480791a8e3f246bb8109097e07c463581870e8e23f44a286a90a62351a0f8cfc91b0609f43c041299c863ecc0f88c1f025231d40c3825500f235ac1a384771b420d2469582e703ed0d2641f84db110231d40c38255077e111c2598335153610cc4a788f912822a0c20e882111c236740e08d93104a1cc414a849716b907de6b58da1107e136c44083bf088e21446ce91590f9e12444a741f18252220c1a3812900f2152c23b8649112e11641a486cb023a33741a6818704aa13b426787110dda375c0e081f103ee124c23f87e907a9124e1df84930daa44dc307885711c11bb61df88511c6e370c7698a81092223c2365c45919ba0d341d48e02834f069c1aa46498a9611640dc91131c6214c426783bf205a337454e88971b8114c663587771af5124625989431ffe230a23fcc8f0d9636ea1a3c12913ee01e46848477148601e409489f70a62342423b8e5f1cba152c848825f068e0b845c391e909660d241df843311f2225c210cc8f0e8e36ea1a4c8971b050d1e1a4834b068e3de4855842120e5097e0dc9113200904a6721807920da448c12f847f0252047472d821f02d911fe03c86770996124408484771a1211fc6a78d471a3a359c1d98dfc88ff1014376425f8996097c248810920da01e423b8d090cee11fc32482a51ad6072416c9053241a05dc723807d132111fe6a782a51951097e03c86771f66132c684847704be192423f84051ad6466c6d046ed9a560e9c9694649909e32ea298cbed04020a22117c8971ad6466c65d418d9b8233646c1818b0d4a07240eb818d045d14363b28cc288ff3f0c084425f8dda034203cca6108fe14c43248531104e33e46a782d9183e117423f84e9099601e433b850d20da448c23e8cbb23124a441e6825f20a64a641c782811f8d14c64138531104e33e46a782d9183e) (q (ReplayFast.packedGroup 6 0xcd424a84151bae13b4017912f1b3213142ec8d8b0d9e146c7298e17104a49ec44588890b924522051cda11ad620fc6cc86a50e02220410488511b3a1b2439181cf0c0a3c045d389a923de2564500859f1d4e1fcc08f87330bd101fe017912f1b321a946d085ed09d631d425b8189104223e44d391210e4620f4302835f0cbd01d60108029005e04248978d99249601d49018d2a80eb3674345802f0212131403a88511ad6368441f837900f30bbc2298e751c1e451c120914e8043225c0b88209005e44bc257802900f2342401090db1b82360c64782b101460ea46a0811d09da07f40e081cf1bae370a010c263004101e6017912f095e17b42758c8f1b763704158874708ce07f446f81c112ca0c2c6a0811d0db210c2010c209005e36ec64784670e32008413a889d20da0ff46c188511b8638dc6e086c90416067434c81cf1626459c8358db11f2201fc2cb4075878e44240f283f508da04443168146805300bc03c80751a5604a401492e70e32330c57b83fd106620bc08c8223052e0bd2014c079005e01d469580291ad632ec0848af5021606320cdc813105e0a5a085c02f225e36646d0859502161a220c6c2cd1b3904a603c80751a5600a46b58cbb1b4220fc6c9802f0252042468481c91c32241c48488df11e62544458912f0e8e107c6cc8c750d4a330c1198825062e21fa094c72709b200bc57a8c750e8e23e48d189fb1d8e224c085c0ff0fe6025e60281a680eb01e40148d6b1976364c01784c506f213bc085807525ce41b48f0825b198604a457b40759b4220fc0178e19012e242463a895123de330c27e80751b39042e03c8cbb1b2600a46b58da1107e00bc0848af518ea025c39384d90216224c3f98a2b07ad042e501893b1402254426c83a70971025e25b83350e4e136401784c50e8e23e48d189fb1d8e224c07f87f307023014164402980f232ec085809725ce00bc6d08c751b261d1c47c91a30052367439380991b161ab42d382090c2e062428d86cf201a3f8c859410b812e042c69584e9066d042e6c9809718ea1124084802f0ca6366423684b71b42138444083c704ae131419a810b1b3a07b40a38181104223e447f88fd086624d44cf8403104a394c1f08d8a82170cd401786531b3211b463a84b708923684270872711020f1c12b84c5107a06340c0810b028e0b5c0e09081135a26bc5028937121e224c1ab83811549063663a8705096e112441088f911fe23f42198935133e100c41291c0828f3b0c1254097805e364c57a810920da060438c802f07fa06cc6cc87011b42025c6ce81fb19862bdc16d8833105e1f740a382f90445025e39381cb107a2e9c4d4891f031a470203ac833105e01d203cc19b005e042404b8d0900f227dc44b84af225e33646c18c8f059e370203cc0970212225c03c41a7824210c203cc079054a336203cc02f225e330c419882f19b2360c6e0841100f104a61c882c6812f042404b89f7112e48fc6dd8c8f08ce3c3a04bc097112e00bc6a082eb004b201c0124097875248fc084809713ee225c051cdbb191e119c3a24097805e330c419882f112e00bc66c8467054a0c2c4b191a31e2601e66e180758e320c542d783fc80cb0a7c368402f80f200bc67680650ab612fc28291fb151a109c64b8441099a338468c8cf504ae0bbc4408727077e20fc20d89511402224c3f98e0f102620543f180751a223e1c1a08c530a8e12d48a2837b05cd01d625f8a8d19c234648fd84cd0ab6325c393842719ea20fc282844105de0efc20d89511402224c3f9894f12861b1c35e8d1518a616bc38c8f8d0ee64782032ce43005f01e40518f870e2200bc63080650ab612fc7e491fb151a41542138ca91ab6133468e8d670faa351c41f83d680cb3ecc017c0a30e2201e47c3802f0ab612fc2828fc923f62a3482a84271f9e222c22084cd037a20940328075077e3e1c8f484b3107e1fec64e8d350e0a033416c912d128225244a689011d4a10741378d3d0382060435a824d10b6027404b92cc80eb1c4482a87dd097e222c0d0882d0fc6349416c83a706820c5420590f50a8e224487c40658966360c66c8d410de60efc19a8aab05b20e9c74188c4805f01e40518f8700ea112c01781d918ea35ac12a8da1077e12cc44084db0db620fc3fe8d2b1cb60704191841c805f01d403c80a31f0e47a40ec8cbb1ad6136401787e91b421c9c03281c71a55019641f8a9b13fe0192017c07503b235ac1df8cbb09b201e40518f8718ea47a422584b30e2208246c980cd05e611d416c802f0252220441f81a710a21ad4305864322024414873834b127e2514436912c834f441c9568faa805f11d403c80a31f0e31d46c980cd1ad6112c38882090faa319c0178f8b025220fc1c2910710a21ad430581a7022602dc7e386f7050219d482943858e4e13643a388f9234627ec4a68eac85e701e40518f8703b201d465d91e9089634ac6b5871105e61f541bfc887106220b455942f3866a3e1c6c983bf09b212cc104812911021c9c41f8a9b06fe1e220ecc07900ea066c3f4844b08ea0764202419b841205c644b812880eb01e4923807501461c4403c81711a5613a40cd87e90b0a148408383d502320bcc1cf839b1002201424d81a116b907663aa9234838f1c444438813106220b414b419b82e201d469580a3033601e20d3d2b701f6) (ReplayFast.packedGroup 6 0x70e44a8d1e837b354c52d41b5a3e244320d9cbf7015a34a20d3c079034e06c67e482690399069e03c819f9136296a0cdc89b014d063641e88431a91060e44a8b9880f3226c03c855b014d05fe44a8cee828f22546314113912a3032053c8951aa101e644d8147014e18840898895249621446cf86911ada492c6cf884300f105ee34883c882e320f445140a7828e226c6a980a682d3210c5d040a791ae05a437f82b7112a029c51b8681221e1a4424792770cae1dbc6cd88250be618143a189c7123e188c28d835082d7253449c83af08a62a141c18778814f22540b48cfb14ae029c3ea84c51f8622244468a750ede20bc18a85f3137603fc60241699aa6059e57a88e2828f226c262855b02533f0c1348840823f21440028d2310861fe208ec6910d3a321208cc829108633da089c4eb078e11b471d40fd8e2a0c745ae40eba496047c3998e7503ba078c95480db267e059c97d40d980864a7a053c3350f31028e1df84d7231e076a032c4d300c901d60ea8ea91d45018e275864a802712640bf400f8026003c1034021992e0b6465440078042029c003402f843e39d2003c02f00c62d4c00340378e0a44ca003c02100c63094003820901460d8c2ad80371a3a351c6b38c611abe32a43cb8b4908aa1a940c481c90e4e336a01bc0210cae0d8c00382091e0a30940dc877101fa001c104802106c6156c61280d900ea444c68080eb096a1b8c37282090f9635ec0fe81c112d600da07ec0070412008461283630ab603648898c6b01d720fc075903881b3323c91381f081470084464806281331c9c04c407f84121742035c00f0369018e010806b000e08242a080a31e8611dc03187a1036e0134051833904ba047427683d1007501ae06c80fd000e353c0358da1022600843f5811f0c6205ac25080c1021601fa089c20913ee08ba031c51713ee1c4403140d980421fac264811301fa036465d40fd912e03f206cc4eb023e0a440fa81ef01b20dcc1ba8169008e296207ecd4109a203f2089c00704123d0c13f81131a56353c6c9806b18ea27dc25a81870e0a122c1358d9d10123682089c89709a603f603580071b76359c6a08c8f0e0a0eb44114063841206e412f900524023182003c0210fd6018c01084c90212001c48680fd0a05038e04886bb0a9d001e003802f8b660082003c0210fd600bc0db87a1009a001a051c5290232154c2538416805f00840868021021200bc0b28112805f038c0108c25005e028c0a340e381c60084086c7110a2d038e0108109184a0434089802f1a9e31d46c98d991056063c0a380c102521a4c5108d9d11fa267c7298d8b013a1aec12680e302f627d20a3c021021230940178c751a9e36640c7882b08be12d46c987eb06e60b5c1f48949131e394c1068d8a821b1fac26481e5236244441fa86e306321d9448e84a509420bfa017c02f09aa0084612827f043232046ad8d35021a1cdc6d941139976044c665412983d2077c06c4113830632a2085c711090d00be01780211b42041628280eb95220742051c0c100ff31d46b58d9908960c046a7402f80fe00ba031c0eb0fa500be010802f02ca0422017c021014e028c27880210fd6309401784b11b76018c6c187050432113c0db87a105ae030493888fd128a195c4128793225a066c6b340a380fe028c13f866f0211028e01080a3014f03ac0cf40a3805e098c2788dbb014e018c05140a789e20862051c021099206dc29487a10c4e13a477b811302c6029c3b6407f8e2a008407587f1135501ae6128020805f00846128c8e804300bc2628fc30041018e6d08c8f053e3362010c02f0042018c104806b225e156c6888c9713d6172c67a8c530ece06240e484d90d4a115466d87271a3101ae0108e4280c70084685802f021224340358cf880531c8c0d84021805200bc010890d021227ac2ad912f00fe12dc0318db31af6334438280cd0536268c70c406380fe12dc010855b005e172c486810913d61c0c0c480630f961e445a980cd0f5e09bc47c88ff127224d41168a4521bd018e0178021121a0424352807f096e44bc2ad89eb005201d43b488f92346018c22a8e1903fa0db4041838d0052136c49c88810042156c01785cb23d2327419a8433082a00842ad8c9d066a070401484db005e44bc48689eb021201d42e580a301fe0e9c1c340a3999600bc26285d902d233143678633256e146c528914880c701fc0178021225e2434084876911fa267c47c89fb2346156c4f5802900ea172c8f483d3196235dc76380a300c60e3469240639076468c76681c31d8e018c2708ae9096e220419a8105086609643e488570a3e2d3a051c0ff005e27ac2ad8cb109c21c9c44987f30146025c69240a38fe612dc19a838114562ac203fc02f004244bc2ad890d13d6042401480750b96311c63584e108aa072441f807f16a60f143d78d87074e1fcc19a88cb12a624ec6f6878280ff27ac635883f03921154766890912a2107c17680251d9a24244a88d87083d01d6734820117da1b24428906b0d3207da014c02f0042172c486810913d6156c8978cd91b82360c9108349191d008601780290042364c03a8209225e3664352807f1ad63424051827518ea12dc0c4882111fa23cc08582310223020c51c410b823e0704017827518ea12dc41088fd133e240412a8da109b622046eb84ed1a56))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec83640ad803a07ea053c01d0fc101de44d801d0f3e01dc04bc7150b0a168c08d827c80ef007403b80a702ce0484403809680ef0074056876f0f3e02e444a807718ee07449258d3102ea324435382a683a3225463b8185101e21f43ed8d6d0c061b5c0f6869b13ea324203bc01d015a1e7c03b8d31003a02b43b7879f15ee3e1c07191e10faa061464880c103a102e600e80ad0f3e1d0444a8259249602e212cc01d015a1dbc3cf8cc315ee3e1c07191e120da20943ea8185192203040c0851b1ca6144c2df406d876601b416c8489052d02b600b80ac834f0efc19a82d905de111473e9042822f12cc16c8116815b30740568d90831b1a1c2a6416588da0f1c2628a7510663a2a05cc259054231da012c9431ed9007600e8b53003a041400e80b9004a04667e48268817324340d94025803a00942ad811920b6044c05c8fc90bb622545ed8bf302ca2ff208cc01d0ab612fc32691c710a2069c08f8005031a19344288005112a2aac08c41a7804a069c13682a1028d09b644a8caa834f1d04012800b02f60a8444a81da82f7225416c8c9882cb0b641d38335052d045e1df8445022d03ce62a83a718b903ae1d3805785de434a00ec0571d3609a400e80919136210200ec89b0122015c74d912f004a2d1438e864d030a45744718605003a16cc2de401da25e061474d876f096e00740668747192223fc04e893501d61d1c47e899f104a20bc4198623062a146475e8223102503ae262888b11121b8c37387d5196a437c0d34091804a024444c82b907e1024602b83d3004a238c14d807909da18c202bc89b004a1c7402b869111c60244420826905661c443f48887054e3244295919503421f0c40b4091814e009447180570d22193439a81b90d92061404880eb0e8240f2075c6050d221f6a048c4130122234a02bc0eb0e22145c02b873b01e5015e075817b0e22145c3608165013a1c4428b85bd014e015c6c4417b81d60094471871d0c9a05ec648826d054f1c4428b85bd003a1dbc3f4837e803b1bfc00e429f907a210c6b6426d81d61c4428b81658e8203ce05385bd05b2002c1728c670eb61d7430640eb804a19340b287150fd2221c412915d030a238c30280a701e603ac14d4165804a19348ae81850c0a238c13685bd0cae20940b2829b01e6029a14dc2a1112a0962136c02511c606143b780cd112a1a4c6a84185912a366a049c18f201902460c3818b18e5009638c80250b9647e47c6850514e201ee3b9824324d9009644d818500f609fc57b87190a2e330c3c584cb004a096c32687351f0e2bd48f0906d0cee20dc3b282c30ee6064404884ef0e72024c36287c504a2109444d864d0e6a1b1444a829a80f7226c03d8185899604a203dc89b0fae299a012c89b053e2de43268185004a04844038195102a025c3ab85871802160c03d41858c9a0f4c2a0867715ee1f746618b790e6a16f40128121100e065440a87bb0eae161c0d0858300f6061423e826c853f41fc13441db83b6315214dcd8d0d1e2d32085c7eb021501d61df844500e9078630981e0841b04cc106407589b201d214bc4b70be902f625480bc852326dc6d541ef897e49ba0ecc64d03dd046e08d81d88077097401d428d838634720d9c3d30365059e1e98166834f0f4c0d340ad8b5a02b2134c20904d102ee39780ba85031324898405785c64ab44f4805684db0b6422f910082df2d4c0e140fb9f920e8c29940b39e3a41bc1879070801f0274554816f016603ec025804f049a339c007420b8e420a8496182d483bf18941ab40e3a0da47843b98f870416038a0eec0b714a901ee8f0906d0ee602442cb807b1551041e0ef810683b70b6463141758d6a076a02bc52f02ea282402b41378d8204da00fc9b91779004e00984ed04ba41b438c83270996065c39e833f07fd004e8d7801303ba1df41a7401389da13d414a8197003e1bac0094265907a210c636425fa22222ba12cccbd05723122125c24b09ee0e840238406840310dc132820117950906348864683e31a740f8423194f63d7c649422f912a334a106c0c9068506f674d8269002e06f444d912f041a27ac420420d82f2083408a422da132422c1888a1d060a26fc83d421f8b4629ca0dac1b50cb908661928329215101ce039809e83ef246c33d41bd87a6480c0fb41b380f207dc0d981bd022a0a842e588d084031ee427b41bd822a0ab442041b3837a0afc153873524be06cc0568cb683ef059c03c820103ee44bc08a89eb041b225461984111829045644a8bea81b712dc558402b8e1e168c08d811501b60f7c0154201913621040fbce9b04d1059e0b3890d03ed07ee44a8cd683ef07bc0b38fc904d205e20f7c1ef121a059a0fac033112a1c845de880d1a1907c63538cfe83df005c7e4816683d30eac1c5416791361e7c44d816683c7180c4fa416783c63a6c00b81c30776005c0f482a102cd07a60f485b31b1e1dbc2628721112a366c20c869d11f2237c8d189c7051a4aec3a141e995ea005a0f1c89b00f2299a0edc60b0e5e152404e85970a5e07842d581150bc90766397905c8387069c0e141d18bde22b20d3c1a7121a067a0e6c2a11435071e44a8d3a8363237c2dc85b104da12144ac41a78362069c5fa81bd9f9209a20d8c1a71136346a0d3c1b1034d06ce04089f6834f3a6c44d81b280f3226c03c81a7037a) (ReplayFast.packedGroup 6 0x5c00780b116a6145c340869103861be442985f3112a3572058c055055612fc7e48017016202d43ec8cc316a6109c78281c3000a1b4c2cd40b58162015400b8147221a23e48d18b2b02dd02c600b817e80ab005c007818280a3065c12e873306561f341b280b702f900ce16c80e506ae1f5424683e72595005e019805101620144019825b002e0f4c00788d705820aac38c8cc315ee08547c391e10f1620dc05b92370e66299a028c033002e02d415582bd00a2461c08a4051802e00cc25e842704f202d41558b7904b60f4c007871919862bdc10a91e11c2a01443c58765106e0b0c00c93070322139c05c8054816b02d408c80ea816b00cc25e842704f22de412d83d3001e038c38c8cc315ee08548f08e15104a1e2c3b2883718ce006405a811b260e064425984cd09ce22540798ba104ae069a019c017023a005c1e98033145e048415b8104824300cc1e98a2f023500ce00b812104d204f415b88d1002e04f409084bf084e0adc155800f068a03e41e980330196225425f8c490e9632344288265238e076c7cb413d824209a40758017097e109c0078121068a03e42598b5301c6007c0428335019a095415080f30e96171c4288895174205a41df84d71c220b9a090c2d3002e3f240078b55091e07fc03d411d801e239446b40b194d6047200bc121001e005c2de86810cae1fac28b882515ee1c4444d80b0802f04f400b415fa2ba22647854057801e235c02b81b50e421c7c9018480802f003c09088d70ede17cc1a283d305b2005c33b800a802f003c09088d7076a0b643b780cb0be60d1400b83d301f2015c886806d137623fc07f88dd14fe32440af868502ea00347c44175801e235c2f9815f071245720afc00f11ae06d41c4910e827b3bb400b412196a6005a08dc00f072d02160079126803f003c04240179136003c00f8681002e195c3f58517104a2bdc38880b1912a31dc0c68d9a803b110c00e407b8e2a046a00fc017033e005c2de84b3003e0eac19a807b14d62bdc134876f0faa1f8c2f986fd01961b4c1ae893712c222d42e0815f0b3e03fc04888951986132c38c825b07a6120452a8733264209e40be407b802e16f400f80570dfe3d6c47c91a3165601ec058811d84d2024208dc7331bca0c7203dc01f002e16f402b80c7066a0eac37f8f5b11f2468c59587990faa02c43b785f300f603fc44a84812212046c44d8d6d10fa061208dc7330e223c1c44640b1912a3f0c24e871505a6003c6f2831d0e66120202bc8e311320fc200bc00f002e015c1b18e150cae1a044128a1b031a071a02bc01f002e015c1e980b1097e0ed416c82168163005c02b800f1f9202c430080f9097e0f4c8e3867c80af225467140179f92007c00b83631a02385432b86f9104a003c340871d146e43b402b85f30236284408e885311cd046e47c88df2346271c5958ccf0e85015e019818d112a36d200bcfc904d2007c02b8121002e461c08d81150be61bf43698bef10a5048602b8fc9003e003c83685fd0a0a090c09e40579f9209a400f805711a212d408d8a110192225447f81c517e5046e13485da80af003c7e480f9097e0f4c8e3801f084e4a0402b823102f60ebc7c44057875e015a053c2651031015e59580a7121200cc4a885f30dfa1b4c4298c4d10c2015a082c89518a902ce05380b30dfa00ca059c0a7006617cc3488852814f003c2fc81f4803f003c39a801f014e02cc50f40bb866a4502059c269097e003c075874b2526109c2e38abd000a22540b4401f801e1cd450f84bf014e003c1e980f30166171c00f825b0e32330c57b87e3042a077413d401f801e029c07180f30166171c26e826901d64a5c00f88950175026604c88f881772ef45b4884917861a6c10587db176a07040f1401f801e029c07180f301661a042e3825704d203ac25f87110d6a415444587e3105a109c44a80f9177a2da45c5801f174212d43a38335062a23e48a080bb13b23812059c26901d612fc0078427112a02ca079c00f127903ae00788d481c7003c44a8b9281672cec5d040a7801e1cd47e48a1e80f746644324077895a115c6f34057888a1c4a00ec4ad1d6d003e0078077003a01ec7e480b3002e007403b807b0a0a003c5a9810520b63f2405980570386029c44a8cef153e3522053c0770a0a003c00e807b0166156c136873f0542029c0a340b3803a19a203dc7a902cd003e007850500ed003e03b807b001e3f2400b400f80f601dc1e9905b1f922d4c082800f00af10ac17e80eb0d6a1432007c05700ee12fc1e98b53020a471c7e4807b0e96416c92880f300aa1c8407180b3001e08b444a86a71a6502ce124811b05b202ca071c7d91986038c3b292c481e701dc25f83d3020a471c02b92511f9201ec3a5905b155602e439080f30236003c116873b03e21c4482a880b13cd046e35d86b5112a343462a8d130d363412079c1051f921f6407181f1014d015e39f8077097e0f4c5a98105238e3f2403d874b20b6029c0758057039a0152075ca89209e278c17d405787a602e4150889501e631b40ed8056817305ec05680eb0b7502b644a8cb2814f12fc5a98105238e3f2482d87d919862bdc071906d0eca1f8c121824705fa1f145a6407b80ee00747e4826902f201dc00e855b015a12fc1e9905b157a2d4c08291c700f6029c150811f000a2aac414407ba3c2)) (q (ReplayFast.packedGroup 6 0x3c67042cd801e3272164c00f17510b1e0078bba8587003c35742c1801e17fa15fc00f1a490af60078c6a8573003c6a342b7801e35da159c00f1ae10ac60078d6a855b003c6c142ab801e2f02153c00f1b650a860078cd08537003c6184297801e35ea149c00f1b310a3e0078d388517003c6e0427d801e345213dc00f191509e60078c4684db003c6654269801e32c2132c00f195109860078cba84b3003c5bd4257801e307a120c00f1b2508d60078d8a8463003c676422f801e356a116c00f172d085e0078c0a8417003c6af4205801e353a100c00f1acd07fe0078c1283f7003c61c41f7801e2f620fac00f184d07c60078b8883db003c67a41e9801e325a0f1c00f1a1507760078cf883b7003c68841d9801e314a0eac00f18e9074e0078c8e83a3003c63d41cd801e32020e3c00f18c107160078c868387003c5b341bd801e17da0dac00f16ad06ce0078d348363003c62d41a7801e34f20cfc00f1a55066e0078da08323003c6dd418d801e35020c2c00f1a31060e0078db082ff003c6d2417d801e2eca0bdc00f1aa905e60fb8803148d05d6230830882531adc094416f88c611445cd4169896218541e54149a12205247bc4167801e34ac15a8c5a82cb003c63582b51ad5057e00791fc828f003c64782b51b4104f600791d082731c344e94007801e001a096c61d0ec2001203ac0130cce440c03a90fc82531ca47b041218026199c8c28cc315ee1e2c7c3891523c21c6412d8a6b023b08542fe80b70469046e0078e8e8233003c1a38d98822b003c6a7882b1b31044e0078cf905b2353a056c0ad020b003c4fc4021801e008207ec00f235503ce0078cf9076a2ea2072c00f01ca362a075c00f08b63eba072c00f112e36c205cc00f08ca117c6a740ad801e2ea45c483a91721014638680131706199a009caf5171e003c0098051016a2de46a7401380a22de40288013015a132c05c8897001e35ac65d8ea512aa09e44d689191b3102e6028906d2246065c09640ad80a202b4009c86f002502b600780510c9a096c04b80ad1b42336468c845b095a48fc26586770e4a0aa41db8b3b0dde360c4b18965234624c451380ff100e0b640058003027204fc1ab8f3106660e92056c051098e0ce466187eb1239025e0078bc880a32e3c028809715ea0a3204bc097230e014405c409780a203940568af5012d03960289057017302e457a80b5801e3eba056c00f015a1f6457a8d5e815b02e457a800f172e351c654844b016a210c21d80ac81c7003c5d64097801e2e5c6a38097195102e60078af51a9d02d60079205172d02ce9b2829500eb125c5b1405180ea1c648368f8723c2448c0288cc28157003c74f4075971e02ac03a80b1801e380a056c3b109a20aa45568a3281572e3c03a80b1001e02ac8c28a6b192e332c6618af7019620943ea8f931266267c0078f8720da02b466840ab8762134425680aa8163003c509807481570aa451991a312c63ce203ac075015612f48f0906d1c2a03040c08af7084e1f540588b8f001e2e446708d25076a3f82058d06d097a109c661839104b6478457b82c3095613347e48e151d9e0bec5c7800f20da065c25e84270c9a47847e48e151d9e081c57b87d5030203040588b7b192e32c41d78fe08163330c4128fc91c2a1c6425e8b6307a6448c171842704ae02c4081800f0c9a39a44288fb71faa075416c8cf48163003c5c48b9f0966069a055ca6b00ea3e1c7da800f20da06048f080c10e321c8c4408aff1976364c5d48d2b1b32095c27081030c0a1c046618af7042a145c41287d5015633e425983ab066a25bc1ae83c3078224bc49991a3127225744cf828f03d2168431581d30fee147204bc1030b2901d604b84bd084e01d204bc00f012d02b60c0820480eb2e3c0078bc919b235043798d83020601d204bcfb51b4102464868a2e810b125c14a40798d92403202bc5a3251901563f58835063100ee2308e1c805b025c00fc73304ba14246f28f0701f9005e397831c801f005c44d800e802f015474d8269003e2bd4048400f80aa005c007803b003e00b42de403b8cae1fac1f7803a805b00b404285f3003e015489784c5001e04a400b80571bb6057a007c89b001d005e44d801700f2003e007801f14cd003e007802d0be6021600f801703363a6c3b7400f80aa3a6c897802d003e005c007876f0dfa02142de8a370cae1fac28b87ef02be20bc57b86e910a615540e14085810a015401682ab15ea06f2042c02d003e015474d876f01960d14155800f14d1015600f8017033500b600f800f11ad007e7e4801f005a44bc00b87a900f2252c0d98af502ce1c740e181d901e6333c1ce85f311ce095415b81b50cba271c2dd80c90cae1fac41289eb015a286411783af05de18145c281b1228500b600f801704da2d4c03c401f9f92015489787a903662bd42388017038607640b384bf001e007c01687ef0cae1fac28b882f09fe12846c28292805b0aac5a280b3075600b412082f6803f01543d481b308e22bd400b81c303b2059c89784bf1f92003c39a8691003e1fbc13086570fd61b1441789eb09fe0c542508a191b0a0df200fc0550f5206cc57a808505423f2400f8017038613740ec81670e42003c08d874711f2468c4fe828b038202c444a8ba0816311c425f8165078e080202acfc904d2005c08980551f92) (q (ReplayFast.packedGroup 6 0x136c0e380410b5a042409282af04621d1c47c894d096e04cc07c88810192095412e8505088206ac21983bd095602f441f8b76817b08c40e3828d017a0eac0dc8e9d041506ae19983351c020a320d4c1a90356079c8889203049505e62a48178849716b4092813301f2010408482af096a120c47c80c904aa156c158819f03ba37bc05d41e7a222049402085ad021206ac15784b5090623f44a281a903ce0ac40feca8f11c1079e0928041035602fc39885ad02120abc25a848311fa25141b18d010cae141437288251e0a1104470829705be07f415981c1058906ae0d4855b03a906a602085ad0212049405f84f1057611649019111004606a40d883b1239106a615d80c9046e0ec40584125800e287c0038041036a02fc11681250386061c25a84bf1f920b1c38281a906c61c440f8888b019a20941ac826e8353001c09281c31f920b1c3828097110202fc1168041036a11840c384b503720aac352882b01f62dbc16a84df0352281c4d28ac90dae444416d8301077e238444986df128225341c141a9916e238488882da81f7001c0da82ab0d4a3f24163817d0d9e03ec1414125800e461c50f40bf800e02fa067c2bd055e07fa05fcaef2406287c06780410e62097401e8fef012a444412583dd035e02b4195830704e223b42d580bf021209cc15d86650dee066c14982b10ce61a9441f915e819f287c020803d20da3fba04ac89d25d5011e14681b11dd60a3a020c74b00821ae435d804701c9014e57a8120808f02543a58ddb2496010435c86bb2222440c023812101720c8c48284750116014c79e8f3502ce39140b240539e463cec0b382ef02c9011e04a874b1bb6010435c911100a643f424b849f2206033c1f58409007a0c1c023804d120a40640b38e5702c9025602086b924961d2c50f405384ba440c02080530cc617842bf88851025014e02990fd092e079c39886830dca1bc430885e31006181a029d0fd092e440c88880410d761ad435c924b0e9609744d08f050cd639dc06783eb15ea01ec3d58307035214cc12483f9047644ac0be824b01f101063a6924b0e960cdc8818125025601048888095068e081415883bf00a50256888833703ce1d2c23a824e80a70b2409081d5040a02e40d58293003e1aac06482408083440c09581250e96492c19b8121068201040d59111064d01063a5924b06820cdc09081d5040a440c1a481250172014c398885b064e0a4c2758041031e485404a811920690d061ab834106ae0d0c88143578e96492c19b835182420c5a1a5c87d051d0d263a5833703ce444423a8250868f0d1c15a8a1e868f048444b81d286830cdc3a5924b0172014c6ed8a1f10b60d02135c26b0e060a9a1a1c74b24960cdc092812b0356287c05c8ddb0683225c258818d04020a2c1d884d111f50cde19b81e722060fac1264337a206033c9258ddb03ce1d2c095830700860c8c80c8337222225d41a0819f05920754158824b05de07740638f9886831d2c9258a1f067f0ad418b43378e96078601e8a1e80a7079c02981e08653074c5538190864f08140ea82b110fa0a4a135c4b1154e09ac117818f054d07860f39103024a0c1c30981e11dc215448888ab526722ad46e789a10a710c8e17682c9075a0b5203dc50900f50b7612081b318f20ada152c241045e110c15b424b807a1c6c027c04f1fdd08ee11d856b0aee28c211dc56b047615c42ac8f5884773d542b2916e846f12c445e40a39da2028a0b8c171053e367a0d1c5370e5a1c343b981a30a762f7a0f2c03d000e07c20eccfb503b1077e0f4829d03b10086010829d03b20b640e341ada40607a20ccc8ff11fa24d44a281de81d70abc0c38ff301d505ae4ed8ee8828f49fc16482a50369047608e8a6108f1047625e8719111a1f74445878b028e3f2412d801323c2047433341478e32001c8ff8f8d0e9a138c12384788247048c09dcb5305a9048e8f080c120da060438c82db045a0efc22281231a0207c2091c4b3066a0e9c16c916906ad03ae1df8187224902e605c80eb089e225c15640eb85d602e40758a1f007a2bd40a340b98276110412b82c9017200f422982b102462bd49744123878e1bec2fd81e52362442488885eb14da1bac09183990f720e3c8a6862d0495051e5878a4e8277082417540ab8f0e1e3440b404f800e4ba439991b10fce0bb40b381650332013c0a382ef0e6646c43f380ab26423fac11e8fd902763cfa055c2ef0e6646c43f3904f2289013e00392e90e6646c40b284530fce059c05584c1107221444d080cf2206079c87e830701fe049424f84a105ba05ac20489ef104a39dc40d89e106de013c2e190ff1d7a1a1443f87c101c9066600392e90e6646c40b287e702ce02ac26091eb033221440d4c0cf220643f42888307093e3b020ccc63d028f20fc0a340ab800e06640d681a9034a243497483eb22120cac8818239046e08ec457885101562f3415582db05921a2c2279166863300d418c431d8b22012429c43198ae21daa007c00f22250c5e0078cea8623003c3794109801e0422185c00f10e5034600780d08613003c2e94305801e3022180c00f1df50bfe00789dc85fb003c51a42f9801e112a17bc00f247d0bd6007919285e7003c86d403d801e00f2176c00f1d2d0bae0078a9285cf003c6bf42e3801e2fc216dc00f173d0b560078b90859f) (ReplayFast.packedGroup 6 0x9840ea8205088e0efc01b819f09ae01fc16b8371066644dc0fe407f877e111c25a8f031dce03aa01bc0f1036e090416b8036804f08247f7803d020a01fc0c083bf035a07740ea84b304aa031c0c38027033506b61db81ac835746140c4c007019d060610283b7046100960148019004a1fac57b82091fde0344011811b82360982012c029003200920a3c1d1046a0c24159834d20ed03ee01180d0804b082401281e904c209a493e844d076e00f48e440258412008c0128fef01a1009601280d080ff0ac41db81ec804b22bc15d814120da066c15881dd0302211403f8205088e0efc3e784b3129e0094661407f84122274428807f0d92457a067c3b901e502ee07c8f77012f06ac05f81e2805300641048007019e02ec897803d05560b6c12c91870386025c0c480fb03ca0da447c89a70052008c2e340fb89ce0974003803d05b644bc32b87eb0fde2d4c2af8505105e0c0416a833d07f6064c50c80fb0f860bbc74287b1205502ee00c80cf0176385432b8d01104a1be40a390ed04f2099489a88e0828f02ec70a8d010df20d8c32b88251f9200640a380cf04d20adc15c82bd052e28440c388fd133e340c01182e6819707a48c381d8817b09948c381c6817702ec00c855b028e3f245a980ca817700640a380cf1f9212fc003825504c603e405e81e904ca09a41368f5f096e28445468def11f202ec16640bd8032051c06780bd05723f2415b8a1111fa25140c3820d03da008c17381bf104a17320dfc4bf11161c443498296817b00640a380cf1f9202f411881e3142223e44a68023030a1f3c13e40bd89ce001c7e4826301f200640a380cf041202fc0df822f0e8e23fc46e8087076a056c07f80bd0e660a649098f0c837f12dc0038fc904c602fc07c84bf04120efc223818704ce23f44a283e3104a222c38885b6828f033c7e484bf000e0b6c1638123045a070c1df8447030e12d43828fed11fa25141f188250cae222c0f8871103ae0aaa067c4bf000e033c9408258819f033c10481bf097e2a347e482af2502032e0f4827904ca09a413682cd066a0eac06584b315ee330c83683bf088e1f5441281811ed1033e10481bf028e0abc06741bf800e38548768a22819f033c2e58278819f0f4c25f8a8d1f92001c8c380cf0362076407c81d3039a032c41f866105de02f44288f9a828f001c57782588033082413f8019000e051c1518a230b96048a0a3c1bf16a6051c3938fc903ce07841b1871120aa1f540e482b7057e0ae40f68b11066a0eac06584b31c15079e16d822d0602143a0f0c14716a606fc0e481e105b50726393922f121225440e4919b107e0b4414641e1857e0ae414b8b1103161a9448488f31ca906fe5a981470e4e00f416d82d5039248bc484895106020b420a3c1bf16a6051a0dfc2a3012d051e0a38097007a0bd415681e704020c4414383bf088e3aa20a3c1c90559006600381bf0392082413f814703c202e4104828908ee4afc05a81eb062e08548368019241907ae1048263030e229205ac0b50409079e04b8103031906fe1568897056106ce01188ae8353095425681a882d73c840b590028353031c1aa402789b603ac440802704cd06660c380c720060e4c7bb415f807a284410241259fde46c452740e58ebe2132036c45f08d2085a006c0e502660484006815f040a071c78784d5040100360998121001a0c5c15a806c801b16b41a28133024203e407280cb022603cc0ea8705024a063c1498199001a18ec4f286c10c7208d20ccc1330242032c1a2811301e616b407c8f88824b12cc0cc826e81cb04cc05c40bf817e0b1c06681c2817f032c06381cc80af008c91192b0805b00b40cf84df033500b626a84d10319008e016825d09e616ac011812502660852016c023230e02fc020805708fa00b202bc023017e01041f9402d824a008c8c3805716de00b4020810905d604cc07283231c9103960728125004604cc02081eb1bd5039601180570a921c64265842d037e377202bc0230e3204948c38041005a04241758133017e1cc412e86cf052203946618af701121d9448a87e3072a29541b092f503f2028423b8f4c805b008c12e82e10436008c38b873104ba015c30885a3005a0fdc2e7402d8fca24b411040238352008c01681cc804704940208023055e093a011c1a9017e079c01181b3045e44441b182b710fa0a9a0d9c48f03cd008e0d481252406008c0168241076206ca011c0412222480c0f381a9017e07bc25a848f0212090415b81870cae008c1df88250cfd07be247822e83cf06a409280bf00821cc412e81e7018e08c417181e30e2a168c750805703b6180c0f78eea83cf06a405f80410e6209740f3823105c6078c38a84b5030e168c750805704ce092c0ed42718312082a0f3c04103ce093e016810883cf00b40f3424b8c0607be47e899f0f29079e25b82550352049405f822f030e064413388f911fe23f446f8935128a25940f38033240644441208987054a1bba0f3c191110202fc1178125076e0eac12081b30cda07bc15b8441077e136c47a41ab8192032c0ec41a9808216b40848125017e06a40e382af040202f43f39111051a0ae426f90ed040a12c4553844d0762185205ec0bf017a444415c40bd817e071c02085ad0212049415782310e8e237c4b2820109b602f475f8204817b12fc27380bf0402)))) (q (q (ReplayFast.packedGroup 6 0x5c2378007115e11b40908019047a0924121818301a202bc0cd883d025a04943998a4e825b431c00280e50a8d03460688183067e02bc86388eb1582151c09640d183060cfc806889701a107861dc909883af001c00c41d18aae0b0a0e7c557058107362ab85268393155c29141c38aae15120dfc5570a8506f62ab853e836b155c1f241ad8aae06f2019c575006506ae2b980328117022c01941a78be200ca0d1c6a1006506862b78032832f15ec01941838d2a00ca0c0c569006505fe2b2803282fb1584019417b8aba00ca0b6c559006505a62be803282cf15e401940af8f8200ca02ac62700a901ee057807a8003158c000415f954e057a00fc0af003d059610483ce82a3065c0d140d982c60362028c13300a1051e0998120826f1e1c18e40af815e001a035c59d026d006e00d806a827715b4019413580324bb401e40bb803202ec8e9874e825f00f400c412d825a207a044c0890065048e099801c823b05b400c4117817e178440a402fa48200bc51c408d800e0072000c1bd060a264c000808c8077098c014813301f20abc07e8187097e232425a826711fa23cc01d80330e22415444587dd03421f0c07e84b5030e0abc13388fd11e61e3c34c887710c23e947d6884b061504161b18657001e06e4364876509ee410207ec0fb055e00f405a40fb94c2005a04ac0950079025e04b800481d73eac0a8916481c711a42328453181d03360c2889703b9005600a8016817f166411d80328147182400b401d802e007400c803d014627ac97640a3803200f400e80a3224627ac97540a389d61ccc8d4836b0529007600e8b0f002d007600b8019007a2bd44f592e88033287c00e84e3014611ac00c84c30a01028e50f80a300321c6468084e3023a2fe2019c0e300663ed411a40338066156c18140339f6a00cc003817d01d6033407e817b096a03ea019c00702fa02fc0fa80eb019a03f40bd818711fa23cc019836305221e3a019c00702fa03f40bd907701d6033406388fd128a23fc49a80bf03ea061c25a83b5006503f64f5801681f7120c7e4817e817f0084282846f01fa02fc07d830281fb304401040fb89ce1cb46ef874c804312fc01040eb971e001c0718235230e0c0c38c8e1501d641da071c89701c5036e3a2848901b503d631784731e4503c696f810881d712fc18483d302fa0d147e786e081c73ed40c140d184020a2c0c781d2819f118c22e8204801f003c0fb8217031e0a6a007c00f04e2071a066cfb503a102fe42880050f6620f44218d72817700f400c40a38246006204bc09702a605548ad40979e9205647ae40918976008621380168033005c50f802113d60062010c8c9143d006650f81c3097e08b47e482c7003207c407c91c7019a19f200cc01d00324ba42718a2308de2fe200cc55b143d005e00c801d002e042474d8020809b225c0fd402182123f2412b8021076e123c17140218212008453581f6804304247e4825703fe085c22182b52391005e00e801700420244026407f857e0d2c146404f875e06c2026c01d0266005c0278021009a0c8c19c828080a7014c10284b1038d014e25684b503a9013600e8017009e0be40998021230a1fac02683730f42014c34b842308ea455c8a985b905b9013617c87eb099203d402681b706e20bec19d90ff08ea2eda026c4c9009a485a029c4751f39008602781330042048417c80cf00fe014c07c8029012e2b3431d89e51fae47ca04bc1dd03da078c0ec84cf154e0ad430a4021826a013c04b8029004207b411881e3088a08c404b81d9096a07b41df84bf2502077c0f486ab09062cec0ed88f904fa1c442d491a30d6a182c32281850aa21d8c7664021809e025c014813301f212fc8e383b51f124a0401080ba812f04742824053845e0034118404f921a00f457a804f007a2bd4527813301f200a402988af240604cc067816502ce0bbc7cc887518b23fac7cf8fa70cb23dc2029c133019e293c0b28ddb2206059c8278aa0802f00740998053003a025c7e48a4f0266005a04bc133012e048400f409784ba1fa438a813315ea01ec94a407f81fa075425a8204802f1fa438a848f05a6379437a801701a100de0d383ab04f900a60998096804f04cc07c80971ef1009644b828a803b006400381b5003a024400381b5121a001c0f88fc9058e12fc16d822d024612cc0e180bf05b2045c155871120aa222c3ea88251fa2251c49a90df027500660148019003b001c50f4019805200640128027003a1c6428b8007041200dc1588261033601fc102803d012a038c352906d224620fc0ce8023060e21443648ff080ff0f4c158844704c20774104847700fe067c0978fda80ff0ac40cd883f04120f4c23b84471102008c4578851039e028a01bc03708b20aec01e8007041211dc53585fd1f7900de15d803d01d500760138007005200641048fef007a00dc03f801d038e099411882b9089a133c3a2801f045d007603f82091fde007415e81ed018e0bcc11b401d800e007413c801f04123fbc05d401d84123fbc03f801d12ce23cc4b288df099e1164003834d046e061c0b48aa70182076c0f187e919fa00ec0a3407f84123fbc01e800703ba07540cc8204806f00dc1048fef007a01fc075c0fb04c901fe1048fef007a116410491c8804f00a400c81ab004e0ee401bc7eb099208247f7803d0562) (q (ReplayFast.packedGroup 6 0x10c14d81090e1e0162021c09d047a004c00c90e720e2053c05c8f890122036201fc0010e9900c602d800121de1a640c1868b0c9a00c414d81090a561c3c01f87ab0086414402cc0590879010e018800121de1a6408485ad03061a2c14d852b21d23cbc01a81c912ee230402e8043011d016690f842f22a21902018c00121de1d6402d8f2f0c9a00c2024c22720e100c601590eb000243bc838803121d2160c019c197001500c6024905100ba082400090ef006600d429a800b21ee055401888ce809300ac875832f009200ac875891321d200d4005832f041241c402c8155011e22fc4ca81ce80570004877802b030101660bb805900be434c21a88e92406081a024c02b21d6160c874803500161eb40418209000243bc838825302aa487c80e90f721a6233c02f803192ee2304047402b800243bc01f802b0ca241443db90d30626439c21780d3002d00ae01f80610412002c02487b721a60c4c3d390e7038600ac4c1901520e223040188155011d0126041800104a20934015c00121de08e482886510e9a00aa021c103001500ae01f802b21d20184104800121de012430b804280b700046604049800243bc055800910da43da021c1d11362494c0da40099036002201fd0f900022184877402b800214f404185190b2d002604688368003000479780670092002c01590f100123f1409f805b05fa43ac2c090e9006a00fc0e7899711821dd482880a5011d00fe01585248013002402190ea801300ac87880010a4a002403385e70f363cbc024803f0d86002c03083050b5a06fc084812712f9010e000802b0a4a3cbc0338049007e1b0c00590f10b021dd48749051006a010c2d6923d180e06b2000c02b21e201242c490eb007e1adc001858f21d21b0c00585c500023e22033d0e7005621e48784043814a042201fc049007e43ac2c48f2f001600ac29280431f8a04fc08e40438012205201fc0c521d2002c015853d017e00fc00180671f12010c2e281630492091487380b901224b246a5929e80cf00ac87880018b6a000201fc0490d761acc32680c5005614f405f90f10f3a43a400580d51f8a019c557892312f6260c7c48925008601cc86980e50596006404f89db028600f403881bb00da414480a90e7007e05cc23c87c7081a040417840e5818a00ac29e80bf21d2002c87880d501ca3f12039d0f100e6039609982fc81ab012435d864d005643c43ce85c51f1203544b6925303790316024858f0b0243ac01590f1018a0394079802b00121492079cf2f00163f1409f82fc81cb01242c78f2f0b0243ac030802b21e21e7432681c312fa2654359800b1022073c21c814b1f11031607280490b1e3cbc2c0802b0d92031431a810902ba4052072c0490b1e3cbc2c090eb00c200ac878879d00160824433824720e240540aa80310231012601590f100923cbc0b4800a814b084c8384049805643c402490e924ae21ac87b4049805643c40bd90eb07da43e4015885f21e100ae07290eb01e63cbc2c9802b001605b4874813700921afc358800300de0292015c0f31e5e164c07290eb1d02002c0b690e9026e1c1c015809b025900ae0798f2f0b260394875800b02da43a49a390d324ae43dc42390150e0e04dc0af90e7080e0f6c10b823f0d6a4144001840f05724d24083802b0171057e0798f2f0b260394875815f21d205b4005415f841203cc79785930d9a3a043a8415d843a41c2096c2e10d9903ce079800a824f265404381ce8233023c44f88ba81e70394875817f0b1a43a4079810382aa41c2079c31901e643cc3d1898481e705fc0e7925b06a503963d6858701e619ac07287c481e7161c3d690f9258a215c87b40cb830e032a05ec0fd0179026635b809881bf4ac43a68807050903463f68f8e81931adc38540c7863e283c95740af815e06840d590be815f42cc0b390b08137049c032409983e648e203bc29d00ed024e6398c4305522d9203bc2b51971019600b8b0f0882092411e801708da11bc032809d0242014c00c8243149e01dc1028265038e0ee426984fb12ca237c553822f015e168c083821f0ace3aac5378ad10f16170c40e92a50a0e17a203bc01708da11bc032809d02420064527809b00ee07541308093115e084414980190106066c41e800501ca1c44174809901fe040c001819f036e044a04cc0191d8e242c46e851701e60774063815a812711b4237809d0242075411e8a5f0526066c04c8eea80ef005c236846f00ca02740908019149e0ee404982f700ee1b444b288df154e225c17f828b0fd2087a049c065013a005c236846f06a1019600b846d08de001c00c812101a2444452780530882020c03280930192259446f8897065103261dc82f709f5024e00c81d504820324006815f034e077447f88dd02c2057419180ff1575019600b846d08de001c090801901a2444452782490486037c032820503aa0464049829280cb005c23680d101be11bc003801902424444527824900ca07140d181e080cb005c23680d10486037c2378007003204848888a4f0492019413282a1031e068c8064065800e00641dc801708da034406f846f0242444452780530882134c27d896511be0194057c20b0cf2123c11840658882020c00b846d08de001c00c812101a2444405783b9149e014c26984fb12d224ac19880df00ca0b6424781da81a3) (ReplayFast.packedGroup 6 0xbe0748120800b001401791850e5a1c3403a81512422465c07080d7069e0212017c00500621f5c00c400580ae0014021805f025d001602b8139005e015c09c81af033a1dfc26189d502120164033806d01ba0cac030918700fa01bc002816f210e0c3c791406fa30e038c848406d80ce01640308057027206bc3bf84c313aa1c34084918704b6023c03780f7152e424479080b704563aca033c05900c2015c09c81af0efe130c4ea870d0212461c12d9185011e01bc07b8a9700da02dc332405980ae1dfc02c402f84ea00ba02bc0670212020c02b8073010e04cc030872d230e0024060807709d648a414a874901fe0704342815b11b623cc038823280ef11cc0468f2280e7461c03f805780ae019c084918708fa01c484840578106019c039807700ae0062047cb7f25163a2202bc0c1230e0c6c192808f01da015a047c3250636187c23982191dea41ca03bc11100e7020c0338073000e039c95680e12406461c386861f00ee11cc063407380ce04248c3801900c201cc26387b501ea0236231898a80e7461c0394083821e461c285801900ff002408480cf00ce2f7203bc5c5253a4d94101919680e7480c5bf4071a30e0592037c70d0e5a02ca036c06d22aa089c7a0406d844a08a47a24067821e010a030c06100e2030c725921080c31cb49b2829500de125c72740438086017e920801680bb061416c82008087461c00c80310085016e089800080b3461c23d40498092008a02bc47d237901463998125009f490400c4049830e03f2011c0fb062d004613f801913d62c3c0fb8fc900220124011827b03a620f434c81048093006401480f90075004602787e70021010e05192ea80833f24084403f81e207ea01dc019017a021c78689db1dd218ec7b58acd019500e60ee800d048100de8c38011001600ec084403583360edc0c24009a4060bb40998db716fd00160218037026611ec071800505da00fc01a8e3f1c820024457885100723f9c0a29164806b010c099803f13b600141768037006a026471c9364806b00fc099800516fe0bb40218037025637ac2e2920b006a0dcc35b85490ea6202c02b403f8086038c02040358086038c23d88af10a200e407540098e561adc0bc40058092001402180e308f605340ac803f1f52171401a40058086038c23d80370012429409480048093062440384008087002c069803680730ee414f40058072001408440398412038c01c820902b244a40a281590b8a3ef201cc15702b23c8a01bc039006e0014020c47b177200fe0a981591e9500e600280e2806f04cc00280a8806b3f7c0a090a4800b002c002874c80270ebc1da82ce80230ed40ec400b80060ebc1da809116a60b3a001c00300220bb2001c0030015004600881890672042a008c133017204bc0a3805300220ee41498115040a3bac0c788fd128a0fa416b81b703110046099812f028e0ee40ea4005800a1b0c09986bb0026004400192e9025e02d400286c30d8204cc35d8013002222bc00192e9077200ae0ea82110525004609980050d76004c36086c3000602440088037006a04bc01c83ab005500e609781b114c201fa01ac1df075604f2008c0050d861aec0998013002200d409980050d76004c00186c309ca02ec04886c1076a00ae0ed802b03b100d600286c30d760244185402b842208c2008c09100060ed40ef4005800a416c00b80050a0a04cc35c8013002200142378b530055004e00986668023001400882490a0900460ac814102a6000c0088b251e2a205c42a811680231afc78a80df0266004463f8b2506ce372c38480d08067293c018c123028d00160018031000a002e0058a4f034a051a002c03109f2053400186bf0d7201444578005006600d414e83b51b6e076201acc3d0d26328a019c0310006014435f800502661ae44578035000613e40198141053a165463283b508da0d6c0ec40359b6e04c2019c13316da0a741d78c56806304cc7da832303120ce409782808017000c8368a4e800b04cc03b8092800704cc901800b0e5a2dc400180310d861ae401c936525b60a5424b84a116fe374c79e8e34800700c4002800b16e21cb402892030d72377c273800280631d340054005801614145b8805124060104001c851000a000c04b400590a2047c00283b102e100ae1d7811e8017480c005809105d9002e90181330ab602b2004c851000a0ee40b8400382e20ad40534001800243bc0058f2f0066002c797800121de012400090ef0eb20004877843d007e43c43d5800b1e5e00048778e81000643ac015810910da43dc3c2881b032608842d2881314e600c43e8842906ed000e01f90f10006002c797800121de160c874800921ee233c30c8973136a0742004c03f21e200240648534801300fc87887ab10361e140c9800b1e5e160c87480350006000487780090c2e07444d991f5039a1dec3ee90f2807f0004196403190364762005c0310016164402d400b80620004005858b1981002e8758031007e000c0de897d132a41c4874804321ce026c0058031035a073c2da89d10b8a3e22021c00110f643ba01fc00121de1e943d390f921a6277c21e4031800243bc01890eb02fa002a018c00b000243bc740813b02ce43a410790f080070004660800121de1a640c1868b0c9a00fc018858b0b22000c875800b0c9e194487c90510f56))) (q (ReplayFast.packedGroup 5 0x1140a44005800200440998003000e02e40078049200a006c9539047000a002c45781cb0235002e0998a5f0015001609980891c5d0006099801d0001000e002801680030004099810d00150006099800b000211d40328005000e000c08980390bae3c7404587e900d5000e0668003028e008c099800108ea001400380530172006427d896511be2a9c17f80b503523bb40584001828e000400a81330172002c01385d720e6225c02e4001800604cc00581130072175c000401985ee0014179401585760ad400781470045004609980950015003e0fd81091f92225c12b400d8e3212f428184e32562005a004c019000e00f40a3800b230a41b438c84cb00121fa45ae863f1f1d002600591e10e32132c00c8007021217f439e8ecf0b5624844458af70c6e1774418882d04460c540ca8e6d0142273c05780891e55001e00c8a4f005e00640a392ec800b001c00c8005230e00440128b0f000a2324003812f0032002400682e300620ed4000400d800a3f2413f8007025e001400c9187001e00a407c80370075002600282e51412186a002c007003202e4004800d03360aec00a8185006a007c3ea87e90322036c0028022803f00340038019002a00d40c2800903360aec097820104122bdc0cc8022802b00ac007801f002a008a00fc009000e0064006819b057604bc100802d031a0ec4190896511be098c00f83288057003c38884c900a900360048209000e006427580a300463fbc07e9111115e1c8c34c883d1c3e05d2004c0070032003c89787110a2e003400491f7112e016a006c0070032003c01f802b00321c4428b8185225e0974006819100f60b4a015c89d028d00961578b0f0081003e0278133001613ac8fd400b803a02d40058025002e003c019802b04bd002e007801709d6002c18692ea804b003c00b800b04ba006401292eb0576042447687170b461ccc03180ef0a5a128c13b402580160134012801700160074007818b006606e488888af0d1a01e2019c0a3001d002e00b8033003a00640a3800f016a002c01581b28017003c00e80190016051c0298033008602d405c802d004613ec4b288df154e09ac0238eeb035214240ed40439a0e003a019c01d001e005c00c814700a1003e007802f025d003e019805325d2008c00c80b9001e002c0218205052609840cd8115031e3bac47c88fd0eee468c4a281dd16220fa40cf82d7036d010e17b84fb12ca237c05a8eeb0049003e00781b908fa4012019c019028e41b48c58214805f00640198134800b00140878043005e0204097402f800a01a40174031842e0b64171402f800a461c0878019001200bc02180b917b9) (q (ReplayFast.packedGroup 1 0x124002803d0266021c0b540058006000401182af0042003a001c00d000304cc00180090002004423e8001001e01240998003000e02e480280050096) (ReplayFast.packedGroup 0 0x3ed40eb80010042000400188c9002d000e001800116a6004a001c003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36040 : (runProg 6 (evenMask 217) (s36040,get4 s36040 0) p36040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h60 h64 h80 h88 h103 h104 h120 h124 h126 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z2817 120),(R Z7189 u80 80),(R u1 Z3 1)⟩,⟨Z561,Z3883,Z561,Z561⟩,⟨Z1354,Z4980,Z1354,Z1354⟩,⟨(R Z2056 u56 56),(R Z6070 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),(R u45 (R u29 Z3121 29) 45),(R Z7408 u80 80),(R u65 Z130 65)⟩,⟨Z729,Z4202,Z729,Z729⟩,⟨(R u29 Z1470 29),Z5160,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2240,(R Z6354 u88 88),Z2240,Z2240⟩⟩,⟨⟨Z303,Z3456,Z7515,Z303⟩,⟨(R Z986 u84 84),Z4534,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5467,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2334 45),Z6645,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z459,Z3649,Z7776,Z459⟩,⟨Z1158,Z4802,Z1158,Z1158⟩,⟨Z1846,(R Z5697 u127 127),Z1846,Z1846⟩,⟨(R u49 Z2532 49),(R Z6940 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u113 Z2934 113),Z7209,(R u65 Z28 65)⟩,⟨Z579,Z4013,Z579,Z579⟩,⟨Z1385,(R Z5011 u127 127),Z1385,Z1385⟩,⟨Z2156,Z6150,Z2156,Z2156⟩⟩,⟨⟨Z189,Z3319,(R Z7434 u80 80),Z189⟩,⟨Z781,(R Z4252 u127 127),Z781,Z781⟩,⟨(R u93 Z1490 93),Z5235,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2256 60),(R Z6418 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u103 Z336 103),Z3503,(R Z7540 u104 104),(R u103 Z336 103)⟩,⟨(R u20 Z1004 20),Z4604,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1733,Z5521,Z1733,Z1733⟩,⟨(R u45 Z2386 45),(R (R Z6781 u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z495,Z3712,Z495,Z495⟩,⟨(R Z1198 u88 88),(R Z4848 u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5746 u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2586 49),(R (R Z6974 u88 88) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u60 Z3007 60),Z7276,(R u1 Z45 1)⟩,⟨Z601,Z4074,Z601,Z601⟩,⟨Z1413,Z5064,Z1413,Z1413⟩,⟨Z2183,Z6226,Z2183,Z2183⟩⟩,⟨⟨Z247,Z3359,(R (R Z7463 u80 80) u104 104),Z247⟩,⟨Z797,Z4398,Z797,Z797⟩,⟨(R u93 Z1531 93),Z5270,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2283,Z6494,Z2283,Z2283⟩⟩,⟨⟨Z361,Z3563,(R Z7572 u88 88),Z361⟩,⟨(R u93 Z1083 93),(R Z4707 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1787 u39 39),(R Z5580 u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u64 Z2455 64),(R Z6818 u88 88),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z512,Z3741,Z512,Z512⟩,⟨(R u29 Z1260 29),Z4884,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1948,(R Z5846 u127 127),Z1948,Z1948⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7080 u80 80),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u60 Z3058 60) 64),(R Z7320 u88 88),(R u1 Z92 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4142,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1429 60),Z5122,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2215,(R Z6309 u80 80),Z2215,Z2215⟩⟩,⟨⟨Z284,Z3413,Z7496,Z284⟩,⟨Z929,Z4476,Z929,Z929⟩,⟨(R u29 Z1569 29),Z5426,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2312 45),Z6546,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z379,Z3613,(R Z7680 u88 88),Z379⟩,⟨Z1121,Z4757,Z1121,Z1121⟩,⟨Z1823,(R Z5637 u127 127),Z1823,Z1823⟩,⟨(R u113 Z2509 113),Z6876,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z542,Z3821,Z542,Z542⟩,⟨Z1329,Z4926,Z1329,Z1329⟩,⟨(R u103 Z2022 103),Z6010,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2764 120),Z7121,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u103 Z2832 103),(R Z7193 u80 80),(R u1 Z12 1)⟩,⟨Z565,Z3973,Z565,Z565⟩,⟨Z1358,Z4985,Z1358,Z1358⟩,⟨Z2107,Z6082,Z2107,Z2107⟩⟩,⟨⟨Z159,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7415 u80 80) u104 104),Z159⟩,⟨Z746,Z4212,Z746,Z746⟩,⟨(R u29 Z1474 29),(R Z5177 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2244,Z6362,Z2244,Z2244⟩⟩,⟨⟨Z321,Z3463,Z7522,Z321⟩,⟨(R u20 Z992 20),(R Z4550 u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5475,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2357 109),Z6682,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z472,Z3672,Z7825,Z472⟩,⟨Z1170,Z4808,Z1170,Z1170⟩,⟨Z1853,Z5711,Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z6947 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u60 Z2961 60),Z7224,(R u65 Z32 65)⟩,⟨Z584,Z4031,Z584,Z584⟩,⟨Z1393,(R Z5020 u127 127),Z1393,Z1393⟩,⟨Z2160,Z6178,Z2160,Z2160⟩⟩,⟨⟨(R Z193 u84 84),Z3325,(R Z7438 u80 80),(R Z193 u84 84)⟩,⟨Z785,Z4332,Z785,Z785⟩,⟨(R u93 Z1496 93),Z5242,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2260,Z6434,Z2260,Z2260⟩⟩,⟨⟨Z343,Z3510,(R Z7544 u104 104),Z343⟩,⟨(R u20 Z1008 20),(R Z4620 u127 127),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1737,Z5533,Z1737,Z1737⟩,⟨(R u109 Z2409 109),(R Z6786 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z499,Z3718,Z499,Z499⟩,⟨Z1203,Z4854,Z1203,Z1203⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5768,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2602 113),(R Z6984 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3041,(R Z7298 u80 80),(R u65 Z65 65)⟩,⟨Z611,Z4094,Z611,Z611⟩,⟨(R u60 Z1417 60),(R Z5072 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2187,(R Z6246 u88 88),Z2187,Z2187⟩⟩,⟨⟨Z262,Z3373,(R Z7472 u80 80),Z262⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4418 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5278,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2291 u124 124),Z6507,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z365,Z3569,Z7590,Z365⟩,⟨Z1098,Z4736,Z1098,Z1098⟩,⟨(R u103 Z1796 103),(R Z5597 u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6827 u88 88),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z518,Z3761,Z518,Z518⟩,⟨(R u93 Z1286 93),(R Z4897 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z5966,Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z7085,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u60 Z3062 60),(R Z7341 u88 88),(R u1 Z102 1)⟩,⟨Z693,Z4148,Z693,Z693⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5132,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2222,(R Z6314 u80 80),Z2222,Z2222⟩⟩,⟨⟨Z288,Z3425,(R Z7502 u88 88),Z288⟩,⟨(R Z933 u84 84),Z4493,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1590 93),Z5436,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2317 109),Z6562,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3617,Z7725,(R (R Z402 u88 88) u104 104)⟩,⟨Z1138,(R Z4767 u127 127),Z1138,Z1138⟩,⟨Z1827,Z5657,Z1827,Z1827⟩,⟨(R u113 Z2514 113),Z6903,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z546,Z3830,Z546,Z546⟩,⟨Z1333,Z4932,Z1333,Z1333⟩,⟨(R (R u103 Z2027 103) u104 104),Z6034,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u126 (R u120 Z2774 120) 126),(R Z7150 u104 104),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7200 u80 80),(R u65 Z20 65)⟩,⟨Z569,Z3983,Z569,Z569⟩,⟨Z1369,Z4992,Z1369,Z1369⟩,⟨(R u109 Z2121 109),Z6095,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z172,(R u64 Z3216 64),(R (R Z7423 u80 80) u88 88),Z172⟩,⟨(R Z771 u80 80),Z4219,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1479 29),Z5211,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2248 60),Z6378,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z328,Z3469,(R Z7531 u104 104),Z328⟩,⟨(R u20 Z996 20),Z4556,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5489,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6725,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z481,Z3689,Z481,Z481⟩,⟨Z1187,Z4821,Z1187,Z1187⟩,⟨Z1860,Z5719,Z1860,Z1860⟩,⟨(R u113 Z2556 113),(R Z6951 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 Z2989 126),(R Z7235 u88 88),(R u1 Z37 1)⟩,⟨Z589,(R Z4048 u127 127),Z589,Z589⟩,⟨Z1400,Z5037,Z1400,Z1400⟩,⟨Z2171,Z6191,Z2171,Z2171⟩⟩,⟨⟨Z218,Z3333,(R (R Z7445 u80 80) u104 104),Z218⟩,⟨Z789,Z4351,Z789,Z789⟩,⟨(R u29 Z1503 29),Z5253,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2269,(R Z6458 u88 88),Z2269,Z2269⟩⟩,⟨⟨Z347,Z3528,Z7550,Z347⟩,⟨(R u20 Z1015 20),(R Z4670 u127 127),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1756,Z5546,Z1756,Z1756⟩,⟨(R u109 Z2421 109),Z6795,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z503,Z3725,Z503,Z503⟩,⟨Z1209,Z4862,Z1209,Z1209⟩,⟨Z1930,(R Z5782 u127 127),Z1930,Z1930⟩,⟨(R u113 Z2612 113),(R Z7038 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3048 u124 124) u127 127),(R Z7308 u88 88),(R u65 Z69 65)⟩,⟨(R Z616 u80 80),Z4103,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u20 Z1421 20),Z5096,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2198,Z6266,Z2198,Z2198⟩⟩,⟨⟨Z269,Z3385,(R Z7486 u80 80),Z269⟩,⟨(R u113 (R u65 Z872 65) 113),Z4450,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5293,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2298 45),Z6525,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z369,Z3575,Z7625,Z369⟩,⟨Z1108,Z4742,Z1108,Z1108⟩,⟨(R u103 Z1808 103),(R Z5607 u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2490 49),(R Z6840 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z528,Z3774,Z528,Z528⟩,⟨Z1304,Z4909,Z1304,Z1304⟩,⟨(R Z1972 u104 104),(R Z5982 u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2720 113),Z7089,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u60 Z3066 60),(R (R Z7399 u80 80) u88 88),(R u65 Z116 65)⟩,⟨Z714,Z4164,Z714,Z714⟩,⟨Z1451,Z5139,Z1451,Z1451⟩,⟨Z2230,(R Z6322 u80 80),Z2230,Z2230⟩⟩,⟨⟨Z292,Z3433,(R Z7506 u88 88),Z292⟩,⟨Z962,(R Z4510 u127 127),Z962,Z962⟩,⟨Z1606,Z5445,Z1606,Z1606⟩,⟨(R u109 Z2322 109),(R Z6602 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z406,Z3635,Z7739,Z406⟩,⟨(R Z1143 u88 88),Z4772,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨(R u113 Z2519 113),(R Z6920 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z551,Z3860,Z551,Z551⟩,⟨Z1343,Z4961,Z1343,Z1343⟩,⟨Z2043,Z6046,Z2043,Z2043⟩,⟨(R u126 Z2780 126),Z7156,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2895 49),Z7205,(R u65 Z24 65)⟩,⟨Z573,Z3999,Z573,Z573⟩,⟨Z1381,Z5003,Z1381,Z1381⟩,⟨Z2150,Z6126,Z2150,Z2150⟩⟩,⟨⟨Z180,(R u64 Z3274 64),(R (R Z7427 u80 80) u88 88),Z180⟩,⟨Z776,Z4235,Z776,Z776⟩,⟨(R u93 Z1485 93),(R Z5221 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2252 60),(R Z6402 u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z332,Z3495,Z7535,Z332⟩,⟨(R u20 Z1000 20),(R Z4588 u127 127),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1712,(R Z5502 u127 127),Z1712,Z1712⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6748,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z488,Z3706,Z488,Z488⟩,⟨Z1193,(R Z4837 u127 127),Z1193,Z1193⟩,⟨(R Z1867 u104 104),Z5733,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2576 49),(R Z6959 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2999,Z7246,(R u1 Z41 1)⟩,⟨Z594,Z4056,Z594,Z594⟩,⟨Z1409,(R Z5050 u127 127),Z1409,Z1409⟩,⟨Z2179,Z6206,Z2179,Z2179⟩⟩,⟨⟨(R u65 Z232 65),Z3341,(R Z7451 u80 80),(R u65 Z232 65)⟩,⟨Z793,(R Z4368 u127 127),Z793,Z793⟩,⟨(R u93 Z1527 93),Z5261,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2275,(R Z6474 u88 88),Z2275,Z2275⟩⟩,⟨⟨Z357,Z3536,Z7564,Z357⟩,⟨(R u93 Z1070 93),Z4675,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5567,Z1762,Z1762⟩,⟨(R u64 Z2451 64),(R Z6806 u88 88),(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z508,Z3735,Z508,Z508⟩,⟨(R u20 Z1218 20),Z4870,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1943,(R Z5806 u127 127),Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z7068 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨Z88,(R u60 Z3054 60),(R Z7312 u104 104),Z88⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4120 u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1425,Z5105,Z1425,Z1425⟩,⟨Z2209,(R Z6298 u80 80),Z2209,Z2209⟩⟩,⟨⟨Z276,Z3393,Z7492,Z276⟩,⟨(R u20 Z894 20),(R Z4467 u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1565 29),(R Z5306 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2303 45),Z6535,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z373,Z3591,(R Z7641 u88 88),Z373⟩,⟨Z1117,(R Z4750 u127 127),Z1117,Z1117⟩,⟨Z1819,Z5618,Z1819,Z1819⟩,⟨(R u49 Z2505 49),Z6850,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z534,Z3816,Z534,Z534⟩,⟨Z1317,Z4916,Z1317,Z1317⟩,⟨(R Z1976 u104 104),Z5994,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2757 u56 56),Z7105,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 (R u60 Z3070 60) 64),(R (R Z7403 u80 80) u104 104),(R u65 Z126 65)⟩,⟨(R Z720 u80 80),(R Z4187 u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5148,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2236,(R Z6342 u80 80),Z2236,Z2236⟩⟩,⟨⟨Z297,Z3451,(R Z7510 u88 88),Z297⟩,⟨Z982,Z4519,Z982,Z982⟩,⟨(R u64 Z1626 64),Z5459,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2329,(R Z6618 u104 104),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z440 65),Z3642,Z7752,(R u65 Z440 65)⟩,⟨Z1148,Z4777,Z1148,Z1148⟩,⟨Z1835,(R Z5679 u127 127),Z1835,Z1835⟩,⟨(R u49 Z2525 49),(R Z6935 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z557,Z3875,Z557,Z557⟩,⟨Z1348,Z4969,Z1348,Z1348⟩,⟨(R Z2052 u39 39),Z6059,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2809 u56 56),(R Z7176 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 (R u103 Z2819 103) 120),(R (R Z7190 u80 80) u88 88),(R u1 Z4 1)⟩,⟨Z562,Z3884,Z562,Z562⟩,⟨Z1355,Z4981,Z1355,Z1355⟩,⟨Z2083,Z6074,Z2083,Z2083⟩⟩,⟨⟨Z141,(R u45 (R u29 Z3125 29) 45),(R Z7409 u80 80),Z141⟩,⟨Z741,Z4206,Z741,Z741⟩,⟨(R u29 Z1471 29),(R Z5164 u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2241,(R Z6355 u88 88),Z2241,Z2241⟩⟩,⟨⟨Z308,Z3458,Z7516,Z308⟩,⟨Z988,Z4535,Z988,Z988⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5468,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2336 45),Z6646,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z465,Z3651,Z7789,Z465⟩,⟨Z1161,Z4803,Z1161,Z1161⟩,⟨Z1847,(R Z5701 u127 127),Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R Z6941 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2942 u125 125),Z7212,(R u65 Z29 65)⟩,⟨Z580,Z4016,Z580,Z580⟩,⟨Z1388,Z5014,Z1388,Z1388⟩,⟨Z2157,Z6170,Z2157,Z2157⟩⟩,⟨⟨(R Z190 u84 84),Z3320,(R Z7435 u80 80),(R Z190 u84 84)⟩,⟨Z782,Z4314,Z782,Z782⟩,⟨(R u93 Z1491 93),Z5236,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2257,Z6422,Z2257,Z2257⟩⟩,⟨⟨Z340,Z3505,(R Z7541 u104 104),Z340⟩,⟨(R u20 Z1005 20),(R Z4617 u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1734,Z5526,Z1734,Z1734⟩,⟨(R u45 Z2394 45),(R Z6782 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z496,Z3713,Z496,Z496⟩,⟨(R Z1199 u88 88),Z4849,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5754,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2587 49),(R Z6975 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z3009 60),Z7285,(R u65 Z62 65)⟩,⟨Z605,Z4078,Z605,Z605⟩,⟨Z1414,Z5066,Z1414,Z1414⟩,⟨Z2184,(R Z6234 u80 80),Z2184,Z2184⟩⟩,⟨⟨Z255,Z3361,(R (R Z7464 u80 80) u104 104),Z255⟩,⟨Z798,Z4402,Z798,Z798⟩,⟨(R u93 Z1532 93),Z5271,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2286,(R Z6502 u104 104),Z2286,Z2286⟩⟩,⟨⟨Z362,Z3564,(R Z7573 u88 88),Z362⟩,⟨Z1091,(R Z4708 u127 127),Z1091,Z1091⟩,⟨(R Z1788 u39 39),Z5587,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2457,(R (R Z6821 u88 88) u104 104),Z2457,Z2457⟩⟩,⟨⟨Z513,Z3756,Z513,Z513⟩,⟨(R u29 Z1261 29),(R Z4888 u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1949,(R Z5856 u127 127),Z1949,Z1949⟩,⟨(R u120 Z2660 120),Z7082,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 (R u60 Z3059 60) 64),Z7330,(R u1 Z99 1)⟩,⟨Z671,Z4143,Z671,Z671⟩,⟨(R u20 Z1430 20),(R Z5126 u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2217,(R Z6310 u80 80),Z2217,Z2217⟩⟩,⟨⟨Z285,Z3417,Z7497,Z285⟩,⟨(R Z930 u84 84),Z4478,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5430 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2313 109),Z6550,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z380,Z3614,(R Z7683 u88 88),Z380⟩,⟨Z1127,Z4758,Z1127,Z1127⟩,⟨Z1824,Z5638,Z1824,Z1824⟩,⟨(R u113 Z2510 113),(R Z6886 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z543,Z3823,Z543,Z543⟩,⟨Z1330,Z4927,Z1330,Z1330⟩,⟨(R (R u103 Z2024 103) u104 104),Z6014,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u126 (R u120 Z2771 120) 126),Z7122,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2867 120),(R (R Z7194 u80 80) u104 104),(R u1 Z15 1)⟩,⟨Z566,Z3975,Z566,Z566⟩,⟨Z1359,Z4986,Z1359,Z1359⟩,⟨(R u109 Z2110 109),Z6086,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨(R u20 Z160 20),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7416 u80 80),(R u20 Z160 20)⟩,⟨Z747,Z4213,Z747,Z747⟩,⟨(R u29 Z1476 29),Z5178,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 Z2245 60),Z6366,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R Z322 u39 39),Z3464,(R Z7523 u104 104),(R Z322 u39 39)⟩,⟨(R u20 Z993 20),(R Z4551 u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5476,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6716 u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z475,Z3674,Z7835,Z475⟩,⟨Z1172,(R Z4812 u127 127),Z1172,Z1172⟩,⟨Z1854,Z5712,Z1854,Z1854⟩,⟨(R u113 Z2553 113),Z6948,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u60 Z2962 60),Z7225,(R u65 Z34 65)⟩,⟨Z585,Z4032,Z585,Z585⟩,⟨Z1394,Z5024,Z1394,Z1394⟩,⟨Z2161,Z6182,Z2161,Z2161⟩⟩,⟨⟨Z194,Z3326,(R Z7439 u80 80),Z194⟩,⟨Z786,Z4334,Z786,Z786⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5246 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 Z2261 60),Z6438,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3512,Z7546,(R u103 Z344 103)⟩,⟨(R u20 Z1009 20),Z4654,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1749,Z5537,Z1749,Z1749⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6787 u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z500,Z3719,Z500,Z500⟩,⟨Z1204,(R Z4858 u127 127),Z1204,Z1204⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5769,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2603 113),Z6990,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3045,(R Z7300 u80 80),(R u65 Z66 65)⟩,⟨(R Z612 u80 80),Z4096,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u20 Z1418 20),Z5088,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2188,Z6254,Z2188,Z2188⟩⟩,⟨⟨Z263,Z3375,(R Z7477 u80 80),Z263⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4420 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5280,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2292 u124 124),Z6510,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z366,Z3570,Z7612,Z366⟩,⟨Z1099,Z4737,Z1099,Z1099⟩,⟨(R u103 Z1797 103),Z5598,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z6831 u104 104),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z519,Z3763,Z519,Z519⟩,⟨(R u93 Z1287 93),Z4904,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,(R Z5970 u80 80),Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z7086,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 (R u60 Z3063 60) 64),Z7381,(R u1 Z103 1)⟩,⟨Z694,Z4150,Z694,Z694⟩,⟨Z1440,Z5133,Z1440,Z1440⟩,⟨Z2223,(R Z6315 u80 80),Z2223,Z2223⟩⟩,⟨⟨Z289,Z3427,(R Z7503 u88 88),Z289⟩,⟨Z934,Z4494,Z934,Z934⟩,⟨(R u93 Z1591 93),Z5437,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2318 109),Z6574,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3620,(R Z7733 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1139,Z4769,Z1139,Z1139⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨(R u113 Z2515 113),(R Z6905 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z547,Z3854,Z547,Z547⟩,⟨Z1335,(R Z4936 u127 127),Z1335,Z1335⟩,⟨(R (R u103 Z2028 103) u104 104),Z6038,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u126 (R u120 Z2775 120) 126),Z7152,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z7202,(R u65 Z21 65)⟩,⟨Z570,Z3984,Z570,Z570⟩,⟨Z1370,Z4997,Z1370,Z1370⟩,⟨(R u109 Z2122 109),(R Z6110 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z174,Z3237,(R (R Z7424 u80 80) u88 88),Z174⟩,⟨(R Z772 u80 80),Z4220,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1481 29),Z5213,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2249,Z6382,Z2249,Z2249⟩⟩,⟨⟨Z329,Z3471,Z7532,Z329⟩,⟨(R u20 Z997 20),Z4567,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5493 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2362 109),(R Z6733 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z483,Z3690,Z483,Z483⟩,⟨Z1190,(R Z4825 u127 127),Z1190,Z1190⟩,⟨Z1864,Z5720,Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z6952,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z2990 126),Z7238,(R u1 Z38 1)⟩,⟨Z590,Z4050,Z590,Z590⟩,⟨Z1401,(R Z5041 u127 127),Z1401,Z1401⟩,⟨Z2176,Z6194,Z2176,Z2176⟩⟩,⟨⟨(R u65 Z221 65),Z3335,(R Z7446 u80 80),(R u65 Z221 65)⟩,⟨Z790,Z4352,Z790,Z790⟩,⟨(R u29 Z1505 29),(R Z5257 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2270,(R (R Z6462 u88 88) u104 104),Z2270,Z2270⟩⟩,⟨⟨Z353,Z3530,Z7554,Z353⟩,⟨Z1042,(R Z4671 u127 127),Z1042,Z1042⟩,⟨Z1759,(R Z5550 u127 127),Z1759,Z1759⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6798 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z504,Z3726,Z504,Z504⟩,⟨(R u20 Z1212 20),Z4863,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1936,Z5797,Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z7039,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3049 u124 124),Z7309,(R u65 Z70 65)⟩,⟨(R Z617 u80 80),Z4104,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5097,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2199,Z6270,Z2199,Z2199⟩⟩,⟨⟨Z270,Z3386,(R Z7489 u88 88),Z270⟩,⟨(R u113 (R u65 Z875 65) 113),Z4451,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5297 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2299 45),Z6527,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z370,Z3577,(R Z7633 u88 88),Z370⟩,⟨Z1111,Z4744,Z1111,Z1111⟩,⟨(R u103 Z1809 103),Z5608,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2491 49),Z6841,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z530,Z3810,Z530,Z530⟩,⟨Z1307,Z4910,Z1307,Z1307⟩,⟨(R Z1973 u104 104),Z5986,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2731 u125 125),Z7092,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u60 Z3067 60),(R Z7400 u80 80),(R u65 Z117 65)⟩,⟨Z715,Z4170,Z715,Z715⟩,⟨(R Z1460 u84 84),Z5141,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2231,(R Z6323 u80 80),Z2231,Z2231⟩⟩,⟨⟨Z294,Z3434,(R Z7507 u88 88),Z294⟩,⟨Z979,(R Z4512 u127 127),Z979,Z979⟩,⟨Z1623,Z5448,Z1623,Z1623⟩,⟨(R u109 Z2324 109),(R Z6606 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3637,(R Z7741 u104 104),(R u1 Z408 1)⟩,⟨(R Z1144 u88 88),Z4773,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1832,(R Z5671 u127 127),Z1832,Z1832⟩,⟨(R u113 Z2521 113),(R Z6932 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z554,Z3861,Z554,Z554⟩,⟨Z1344,(R Z4965 u127 127),Z1344,Z1344⟩,⟨Z2045,Z6050,Z2045,Z2045⟩,⟨Z2787,Z7165,Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u113 Z2921 113),Z7206,(R u65 Z25 65)⟩,⟨Z574,Z4003,Z574,Z574⟩,⟨Z1382,Z5005,Z1382,Z1382⟩,⟨Z2151,Z6131,Z2151,Z2151⟩⟩,⟨⟨Z182,(R u64 (R u60 Z3283 60) 64),(R (R Z7428 u80 80) u88 88),Z182⟩,⟨Z778,Z4236,Z778,Z778⟩,⟨(R u93 Z1486 93),Z5224,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2253,Z6406,Z2253,Z2253⟩⟩,⟨⟨(R u103 Z333 103),Z3496,Z7536,(R u103 Z333 103)⟩,⟨(R u20 Z1001 20),Z4595,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1723,Z5510,Z1723,Z1723⟩,⟨Z2382,Z6770,Z2382,Z2382⟩⟩,⟨⟨Z489,Z3707,Z489,Z489⟩,⟨(R Z1195 u88 88),Z4838,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1869 u104 104),(R Z5737 u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2577 49),Z6969,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u60 Z3000 60),Z7250,(R u1 Z42 1)⟩,⟨Z595,Z4062,Z595,Z595⟩,⟨Z1410,Z5058,Z1410,Z1410⟩,⟨Z2180,Z6210,Z2180,Z2180⟩⟩,⟨⟨(R u65 Z233 65),Z3351,(R Z7454 u80 80),(R u65 Z233 65)⟩,⟨Z794,Z4370,Z794,Z794⟩,⟨(R u93 Z1528 93),Z5263,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2277,(R Z6478 u88 88),Z2277,Z2277⟩⟩,⟨⟨Z358,Z3540,(R Z7567 u88 88),Z358⟩,⟨(R u93 Z1076 93),Z4676,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R Z5571 u127 127),Z1763,Z1763⟩,⟨(R u64 Z2452 64),Z6807,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z509,Z3737,Z509,Z509⟩,⟨(R Z1225 u56 56),Z4871,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1945,(R Z5810 u127 127),Z1945,Z1945⟩,⟨(R u113 Z2617 113),(R (R Z7070 u80 80) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u60 Z3055 60),Z7313,(R u1 Z89 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4123,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 Z1426 60),Z5110,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2210,(R (R Z6302 u80 80) u88 88),Z2210,Z2210⟩⟩,⟨⟨Z277,Z3394,(R Z7493 u104 104),Z277⟩,⟨Z908,(R Z4468 u127 127),Z908,Z908⟩,⟨(R u29 Z1566 29),Z5420,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2306 45),(R Z6538 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z374,Z3593,(R (R Z7665 u88 88) u104 104),Z374⟩,⟨Z1118,Z4751,Z1118,Z1118⟩,⟨Z1820,Z5620,Z1820,Z1820⟩,⟨(R u113 Z2506 113),(R Z6857 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z536,Z3817,Z536,Z536⟩,⟨Z1323,(R Z4920 u127 127),Z1323,Z1323⟩,⟨(R u103 Z2015 103),(R Z5998 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7107 u88 88),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 (R u60 Z3071 60) 64),(R Z7404 u80 80),(R u65 Z127 65)⟩,⟨(R Z721 u80 80),(R Z4188 u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5152,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2237,Z6350,Z2237,Z2237⟩⟩,⟨⟨Z298,Z3452,Z7512,Z298⟩,⟨(R Z983 u84 84),Z4520,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1627,(R Z5463 u127 127),Z1627,Z1627⟩,⟨(R u45 Z2330 45),(R Z6622 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3644,Z7761,(R u65 Z441 65)⟩,⟨Z1152,Z4779,Z1152,Z1152⟩,⟨Z1836,Z5688,Z1836,Z1836⟩,⟨(R u49 Z2528 49),(R Z6936 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z558,Z3880,Z558,Z558⟩,⟨Z1349,Z4974,Z1349,Z1349⟩,⟨(R (R Z2053 u39 39) u56 56),Z6062,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7181,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2820 120),(R Z7191 u80 80),(R u1 Z5 1)⟩,⟨Z563,Z3885,Z563,Z563⟩,⟨Z1356,Z4982,Z1356,Z1356⟩,⟨(R u45 Z2084 45),Z6075,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨Z146,(R u126 Z3201 126),(R (R Z7411 u80 80) u88 88),Z146⟩,⟨Z742,Z4210,Z742,Z742⟩,⟨(R u29 Z1472 29),Z5172,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2242,Z6358,Z2242,Z2242⟩⟩,⟨⟨Z314,Z3460,Z7517,Z314⟩,⟨(R u20 Z990 20),Z4536,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5472 u127 127),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u45 Z2338 45),Z6654,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z466,Z3660,(R Z7797 u104 104),Z466⟩,⟨Z1167,Z4804,Z1167,Z1167⟩,⟨Z1848,Z5708,Z1848,Z1848⟩,⟨(R u113 Z2550 113),(R Z6944 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2946,(R Z7215 u88 88),(R u65 Z30 65)⟩,⟨Z582,Z4025,Z582,Z582⟩,⟨Z1391,Z5015,Z1391,Z1391⟩,⟨Z2158,(R Z6174 u80 80),Z2158,Z2158⟩⟩,⟨⟨(R Z191 u84 84),Z3321,(R (R Z7436 u80 80) u104 104),(R Z191 u84 84)⟩,⟨Z783,Z4318,Z783,Z783⟩,⟨(R u93 Z1493 93),Z5237,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2258 60),Z6426,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u103 Z341 103),Z3506,(R Z7542 u104 104),(R u103 Z341 103)⟩,⟨(R u20 Z1006 20),(R Z4618 u127 127),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1735,Z5527,Z1735,Z1735⟩,⟨(R u45 Z2395 45),(R Z6784 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z497,Z3715,Z497,Z497⟩,⟨Z1200,Z4850,Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z5756,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),(R Z6976 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3018,(R Z7293 u80 80),(R u65 Z63 65)⟩,⟨Z606,Z4083,Z606,Z606⟩,⟨(R u20 Z1415 20),Z5067,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2185,Z6238,Z2185,Z2185⟩⟩,⟨⟨Z256,Z3366,(R (R Z7466 u80 80) u104 104),Z256⟩,⟨Z799,Z4403,Z799,Z799⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5272,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2289 u124 124),(R Z6503 u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z363,Z3566,(R Z7576 u88 88),Z363⟩,⟨Z1095,Z4733,Z1095,Z1095⟩,⟨Z1789,Z5589,Z1789,Z1789⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6822 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z515,Z3758,Z515,Z515⟩,⟨Z1278,Z4889,Z1278,Z1278⟩,⟨Z1950,Z5954,Z1950,Z1950⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7083 u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u60 Z3060 60),(R Z7332 u88 88),(R u1 Z100 1)⟩,⟨Z682,Z4146,Z682,Z682⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5127,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2219,(R Z6311 u80 80),Z2219,Z2219⟩⟩,⟨⟨Z286,Z3422,Z7499,Z286⟩,⟨(R Z931 u84 84),Z4486,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1581 93),Z5432,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2314 109),Z6554,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3615,(R Z7710 u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1128,Z4761,Z1128,Z1128⟩,⟨Z1825,(R Z5642 u127 127),Z1825,Z1825⟩,⟨(R u113 Z2512 113),Z6887,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z544,Z3824,Z544,Z544⟩,⟨Z1331,Z4928,Z1331,Z1331⟩,⟨(R (R u103 Z2025 103) u104 104),Z6022,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u120 Z2772 120),Z7125,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z7195 u80 80),(R u1 Z18 1)⟩,⟨Z567,Z3980,Z567,Z567⟩,⟨Z1360,(R Z4990 u127 127),Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z6090,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨(R u20 Z161 20),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7417 u80 80),(R u20 Z161 20)⟩,⟨Z748,Z4215,Z748,Z748⟩,⟨(R u29 Z1477 29),(R Z5182 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2246,(R Z6370 u104 104),Z2246,Z2246⟩⟩,⟨⟨(R Z323 u39 39),Z3465,Z7524,(R Z323 u39 39)⟩,⟨(R u20 Z994 20),(R Z4552 u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5480 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2359 109),(R Z6719 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z476,Z3675,Z7844,Z476⟩,⟨Z1174,Z4815,Z1174,Z1174⟩,⟨Z1858,(R Z5716 u127 127),Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6949,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z2978 126),(R Z7227 u88 88),Z35⟩,⟨Z587,(R Z4045 u127 127),Z587,Z587⟩,⟨Z1395,(R Z5028 u127 127),Z1395,Z1395⟩,⟨Z2162,(R Z6186 u88 88),Z2162,Z2162⟩⟩,⟨⟨(R u1 Z195 1),Z3327,(R Z7442 u80 80),(R u1 Z195 1)⟩,⟨Z787,Z4336,Z787,Z787⟩,⟨(R u29 Z1501 29),Z5248,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2262 60),(R Z6450 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3515,Z7547,(R u103 Z345 103)⟩,⟨(R u20 Z1011 20),Z4655,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1751,(R Z5541 u127 127),Z1751,Z1751⟩,⟨(R u109 Z2412 109),(R Z6791 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z501,Z3722,Z501,Z501⟩,⟨(R u20 Z1206 20),Z4859,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z7025,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3046 u124 124) u127 127),(R Z7305 u80 80),(R u65 Z67 65)⟩,⟨(R Z613 u80 80),Z4100,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1419,Z5090,Z1419,Z1419⟩,⟨Z2189,Z6255,Z2189,Z2189⟩⟩,⟨⟨Z267,Z3382,(R Z7481 u80 80),Z267⟩,⟨(R u49 (R u1 Z850 1) 49),Z4432,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,(R Z5284 u127 127),Z1553,Z1553⟩,⟨(R Z2293 u124 124),Z6514,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z367,Z3572,Z7614,Z367⟩,⟨Z1101,Z4740,Z1101,Z1101⟩,⟨Z1799,Z5601,Z1799,Z1799⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),Z6832,(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z520,Z3767,Z520,Z520⟩,⟨(R u93 Z1292 93),Z4906,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z5974,Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R Z7087 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 (R u60 Z3064 60) 64),Z7390,(R u1 Z104 1)⟩,⟨Z695,Z4152,Z695,Z695⟩,⟨Z1442,(R Z5137 u127 127),Z1442,Z1442⟩,⟨Z2224,(R (R Z6318 u80 80) u104 104),Z2224,Z2224⟩⟩,⟨⟨Z290,Z3430,(R (R Z7504 u88 88) u104 104),Z290⟩,⟨Z936,Z4495,Z936,Z936⟩,⟨(R u93 Z1593 93),Z5438,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2319 109),Z6578,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3632,Z7734,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1140,Z4770,Z1140,Z1140⟩,⟨Z1829,(R Z5662 u127 127),Z1829,Z1829⟩,⟨(R u113 Z2516 113),Z6906,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z548,Z3856,Z548,Z548⟩,⟨Z1336,Z4957,Z1336,Z1336⟩,⟨(R u103 Z2029 103),(R Z6042 u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2776 120),Z7154,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z7203 u88 88),(R u65 Z22 65)⟩,⟨Z571,Z3991,Z571,Z571⟩,⟨Z1374,(R Z5001 u127 127),Z1374,Z1374⟩,⟨Z2133,Z6114,Z2133,Z2133⟩⟩,⟨⟨Z176,(R u64 (R u60 Z3270 60) 64),(R (R Z7425 u80 80) u88 88),Z176⟩,⟨(R Z773 u80 80),Z4227,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1483 29),Z5216,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2250 60),Z6386,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u103 Z330 103),Z3472,Z7533,(R u103 Z330 103)⟩,⟨(R u20 Z998 20),Z4571,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5494,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6740 u104 104),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z485,Z3691,Z485,Z485⟩,⟨Z1191,Z4828,Z1191,Z1191⟩,⟨(R Z1865 u104 104),(R Z5724 u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2558 113),Z6953,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 Z2991 126),Z7241,(R u1 Z39 1)⟩,⟨Z591,Z4052,Z591,Z591⟩,⟨Z1406,Z5042,Z1406,Z1406⟩,⟨Z2177,Z6198,Z2177,Z2177⟩⟩,⟨⟨(R u65 Z226 65),Z3337,(R Z7448 u80 80),(R u65 Z226 65)⟩,⟨Z791,(R Z4366 u127 127),Z791,Z791⟩,⟨(R u29 Z1506 29),Z5258,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2272,(R Z6466 u88 88),Z2272,Z2272⟩⟩,⟨⟨Z355,Z3531,Z7555,Z355⟩,⟨(R u29 Z1044 29),(R Z4672 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5554,Z1760,Z1760⟩,⟨Z2435,Z6799,Z2435,Z2435⟩⟩,⟨⟨Z506,Z3729,Z506,Z506⟩,⟨(R u20 Z1213 20),(R Z4867 u127 127),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1937,(R Z5801 u127 127),Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z7054,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3050 u124 124) u127 127),Z7310,(R u65 Z71 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4118 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1423 60),(R Z5101 u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2204,Z6286,Z2204,Z2204⟩⟩,⟨⟨Z273,Z3388,Z7490,Z273⟩,⟨(R u113 (R u65 Z876 65) 113),Z4452,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5298,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2300 45),Z6533,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z371,Z3578,(R Z7636 u88 88),Z371⟩,⟨Z1114,Z4745,Z1114,Z1114⟩,⟨Z1815,Z5612,Z1815,Z1815⟩,⟨(R u49 Z2498 49),Z6842,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z531,Z3811,Z531,Z531⟩,⟨Z1315,Z4911,Z1315,Z1315⟩,⟨(R Z1974 u104 104),Z5989,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2734,Z7093,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u60 Z3068 60),(R Z7401 u80 80),(R u65 Z118 65)⟩,⟨(R Z718 u80 80),Z4171,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5143,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2234,(R Z6326 u80 80),Z2234,Z2234⟩⟩,⟨⟨Z295,Z3437,(R Z7508 u88 88),Z295⟩,⟨Z980,Z4514,Z980,Z980⟩,⟨(R u64 Z1624 64),Z5449,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2326 109),(R Z6610 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z420 1),Z3639,(R Z7742 u104 104),(R u1 Z420 1)⟩,⟨(R Z1145 u88 88),Z4774,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1833,Z5674,Z1833,Z1833⟩,⟨Z2522,(R Z6933 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,⟨Z1345,Z4966,Z1345,Z1345⟩,⟨Z2048,(R Z6054 u88 88),Z2048,Z2048⟩,⟨Z2802,Z7174,Z2802,Z2802⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u113 Z2927 113),(R Z7207 u104 104),(R u65 Z26 65)⟩,⟨Z576,Z4007,Z576,Z576⟩,⟨Z1383,Z5006,Z1383,Z1383⟩,⟨Z2152,(R Z6138 u104 104),Z2152,Z2152⟩⟩,⟨⟨Z185,Z3317,(R (R Z7429 u80 80) u88 88),Z185⟩,⟨Z779,(R Z4250 u127 127),Z779,Z779⟩,⟨(R u93 Z1487 93),Z5230,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2254 60),Z6410,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z334,Z3500,Z7537,Z334⟩,⟨(R u20 Z1002 20),Z4596,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1729,Z5516,Z1729,Z1729⟩,⟨(R u45 Z2383 45),(R Z6779 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z491,Z3708,Z491,Z491⟩,⟨(R Z1196 u88 88),Z4840,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1870 u104 104),Z5738,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2578 49),(R Z6971 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u60 Z3005 60),(R Z7265 u104 104),(R u1 Z43 1)⟩,⟨Z599,Z4066,Z599,Z599⟩,⟨Z1411,Z5062,Z1411,Z1411⟩,⟨Z2181,Z6214,Z2181,Z2181⟩⟩,⟨⟨(R u65 Z239 65),Z3352,(R Z7459 u80 80),(R u65 Z239 65)⟩,⟨Z795,Z4374,Z795,Z795⟩,⟨(R u93 Z1529 93),(R Z5267 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2279,(R Z6482 u88 88),Z2279,Z2279⟩⟩,⟨⟨Z359,Z3550,(R Z7568 u88 88),Z359⟩,⟨(R u93 Z1077 93),(R Z4691 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨Z2453,Z6811,Z2453,Z2453⟩⟩,⟨⟨Z510,Z3738,Z510,Z510⟩,⟨Z1254,(R Z4875 u127 127),Z1254,Z1254⟩,⟨Z1946,Z5838,Z1946,Z1946⟩,⟨Z2628,(R Z7071 u80 80),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u60 Z3056 60),Z7314,(R u1 Z90 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4124,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1427 20),(R Z5114 u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2211,(R Z6306 u80 80),Z2211,Z2211⟩⟩,⟨⟨Z281,Z3395,Z7494,Z281⟩,⟨Z926,Z4471,Z926,Z926⟩,⟨(R u29 Z1567 29),Z5422,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2307 45),Z6541,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z375,Z3594,(R Z7669 u88 88),Z375⟩,⟨Z1119,Z4753,Z1119,Z1119⟩,⟨Z1821,(R Z5624 u127 127),Z1821,Z1821⟩,⟨(R u113 Z2507 113),(R Z6861 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z539,Z3818,Z539,Z539⟩,⟨Z1327,Z4922,Z1327,Z1327⟩,⟨(R u103 Z2016 103),Z6002,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z7111 u88 88),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u60 Z3072 60),(R Z7405 u80 80),(R u65 Z128 65)⟩,⟨Z722,Z4194,Z722,Z722⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5156 u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2238,Z6351,Z2238,Z2238⟩⟩,⟨⟨Z299,Z3454,Z7513,Z299⟩,⟨(R Z984 u84 84),Z4527,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5464,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2331 45),Z6630,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3645,(R Z7769 u104 104),(R u65 Z447 65)⟩,⟨Z1154,(R Z4783 u127 127),Z1154,Z1154⟩,⟨Z1837,(R Z5692 u127 127),Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R (R Z6938 u80 80) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z559,Z3881,Z559,Z559⟩,⟨Z1352,(R Z4978 u127 127),Z1352,Z1352⟩,⟨(R (R Z2054 u39 39) u56 56),Z6066,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R (R Z2812 u39 39) u56 56),Z7182,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u120 (R u103 Z2823 103) 120),(R Z7192 u80 80),(R u1 Z8 1)⟩,⟨Z564,Z3886,Z564,Z564⟩,⟨Z1357,Z4984,Z1357,Z1357⟩,⟨(R u45 Z2090 45),Z6078,(R u45 Z2090 45),(R u45 Z2090 45)⟩⟩,⟨⟨(R u20 Z158 20),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7412 u80 80),(R u20 Z158 20)⟩,⟨Z745,Z4211,Z745,Z745⟩,⟨(R u29 Z1473 29),Z5173,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2243,Z6359,Z2243,Z2243⟩⟩,⟨⟨Z317,Z3462,Z7520,Z317⟩,⟨(R u20 Z991 20),(R Z4549 u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5474,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u109 Z2356 109),Z6658,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z471,Z3671,(R Z7810 u104 104),Z471⟩,⟨Z1169,Z4807,Z1169,Z1169⟩,⟨Z1852,Z5710,Z1852,Z1852⟩,⟨(R u113 Z2551 113),Z6946,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 Z2950 60),Z7216,(R u65 Z31 65)⟩,⟨Z583,Z4030,Z583,Z583⟩,⟨Z1392,Z5016,Z1392,Z1392⟩,⟨Z2159,(R Z6175 u80 80),Z2159,Z2159⟩⟩,⟨⟨(R Z192 u84 84),Z3323,(R Z7437 u80 80),(R Z192 u84 84)⟩,⟨Z784,Z4322,Z784,Z784⟩,⟨(R u93 Z1494 93),Z5241,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2259 60),Z6430,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3508,(R Z7543 u104 104),(R u103 Z342 103)⟩,⟨(R u20 Z1007 20),(R Z4619 u127 127),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1736,(R Z5531 u127 127),Z1736,Z1736⟩,⟨(R u45 Z2398 45),(R (R Z6785 u80 80) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z498,Z3716,Z498,Z498⟩,⟨(R u20 Z1202 20),Z4853,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z1906 109),(R Z5760 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),(R Z6980 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3025,(R Z7296 u80 80),(R u65 Z64 65)⟩,⟨Z607,Z4088,Z607,Z607⟩,⟨Z1416,Z5068,Z1416,Z1416⟩,⟨Z2186,Z6242,Z2186,Z2186⟩⟩,⟨⟨Z261,Z3372,(R Z7468 u80 80),Z261⟩,⟨Z802,Z4404,Z802,Z802⟩,⟨(R u93 Z1534 93),(R Z5276 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2290,Z6506,Z2290,Z2290⟩⟩,⟨⟨Z364,Z3568,Z7586,Z364⟩,⟨Z1096,Z4734,Z1096,Z1096⟩,⟨(R Z1791 u39 39),Z5593,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6823 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z516,Z3759,Z516,Z516⟩,⟨(R u93 Z1281 93),(R Z4893 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z7084,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u60 Z3061 60),(R Z7336 u88 88),(R u1 Z101 1)⟩,⟨Z692,Z4147,Z692,Z692⟩,⟨(R u60 Z1432 60),Z5128,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2220,(R Z6313 u80 80),Z2220,Z2220⟩⟩,⟨⟨Z287,Z3424,(R Z7501 u88 88),Z287⟩,⟨(R Z932 u84 84),Z4490,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1582 93),Z5434,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2315 109),Z6558,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3616,Z7716,(R (R Z401 u80 80) u104 104)⟩,⟨Z1131,Z4763,Z1131,Z1131⟩,⟨Z1826,(R Z5646 u127 127),Z1826,Z1826⟩,⟨(R u113 Z2513 113),(R Z6902 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z545,Z3825,Z545,Z545⟩,⟨Z1332,Z4931,Z1332,Z1332⟩,⟨(R (R u103 Z2026 103) u104 104),Z6030,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u120 Z2773 120),Z7126,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7199 u80 80),(R u65 Z19 65)⟩,⟨Z568,Z3981,Z568,Z568⟩,⟨Z1368,Z4991,Z1368,Z1368⟩,⟨(R u109 Z2116 109),Z6094,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z163,(R u126 (R Z3209 u125 125) 126),(R Z7421 u80 80),Z163⟩,⟨Z750,Z4216,Z750,Z750⟩,⟨(R u29 Z1478 29),(R Z5186 u127 127),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2247,Z6374,Z2247,Z2247⟩⟩,⟨⟨(R Z325 u39 39),Z3467,Z7525,(R Z325 u39 39)⟩,⟨(R u20 Z995 20),Z4553,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5488,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2360 109),(R Z6723 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z478,Z3677,Z7846,Z478⟩,⟨Z1186,Z4820,Z1186,Z1186⟩,⟨Z1859,Z5718,Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6950,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z2979 126),(R Z7233 u88 88),(R u1 Z36 1)⟩,⟨Z588,(R Z4047 u127 127),Z588,Z588⟩,⟨Z1396,Z5036,Z1396,Z1396⟩,⟨Z2170,Z6190,Z2170,Z2170⟩⟩,⟨⟨(R u1 Z207 1),Z3328,(R Z7444 u80 80),(R u1 Z207 1)⟩,⟨Z788,Z4350,Z788,Z788⟩,⟨(R u29 Z1502 29),Z5252,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2264,(R Z6454 u88 88),Z2264,Z2264⟩⟩,⟨⟨(R u103 Z346 103),Z3527,Z7548,(R u103 Z346 103)⟩,⟨(R u20 Z1013 20),Z4656,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1753,Z5545,Z1753,Z1753⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6794 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z502,Z3724,Z502,Z502⟩,⟨(R u20 Z1207 20),Z4861,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1925,(R Z5778 u127 127),Z1925,Z1925⟩,⟨(R u113 Z2605 113),Z7029,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3047 u124 124) u127 127),Z7307,(R u65 Z68 65)⟩,⟨(R Z614 u80 80),Z4102,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1420 60),Z5093,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2197,(R Z6262 u104 104),Z2197,Z2197⟩⟩,⟨⟨Z268,Z3384,(R Z7484 u80 80),Z268⟩,⟨(R u113 (R u65 Z866 65) 113),Z4443,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z5292,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2294 u124 124),Z6518,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z368,Z3574,Z7616,Z368⟩,⟨Z1107,Z4741,Z1107,Z1107⟩,⟨Z1800,Z5603,Z1800,Z1800⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6839,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z522,Z3773,Z522,Z522⟩,⟨(R u93 Z1293 93),Z4907,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1971 u104 104),Z5978,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2719 113),Z7088,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R u60 Z3065 60) 64),(R Z7398 u80 80),(R u65 Z115 65)⟩,⟨Z696,Z4156,Z696,Z696⟩,⟨Z1445,Z5138,Z1445,Z1445⟩,⟨Z2225,(R Z6321 u80 80),Z2225,Z2225⟩⟩,⟨⟨Z291,Z3432,(R Z7505 u88 88),Z291⟩,⟨(R u20 Z941 20),Z4496,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1604 u127 127),(R Z5442 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2321 109),Z6582,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3633,Z7735,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R Z1142 u88 88),Z4771,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1830,Z5666,Z1830,Z1830⟩,⟨(R u113 Z2518 113),Z6918,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z550,Z3858,Z550,Z550⟩,⟨Z1342,Z4960,Z1342,Z1342⟩,⟨Z2041,(R Z6043 u80 80),Z2041,Z2041⟩,⟨(R u126 Z2778 126),Z7155,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),Z7204,(R u65 Z23 65)⟩,⟨Z572,Z3995,Z572,Z572⟩,⟨Z1380,Z5002,Z1380,Z1380⟩,⟨Z2136,(R Z6122 u88 88),Z2136,Z2136⟩⟩,⟨⟨Z178,(R u64 (R u60 Z3271 60) 64),(R (R (R Z7426 u80 80) u88 88) u104 104),Z178⟩,⟨(R Z774 u80 80),Z4234,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1484 93),Z5217,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2251,Z6394,Z2251,Z2251⟩⟩,⟨⟨Z331,Z3488,Z7534,Z331⟩,⟨(R u20 Z999 20),Z4572,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5498 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2364 109),Z6746,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z486,Z3696,Z486,Z486⟩,⟨Z1192,Z4833,Z1192,Z1192⟩,⟨(R Z1866 u104 104),Z5732,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2575,Z6957,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2996 u124 124),Z7243,(R u1 Z40 1)⟩,⟨Z593,Z4054,Z593,Z593⟩,⟨Z1407,(R Z5046 u127 127),Z1407,Z1407⟩,⟨Z2178,(R Z6202 u104 104),Z2178,Z2178⟩⟩,⟨⟨(R u65 Z227 65),Z3339,(R Z7450 u80 80),(R u65 Z227 65)⟩,⟨Z792,(R Z4367 u127 127),Z792,Z792⟩,⟨(R u29 Z1508 29),Z5259,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2273,(R Z6470 u88 88),Z2273,Z2273⟩⟩,⟨⟨Z356,Z3533,Z7559,Z356⟩,⟨(R u29 Z1057 29),Z4674,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1761,(R Z5558 u127 127),Z1761,Z1761⟩,⟨(R u64 Z2443 64),Z6804,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z507,Z3733,Z507,Z507⟩,⟨Z1215,Z4869,Z1215,Z1215⟩,⟨Z1940,Z5802,Z1940,Z1940⟩,⟨(R u113 Z2615 113),Z7066,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨Z87,(R u64 (R u60 Z3053 60) 64),Z7311,Z87⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4119 u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1424 20),Z5104,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2207,(R Z6294 u80 80),Z2207,Z2207⟩⟩,⟨⟨Z275,Z3390,Z7491,Z275⟩,⟨Z883,(R Z4466 u127 127),Z883,Z883⟩,⟨(R u29 Z1564 29),(R Z5302 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2302 45),Z6534,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z372,Z3589,(R Z7638 u88 88),Z372⟩,⟨Z1116,Z4746,Z1116,Z1116⟩,⟨Z1818,(R Z5616 u127 127),Z1818,Z1818⟩,⟨(R u49 Z2499 49),(R Z6848 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z533,Z3813,Z533,Z533⟩,⟨Z1316,Z4912,Z1316,Z1316⟩,⟨Z1975,Z5990,Z1975,Z1975⟩,⟨(R (R Z2755 u56 56) u62 62),Z7100,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 (R u60 Z3069 60) 64),(R Z7402 u80 80),(R u65 Z125 65)⟩,⟨(R Z719 u80 80),Z4172,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1462 u124 124),(R Z5147 u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2235,(R Z6334 u80 80),Z2235,Z2235⟩⟩,⟨⟨Z296,Z3439,(R Z7509 u88 88),Z296⟩,⟨Z981,Z4516,Z981,Z981⟩,⟨(R u64 Z1625 64),(R Z5453 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6614 u104 104),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,Z7748,(R u65 Z434 65)⟩,⟨(R Z1147 u88 88),Z4775,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1834,Z5675,Z1834,Z1834⟩,⟨(R u49 Z2524 49),(R (R Z6934 u80 80) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,⟨Z1347,Z4968,Z1347,Z1347⟩,⟨(R (R Z2051 u39 39) u56 56),Z6058,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2805,Z7175,Z2805,Z2805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u113 Z2928 113),Z7208,(R u65 Z27 65)⟩,⟨Z578,Z4008,Z578,Z578⟩,⟨Z1384,Z5007,Z1384,Z1384⟩,⟨Z2153,Z6146,Z2153,Z2153⟩⟩,⟨⟨(R Z188 u84 84),Z3318,(R (R Z7432 u80 80) u88 88),(R Z188 u84 84)⟩,⟨Z780,(R Z4251 u127 127),Z780,Z780⟩,⟨(R u93 Z1489 93),(R Z5234 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2255,Z6414,Z2255,Z2255⟩⟩,⟨⟨(R u103 Z335 103),Z3501,(R Z7539 u104 104),(R u103 Z335 103)⟩,⟨(R u20 Z1003 20),Z4603,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1730,(R Z5520 u127 127),Z1730,Z1730⟩,⟨(R u45 Z2385 45),(R Z6780 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z492,Z3710,Z492,Z492⟩,⟨(R Z1197 u88 88),Z4844,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1871,(R Z5742 u127 127),Z1871,Z1871⟩,⟨(R u49 Z2579 49),(R Z6973 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 Z3006 60),Z7273,(R u1 Z44 1)⟩,⟨Z600,Z4070,Z600,Z600⟩,⟨Z1412,Z5063,Z1412,Z1412⟩,⟨Z2182,Z6218,Z2182,Z2182⟩⟩,⟨⟨Z244,Z3353,(R (R Z7461 u80 80) u104 104),Z244⟩,⟨Z796,Z4384,Z796,Z796⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5268,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2281,(R Z6486 u88 88),Z2281,Z2281⟩⟩,⟨⟨Z360,Z3560,(R Z7571 u88 88),Z360⟩,⟨(R u93 Z1082 93),(R Z4706 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1786 u39 39),(R Z5576 u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u64 Z2454 64),Z6816,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z511,Z3739,Z511,Z511⟩,⟨(R u29 Z1255 29),Z4883,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,(R Z5842 u127 127),Z1947,Z1947⟩,⟨(R u60 (R u20 Z2643 20) 60),(R (R Z7074 u80 80) u104 104),(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 (R u60 Z3057 60) 64),Z7318,(R u1 Z91 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4138,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5117,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2212,(R Z6307 u80 80),Z2212,Z2212⟩⟩,⟨⟨Z282,Z3397,Z7495,Z282⟩,⟨Z927,Z4474,Z927,Z927⟩,⟨(R u29 Z1568 29),Z5425,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2308 45),Z6542,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z377,Z3595,(R Z7671 u88 88),Z377⟩,⟨Z1120,Z4754,Z1120,Z1120⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨(R u113 Z2508 113),Z6863,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z541,Z3820,Z541,Z541⟩,⟨Z1328,Z4923,Z1328,Z1328⟩,⟨(R u103 Z2021 103),Z6006,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2763 120),(R Z7120 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u60 Z3076 60),(R Z7407 u80 80),(R u65 Z129 65)⟩,⟨Z724,Z4198,Z724,Z724⟩,⟨(R u29 Z1469 29),Z5158,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2239,(R Z6353 u88 88),Z2239,Z2239⟩⟩,⟨⟨Z300,Z3455,(R Z7514 u104 104),Z300⟩,⟨(R Z985 u84 84),Z4533,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5466,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2333 45),Z6634,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z455,Z3647,(R Z7770 u104 104),Z455⟩,⟨Z1155,Z4799,Z1155,Z1155⟩,⟨Z1843,Z5693,Z1843,Z1843⟩,⟨(R u49 Z2530 49),(R Z6939 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z560,Z3882,Z560,Z560⟩,⟨Z1353,Z4979,Z1353,Z1353⟩,⟨(R (R Z2055 u39 39) u56 56),Z6067,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7188 u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36040 ok36040)
