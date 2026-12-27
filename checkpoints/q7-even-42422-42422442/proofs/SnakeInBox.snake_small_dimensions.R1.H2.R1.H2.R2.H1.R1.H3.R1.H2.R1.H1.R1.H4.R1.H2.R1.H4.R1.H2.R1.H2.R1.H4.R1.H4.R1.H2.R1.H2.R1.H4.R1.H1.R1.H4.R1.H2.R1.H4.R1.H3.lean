import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s37340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 112156629106755) (lf 57728185999397) (lf 57728185999397)) (node (lf 680003) (lf 810742495758942252) (lf 680003) (lf 680003)) (node (lf 139104396091565) (lf 1130511268676403222) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9195012228) (lf 107212853280796) (lf 9195012228) (lf 9195012228)) (node (lf 1071952929991475342) (lf 9297933718055750565916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978771065159878) (lf 95663283568686) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577880275) (lf 1130533262801600592) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147990677) (lf 107213658783784) (lf 12147990677) (lf 12147990677)) (node (lf 1499191) (lf 774706002158518302) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 9371864823832450269238) (lf 6241755165) (lf 6241755165)) (node (lf 68727329366109) (lf 1153029265873731592) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 319523) (lf 918833290969448500) (lf 319523) (lf 319523)) (node (lf 1564851) (lf 6641611585233067819048) (lf 1564851) (lf 1564851)) (node (lf 7449944167) (lf 138004279394331) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 1153052356557783062) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 828755251310133384) (lf 139651063988310) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736550504384708614) (lf 864785692227010604) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13503521126143666995246) (lf 1130533259848810532) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 42334217805837) (lf 1144021518205829148) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583670313) (lf 810733701276532764) (lf 7583670313) (lf 7583670313)) (node (lf 16174948557) (lf 9298239972726016966702) (lf 16174948557) (lf 16174948557)) (node (lf 16443547829) (lf 140754334613612) (lf 16443547829) (lf 16443547829))) (node (node (lf 819742003734659206) (lf 864785690750451747) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669491) (lf 9371729702649489375262) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826975) (lf 918839883542921280) (lf 1826975) (lf 1826975)) (node (lf 14093884496544902529118) (lf 9002677717688710758412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 99517145063557) (lf 107214598111286) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074909) (lf 9297969753449839362088) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 1130533257969762312) (lf 16040911015) (lf 16040911015)) (node (lf 3326247) (lf 7674674288259443916838) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1144046255204073539) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 1135001672419557420) (lf 5167996939) (lf 5167996939)) (node (lf 9372026984762366017710) (lf 1130511270958104632) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3154370575) (lf 918841536971112478) (lf 3154370575) (lf 3154370575)) (node (lf 16308920467) (lf 1134992876326420508) (lf 16308920467) (lf 16308920467)) (node (lf 16443285653) (lf 98962489540660) (lf 16443285653) (lf 16443285653)) (node (lf 17114783975) (lf 5534662808028219293704) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269899) (lf 1135014320024813612) (lf 1269899) (lf 1269899)) (node (lf 9076653868811560468630) (lf 7527136360068471586846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925351) (lf 1080976068271767624) (lf 1925351) (lf 1925351)) (node (lf 141304358904001) (lf 7305586271203111387150) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 88859811084653856798556166) (lf 107215269199936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592311) (lf 9371810772940340330536) (lf 4362592311) (lf 4362592311)) (node (lf 16175145189) (lf 1130537656284774412) (lf 16175145189) (lf 16175145189)) (node (lf 3522875) (lf 1153049060304551992) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134560903) (lf 734173611149213724) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 6641584557038233780252) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 9371756733043346669614) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419363561) (lf 1130533261996294212) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 663561) (lf 878296496611885096) (lf 663561) (lf 663561)) (node (lf 93091568025196665124454420) (lf 9372080982320913285148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810635) (lf 9372080995515052818484) (lf 1810635) (lf 1810635)) (node (lf 17248985273) (lf 6789140484234552836104) (lf 17248985273) (lf 17248985273))) (node (node (lf 10551960982613777399822) (lf 107214061436974) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288703145) (lf 1144001175227121694) (lf 106115288703145) (lf 106115288703145)) (node (lf 7315693605) (lf 1144026463994642508) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 8560117993903508357140) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707295297670) (lf 1135014321366990912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 1134999473396383784) (lf 17114325175) (lf 17114325175)) (node (lf 62129722466349) (lf 1130485979774369812) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293511) (lf 9076734941847163109446) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 1135019267223158860) (lf 7046766601) (lf 7046766601)) (node (lf 1728707) (lf 8855247897879028072492) (lf 1728707) (lf 1728707)) (node (lf 130307497500845) (lf 1130533258909286422) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11275411588) (lf 107212853395484) (lf 11275411588) (lf 11275411588)) (node (lf 3154485289) (lf 7084333436405832597532) (lf 3154485289) (lf 3154485289)) (node (lf 1071978771065127054) (lf 918829987267182638) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 68727329415221) (lf 140751448268880) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3691241495) (lf 1134999476013858856) (lf 3691241495) (lf 3691241495)) (node (lf 65424767508503) (lf 8855211861385427648542) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810589) (lf 1144014369366655030) (lf 1810589) (lf 1810589)) (node (lf 14020088513050675216444) (lf 8560226073697495678984) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 98962489499700) (lf 1368227) (lf 1368227)) (node (lf 1466539) (lf 783718699910938664) (lf 1466539) (lf 1466539)) (node (lf 7986864231) (lf 1130485978969063432) (lf 7986864231) (lf 7986864231)) (node (lf 3490079) (lf 7674674287159932289060) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468488) (lf 131954482479200) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259987013) (lf 9371810775139363586092) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735783) (lf 140754334023716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95118293049477) (lf 878296495940796446) (lf 95118293049477) (lf 95118293049477)) (node (lf 532521) (lf 7527091322972686172188) (lf 532521) (lf 532521)) (node (lf 1728659) (lf 7527091336166825705524) (lf 1728659) (lf 1728659)) (node (lf 16980549813) (lf 1130538762775740532) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825377289) (lf 107213927022636) (lf 3825377289) (lf 3825377289)) (node (lf 135802102669463) (lf 810734800788160542) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556818524) (lf 105559559422016) (lf 193520556818524) (lf 193520556818524)) (node (lf 115457101795695841518534718) (lf 1153022669072302092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905692565637) (lf 100062001020963) (lf 125905692565637) (lf 125905692565637)) (node (lf 8389107741) (lf 7527091329569755938856) (lf 8389107741) (lf 8389107741)) (node (lf 9076870068535266164902) (lf 140754333794312) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375413) (lf 7674737338654227218470) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 1144052856904466556) (lf 7315234853) (lf 7315234853)) (node (lf 1663115) (lf 1144008871808598060) (lf 1663115) (lf 1663115)) (node (lf 7584211053) (lf 1130533261190987832) (lf 7584211053) (lf 7584211053))) (node (node (lf 96217938911367) (lf 107212987695134) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864371) (lf 8855355975473992138780) (lf 64325255864371) (lf 64325255864371)) (node (lf 12617996332616565440534) (lf 8855355988668131672116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310323383) (lf 6124985639985762959368) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164998020038606868) (lf 810743601377476654) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3825655861) (lf 9298023791147809767454) (lf 3825655861) (lf 3825655861)) (node (lf 1990891) (lf 131948912312392) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 7674593210272011567118) (lf 17248952513) (lf 17248952513))) (node (node (lf 96218610196615) (lf 105558888153123) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309039) (lf 1080956277062434856) (lf 4228309039) (lf 4228309039)) (node (lf 1080992019110461608) (lf 1130494775464869902) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440961) (lf 8560181070686570725444) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 878294296783290396) (lf 11208351879) (lf 11208351879)) (node (lf 7449468971) (lf 756690505076899868) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 819750795464851502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057856721) (lf 140754334285892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 878300894658461736) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 6715371534432717832222) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827019) (lf 864791190456238134) (lf 1827019) (lf 1827019)) (node (lf 17248886969) (lf 6789149491433807593480) (lf 17248886969) (lf 17248886969))) (node (node (lf 12819095695) (lf 1135014320159031342) (lf 12819095695) (lf 12819095695)) (node (lf 516157) (lf 9298239963929923944478) (lf 516157) (lf 516157)) (node (lf 15906709733) (lf 131948912312406) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 1153030366190682132) (lf 3408145) (lf 3408145))) (node (node (lf 22542605918217) (lf 112163272884296) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 9372080988917983051816) (lf 1581121) (lf 1581121)) (node (lf 110016824881924623630630956) (lf 1130504671472320532) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457357) (lf 8781695128555888640080) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 6443155523) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940559313576148996) (lf 7527091331768779194412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8855504637150434525356) (lf 140747554906134) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476787339) (lf 1080949679992365084) (lf 11476787339) (lf 11476787339)) (node (lf 4362461225) (lf 8855220867485170778140) (lf 4362461225) (lf 4362461225)) (node (lf 5436448841) (lf 9371864819434403758126) (lf 5436448841) (lf 5436448841)) (node (lf 16980549875) (lf 1130537662458789992) (lf 16980549875) (lf 16980549875))) (node (node (lf 47832447049751) (lf 1144021519011135528) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 6715398556030482104350) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 9298239977124063477814) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 9076861008551869251592) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 29140078370853) (lf 1135006070465912884) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056347) (lf 9371729708147047514152) (lf 2056347) (lf 2056347)) (node (lf 7986798631) (lf 882790748243132424) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 7674737337554715590692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3195253) (lf 2483134469) (lf 2483134469)) (node (lf 3154468875) (lf 139648916504672) (lf 3154468875) (lf 3154468875)) (node (lf 57729259986953) (lf 1144008871808401452) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735727) (lf 1130517866820010022) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 774704907278172292) (lf 819744752982736926) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 9297978754052024352796) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 9297978767246163886132) (lf 14161584277) (lf 14161584277)) (node (lf 65428660084791) (lf 5239505895649074839560) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 153935386165256) (lf 107213927137324) (lf 153935386165256) (lf 153935386165256)) (node (lf 105015642742935) (lf 7084369466302363254814) (lf 105015642742935) (lf 105015642742935)) (node (lf 843877) (lf 1080969471202164800) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 8707800028486463782924) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526037914533249156) (lf 1080971125167358006) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980123837) (lf 9297978760649094119464) (lf 16980123837) (lf 16980123837)) (node (lf 13282160193960349040680) (lf 828739305504964620) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359031) (lf 9076734924254977064998) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 6715326497336932417564) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 6715425586424339398702) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695761) (lf 140749836845083) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 783713206178758790) (lf 1080971123556745246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 1080949679992782876) (lf 31339638464533) (lf 31339638464533)) (node (lf 761939) (lf 1080962874132316212) (lf 761939) (lf 761939)) (node (lf 2023669) (lf 6051207670890045292552) (lf 2023669) (lf 2023669))) (node (node (lf 14832345237) (lf 864786790463569966) (lf 14832345237) (lf 14832345237)) (node (lf 3825639465) (lf 1134993975838048286) (lf 3825639465) (lf 3825639465)) (node (lf 8929278100447367282850) (lf 1144046255204073544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 1153035863346249742) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 105564055797824) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341871) (lf 8855355982071061905448) (lf 8523341871) (lf 8523341871)) (node (lf 9224444023324234301610) (lf 1130517865209397262) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 9002947964452679057476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 783715955829489692) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 9371702679952213475356) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 9371765740242601426990) (lf 16040730823) (lf 16040730823)) (node (lf 1153054011731837160) (lf 1130531063107223622) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1946329107) (lf 878307491728326696) (lf 1946329107) (lf 1946329107)) (node (lf 103915996881045) (lf 756691605259616286) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056403) (lf 100061330079798) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 7231952413996934955016) (lf 2056315) (lf 2056315))) (node (node (lf 12886196380) (lf 819754092724666420) (lf 12886196380) (lf 12886196380)) (node (lf 1007679) (lf 6715389554328785485864) (lf 1007679) (lf 1007679)) (node (lf 16443613413) (lf 1144046255204073558) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 7674593214670058078230) (lf 3424537) (lf 3424537))) (node (node (lf 7046766631) (lf 131954482479176) (lf 7046766631) (lf 7046766631)) (node (lf 12953559225) (lf 7527055302971760164908) (lf 12953559225) (lf 12953559225)) (node (lf 132507057873069) (lf 1130531059751780372) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473751) (lf 9076861048134287851600) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 131954482479190) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026932878448541828) (lf 9297978762848117375020) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 1130511269615927332) (lf 1957999) (lf 1957999))) (node (node (lf 1946263557) (lf 1134992876326379548) (lf 1946263557) (lf 1946263557)) (node (lf 7583834159) (lf 7084360458003596869660) (lf 7583834159) (lf 7583834159)) (node (lf 62128917192777) (lf 1144009971320143918) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980549861) (lf 1130534364192292972) (lf 16980549861) (lf 16980549861))) (node (node (lf 86871553228934) (lf 810742501865848876) (lf 86871553228934) (lf 86871553228934)) (node (lf 93696104703966975552176150) (lf 783713202352799774) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8523604055) (lf 105558888218688) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 6051198665889813790732) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414891845003001860) (lf 864791188308672547) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575917) (lf 7527082322370501181480) (lf 4362575917) (lf 4362575917)) (node (lf 15638257863) (lf 936833943771676680) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 9002947946860493013028) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3211639) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 1135039058432458864) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 9298077842039919706156) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718439) (lf 1130537658029604902) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046286980775231620) (lf 86866250981406) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 9371810766343270563868) (lf 12148170899) (lf 12148170899)) (node (lf 1613973) (lf 864790090944610356) (lf 1613973) (lf 1613973)) (node (lf 13798732086116386390070) (lf 7305541231908302716936) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 221195) (lf 107213927219244) (lf 221195) (lf 221195)) (node (lf 9076653869361651925158) (lf 819742000042917918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 9372026958916594040896) (lf 1925349) (lf 1925349)) (node (lf 141304359002353) (lf 6789068429939049660430) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 30239724199943) (lf 1144014371850010678) (lf 30239724199943) (lf 30239724199943)) (node (lf 12684992669) (lf 864783493203755048) (lf 12684992669) (lf 12684992669)) (node (lf 13282160193960214593576) (lf 1130517865075179532) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359035) (lf 7305793459875714990136) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617434119) (lf 3506559) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674276) (lf 9297870667660967264284) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 810743596210094126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992464) (lf 936856485035114564) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 663567) (lf 1144003926154002462) (lf 663567) (lf 663567)) (node (lf 93089501971846011145191444) (lf 1134992876326617116) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 680011) (lf 1135006070466150452) (lf 680011) (lf 680011)) (node (lf 2023657) (lf 7674521149379438624776) (lf 2023657) (lf 2023657))) (node (node (lf 1302559) (lf 95663283527726) (lf 1302559) (lf 1302559)) (node (lf 12416639157) (lf 9371864810638310735902) (lf 12416639157) (lf 12416639157)) (node (lf 7047258181) (lf 1135019264605601868) (lf 7047258181) (lf 7047258181)) (node (lf 3416479) (lf 7674584206371291693076) (lf 3416479) (lf 3416479))) (node (node (lf 6715398561535624495238) (lf 1080969471201927232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575583) (lf 1080956277062549544) (lf 12953575583) (lf 12953575583)) (node (lf 68726792478765) (lf 1130534357884059662) (lf 68726792478765) (lf 68726792478765)) (node (lf 3293509) (lf 1153051260133146692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598025) (lf 864780749122306076) (lf 598025) (lf 598025)) (node (lf 105015105872015) (lf 7527046286976412385308) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730767) (lf 8855301942174068244526) (lf 16040730767) (lf 16040730767)) (node (lf 1153054011597586640) (lf 1130538759688732742) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10537312403) (lf 918841537642201128) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759956) (lf 6420241643651337650206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321741) (lf 918834385313693750) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 1153022668803866632) (lf 2089211) (lf 2089211))) (node (node (lf 1573022) (lf 98966985834548) (lf 1573022) (lf 1573022)) (node (lf 1548467) (lf 774711500656181288) (lf 1548467) (lf 1548467)) (node (lf 16443547813) (lf 1144052852273938528) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 1153022669743390742) (lf 3440925) (lf 3440925))) (node (node (lf 3825541157) (lf 112155958018083) (lf 3825541157) (lf 3825541157)) (node (lf 1597507) (lf 9297942734051098345516) (lf 1597507) (lf 1597507)) (node (lf 139104396091621) (lf 140754333892628) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391835) (lf 9076861061328427384936) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 286725) (lf 286725)) (node (lf 57727112224777) (lf 112163273048140) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 7527082324569524437036) (lf 1614019) (lf 1614019)) (node (lf 132507057627309) (lf 1130512368188047382) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 92368171745412) (lf 918820090991370268) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260750) (lf 9371720694350722990108) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999913480043151502) (lf 95663954657326) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577880243) (lf 1130534362313244752) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925125) (lf 1080956277062172707) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508531) (lf 7527046288075924013086) (lf 65424767508531) (lf 65424767508531)) (node (lf 8389369885) (lf 100062001283126) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366077) (lf 7674737322161552801800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 352291) (lf 918841538447507508) (lf 352291) (lf 352291)) (node (lf 1564843) (lf 6715398561528040243240) (lf 1564843) (lf 1564843)) (node (lf 7986815079) (lf 1130480481410842632) (lf 7986815079) (lf 7986815079)) (node (lf 3408159) (lf 6789149506826970382372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3195245) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468516) (lf 131948912312355) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15503777927) (lf 864785692898099244) (lf 15503777927) (lf 15503777927)) (node (lf 140203907735787) (lf 1130537657895387172) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95118293049483) (lf 756694358199435294) (lf 95118293049483) (lf 95118293049483)) (node (lf 532525) (lf 8855247889082935050268) (lf 532525) (lf 532525)) (node (lf 16107839692) (lf 9372026949020989390894) (lf 16107839692) (lf 16107839692)) (node (lf 2007221) (lf 1130537662861443182) (lf 2007221) (lf 2007221))) (node (node (lf 1543675913) (lf 864785697394393132) (lf 1543675913) (lf 1543675913)) (node (lf 135802505339063) (lf 6715425577628246376478) (lf 135802505339063) (lf 135802505339063)) (node (lf 17114587295) (lf 8855355995265201438784) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544902529086) (lf 1153002877862707212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229469349) (lf 918834384642424867) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107765) (lf 9371756729744811786280) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 1130534357481406472) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 8560118003799113007142) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 1144046259834699888) (lf 3020251173) (lf 3020251173)) (node (lf 1679563) (lf 1144008871808516140) (lf 1679563) (lf 1679563)) (node (lf 1974385) (lf 1130512370469748792) (lf 1974385) (lf 1974385))) (node (node (lf 96217938911371) (lf 86867190505502) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 1144000075715379228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269451923604) (lf 1080962874132201524) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17114783927) (lf 7674485120582419595272) (lf 17114783927) (lf 17114783927))) (node (node (lf 1286173) (lf 1144008874291871788) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 864777995645616158) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 1135019264605519944) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 8781325797102559870990) (lf 17249050865) (lf 17249050865))) (node (node (lf 88859811120682653817520134) (lf 918839888039215168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592303) (lf 918826688061177896) (lf 4362592303) (lf 4362592303)) (node (lf 132506789388457) (lf 140746884603916) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 9076861034940148318264) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 711654507528044572) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 6715371533333206204444) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 7084369475098456277038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074449) (lf 1130534361507938372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1225023080049508360) (lf 783718705078321192) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 101716973740197) (lf 6346436652957855711262) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056413) (lf 864791188845625398) (lf 2056413) (lf 2056413)) (node (lf 2007273) (lf 7674584199774221926408) (lf 2007273) (lf 2007273))) (node (node (lf 10671546511) (lf 1080959579020197934) (lf 10671546511) (lf 10671546511)) (node (lf 12953526453) (lf 1080950779504492574) (lf 12953526453) (lf 12953526453)) (node (lf 7852564549) (lf 9298239989218691383372) (lf 7852564549) (lf 7852564549)) (node (lf 3383707) (lf 8781478922788425629716) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 1144019866924613667) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 1144006672785342504) (lf 12819226783) (lf 12819226783)) (node (lf 68726792429645) (lf 1130493676355878932) (lf 68726792429645) (lf 68726792429645)) (node (lf 3342663) (lf 1153035867104346182) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 1135019269370642508) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 9297969755648862617644) (lf 1613893) (lf 1613893)) (node (lf 139104127393965) (lf 1130534358420930582) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1138699) (lf 89620667432988) (lf 1138699) (lf 1138699)) (node (lf 4362461229) (lf 7527055294175667142684) (lf 4362461229) (lf 4362461229)) (node (lf 1071978770662473870) (lf 918829987938271278) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727329300533) (lf 140754334384208) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838725143) (lf 1135014319756378152) (lf 5838725143) (lf 5838725143)) (node (lf 65424633258023) (lf 9297933719155262193694) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353229) (lf 1080963973644025910) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 8707800026287440527368) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 107214464090164) (lf 1400995) (lf 1400995)) (node (lf 2056371) (lf 783718700582027304) (lf 2056371) (lf 2056371)) (node (lf 7449927751) (lf 1130493675550572552) (lf 7449927751) (lf 7449927751)) (node (lf 3522847) (lf 8560118002699601379364) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962452104) (lf 138549404860512) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 40136939708425) (lf 94563771940908) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 1130504672680280102) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479093893) (lf 783715955963707422) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583834153) (lf 819740899860201500) (lf 7583834153) (lf 7583834153)) (node (lf 1728709) (lf 819754093999734836) (lf 1728709) (lf 1728709)) (node (lf 2023543) (lf 140753864188020) (lf 2023543) (lf 2023543))) (node (node (lf 1261038683465875464) (lf 918828887084204067) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 100617327796375) (lf 8855247890182446678046) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348688) (lf 1080969471202082880) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358953199) (lf 1153029266142167052) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6641602578041397330052) (lf 100066497658934) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559221) (lf 819747496929968168) (lf 12953559221) (lf 12953559221)) (node (lf 1908841) (lf 1130484879725854732) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 8560226090190170095654) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 6346391615862070296604) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 9298239971626505338924) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 1130534360702631992) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671480967) (lf 1080950779503992862) (lf 10671480967) (lf 10671480967)) (node (lf 64324987412501) (lf 9298077833243826683932) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672278) (lf 9298077846437966217268) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1144050111280365750) (lf 6789068426640514777096) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10478164998020038606860) (lf 878300895061114926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543159) (lf 9371810767442782191646) (lf 4362543159) (lf 4362543159)) (node (lf 1925315) (lf 138546787385416) (lf 1925315) (lf 1925315)) (node (lf 1157564759124345024) (lf 1153012773601722382) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 127005338443943) (lf 105564055715904) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 1134999473396187176) (lf 4228309023) (lf 4228309023)) (node (lf 7449976939) (lf 1130504671069667342) (lf 7449976939) (lf 7449976939)) (node (lf 3473729) (lf 1153030369411907652) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 774708756574732316) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 756690505747988508) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898083468) (lf 819750796135940142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419347153) (lf 1130517868967493702) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013723795) (lf 819747502097350696) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573461) (lf 756691603649003550) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056415) (lf 8855301946572114755638) (lf 2056415) (lf 2056415)) (node (lf 2105529) (lf 7674593206973476683784) (lf 2105529) (lf 2105529))) (node (node (lf 14966579343) (lf 1144009973803499566) (lf 14966579343) (lf 14966579343)) (node (lf 499763) (lf 9372026940224896368670) (lf 499763) (lf 499763)) (node (lf 16443580645) (lf 138546787385430) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 9076861015148939018260) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241189) (lf 5771952195) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047702584) (lf 6641611587432091074604) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 110016382146554406048989228) (lf 1130511268542185492) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359063) (lf 9076843033735778336848) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 13087014998) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940561512599404548) (lf 819749695953223724) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9298240007368015970476) (lf 140754333909014) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7453250302387237781643) (lf 1080953531236483100) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 385065) (lf 9297942725255005323292) (lf 385065) (lf 385065)) (node (lf 62128917192781) (lf 95663954772014) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007283) (lf 1130538761970434152) (lf 2007283) (lf 2007283))) (node (node (lf 100615985488019) (lf 783720896249823267) (lf 100615985488019) (lf 100615985488019)) (node (lf 93694038668630720082395158) (lf 7084333437505344225310) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338135) (lf 9372026953419035902006) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131196) (lf 1153051256106614792) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88253503491431971867082756) (lf 1135014320561684532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9224227824150015983770) (lf 6715425583125804515368) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6912794663) (lf 1130511267736879112) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 8560226089090658467876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 139646433230915) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 918828887755554860) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194287) (lf 1130531060959739942) (lf 16175194287) (lf 16175194287))) (node (node (lf 918820095354028164) (lf 878301993499017246) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3691421747) (lf 9371765730346996776988) (lf 3691421747) (lf 3691421747)) (node (lf 1810629) (lf 9371765743541136310324) (lf 1810629) (lf 1810629)) (node (lf 69826975162455) (lf 5460866824533992112136) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 153935386148872) (lf 94564442800163) (lf 153935386148872) (lf 153935386148872)) (node (lf 135802505322663) (lf 819741998432305182) (lf 135802505322663) (lf 135802505322663)) (node (lf 942183) (lf 1135012667535917120) (lf 942183) (lf 942183)) (node (lf 9445881521099197104318) (lf 1153035863212032012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412526040113556504708) (lf 1135007172595253302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 9371765736944066543656) (lf 12685058221) (lf 12685058221)) (node (lf 108807456308923179341512744) (lf 1130504670935449612) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408183) (lf 1153035864956862502) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884133) (lf 7526983236581629083676) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 7084360467899201519662) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194665) (lf 140754334187576) (lf 7584194665) (lf 7584194665))) (node (node (lf 1006739465) (lf 1134996726899245086) (lf 1006739465) (lf 1006739465)) (node (lf 64325255864357) (lf 1134992876326535196) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007709) (lf 1135006070466068532) (lf 1007709) (lf 1007709)) (node (lf 17249001705) (lf 6789077433839769534472) (lf 17249001705) (lf 17249001705))) (node (node (lf 12684861581) (lf 878307492130979886) (lf 12684861581) (lf 12684861581)) (node (lf 4362543145) (lf 918821191174160414) (lf 4362543145) (lf 4362543145)) (node (lf 1876069) (lf 1144052852273938504) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 9076861011850404134926) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 105559559266368) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341855) (lf 9298077839840896450600) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 1044913185855070222) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 9076734940747651481668) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 878297595318222876) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 6420241642551826022428) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027382927) (lf 7527136368864564609070) (lf 14027382927) (lf 14027382927)) (node (lf 1085498367919587536) (lf 1130533262130511942) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3556941843) (lf 92363808899107) (lf 3556941843) (lf 3556941843)) (node (lf 134702322458773) (lf 8855193846986918133790) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 100062001168438) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 7305739390291907379208) (lf 1024123) (lf 1024123))) (node (node (lf 1294492) (lf 878301994975412276) (lf 1294492) (lf 1294492)) (node (lf 417835) (lf 7084324435803647606824) (lf 417835) (lf 417835)) (node (lf 15906676933) (lf 1144052852273938518) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 8781397859094644441110) (lf 3490073) (lf 3490073))) (node (node (lf 31338833174537) (lf 138546787188803) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559293) (lf 783720898934194220) (lf 17248559293) (lf 17248559293)) (node (lf 139104127639757) (lf 1130533258775068692) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490135) (lf 1153051260938453072) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3228009) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 138546787303491) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 9371765739143089799212) (lf 1630279) (lf 1630279)) (node (lf 69826572574767) (lf 1130512369127571492) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3020136461) (lf 1135014318951071772) (lf 3020136461) (lf 3020136461)) (node (lf 925743) (lf 810733699665920028) (lf 925743) (lf 925743)) (node (lf 6510223433) (lf 1080959575597514798) (lf 6510223433) (lf 6510223433)) (node (lf 2072821) (lf 1130537662727225452) (lf 2072821) (lf 2072821))) (node (node (lf 100066162565266) (lf 810742495423397932) (lf 100066162565266) (lf 100066162565266)) (node (lf 93696104730989123407757334) (lf 783713203023888414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054815) (lf 105559559307328) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 6789068428839538032652) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 864791188510081078) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575901) (lf 810740297675210792) (lf 4362575901) (lf 4362575901)) (node (lf 15638257831) (lf 1130517864806744072) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 9076734923155465437220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 1135039055815114819) (lf 11745452171) (lf 11745452171)) (node (lf 12101424440460528091144) (lf 9371864818334892130348) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 140203773452463) (lf 1130538757541249062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828892453707908) (lf 107212987498526) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308936883) (lf 918820090991411228) (lf 16308936883) (lf 16308936883)) (node (lf 2007189) (lf 8855301945472603127860) (lf 2007189) (lf 2007189)) (node (lf 13798700558169410289718) (lf 7674476113383164837896) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1286299) (lf 1080958479508570156) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651925142) (lf 8855256897381701435422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 9372081002112122585152) (lf 1990885) (lf 1990885)) (node (lf 141304359002305) (lf 6124994650483552600078) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 56628540203047) (lf 1144021519950659638) (lf 56628540203047) (lf 56628540203047)) (node (lf 16980091053) (lf 864783493874843688) (lf 16980091053) (lf 16980091053)) (node (lf 16175145191) (lf 1130531059214909452) (lf 16175145191) (lf 16175145191)) (node (lf 3391803) (lf 7674737348549831868472) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (node (lf 1062944631225090188) (lf 9371657643955939688476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 810743596881182766) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192107241) (lf 1130517868833275972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 106505) (lf 1144021518340046878) (lf 106505) (lf 106505)) (node (lf 93091568025198314593337380) (lf 1144000075715575836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825608356753915930) (lf 1144013269855109172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023609) (lf 8559964864919107715080) (lf 2023609) (lf 2023609))) (node (node (lf 10551816850382935736334) (lf 107214061355054) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288719529) (lf 86867861749790) (lf 106115288719529) (lf 106115288719529)) (node (lf 7047258149) (lf 1144026463994560588) (lf 7047258149) (lf 7047258149)) (node (lf 3449251) (lf 7674593213570546450452) (lf 3449251) (lf 3449251))) (node (node (lf 8486322024707362447522) (lf 1080971125838446656) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114341567) (lf 1134999473396301864) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930661) (lf 1130537656418992142) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342661) (lf 8560226107782356140102) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899282953) (lf 864776894858919964) (lf 4899282953) (lf 4899282953)) (node (lf 131403384938639) (lf 774704903586414620) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 9298023799943902789678) (lf 16040681615) (lf 16040681615)) (node (lf 7986913395) (lf 140754334302278) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925139) (lf 107213658701864) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 6641602572536254922782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389402717) (lf 918834385984782390) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 7305793433487435923464) (lf 2056435) (lf 2056435))) (node (node (lf 1573020) (lf 98960878886964) (lf 1573020) (lf 1573020)) (node (lf 1548459) (lf 774711501327269928) (lf 1548459) (lf 1548459)) (node (lf 15369543845) (lf 9372081028500401651824) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 8560226081394077073430) (lf 3473693) (lf 3473693))) (node (node (lf 2751766537) (lf 112155958018115) (lf 2751766537) (lf 2751766537)) (node (lf 565315) (lf 9371729710346070769708) (lf 565315) (lf 565315)) (node (lf 132507057823949) (lf 1130493676490096662) (lf 132507057823949) (lf 132507057823949)) (node (lf 3318163) (lf 9076870070726705397868) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286727) (lf 3490145) (lf 286727) (lf 286727)) (node (lf 3825541129) (lf 1080976068271767619) (lf 3825541129) (lf 3825541129)) (node (lf 1630403) (lf 810742496698466348) (lf 1630403) (lf 1630403)) (node (lf 139104127590605) (lf 1130517865746268182) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 92368171745412) (lf 918841536836894748) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664227982) (lf 6641611578635998052380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071971074081079438) (lf 1135002771931070510) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9224480056519836713138) (lf 1130537660848177232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733704834072708) (lf 1080971124227833896) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772698647) (lf 774706003098042398) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810637) (lf 1080963973643943990) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347548) (lf 8560181037701221892104) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 107214464008244) (lf 417827) (lf 417827)) (node (lf 1564827) (lf 7084333443002902364200) (lf 1564827) (lf 1564827)) (node (lf 7047274567) (lf 1130481580922486792) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 7674593222366639472676) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 131952334995552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 126457193447558) (lf 8855301941074556616748) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175194347) (lf 1130538757407031332) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093899) (lf 878294296917508126) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583834157) (lf 9297969746852769595420) (lf 7583834157) (lf 7583834157)) (node (lf 1728595) (lf 9372080992216517935150) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 1130538762373087342) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825393685) (lf 864785690951942188) (lf 3825393685) (lf 3825393685)) (node (lf 101717107859607) (lf 7527082316872943042590) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457348688) (lf 9298077853035035983936) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 7674584201973245181964) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413499013) (lf 918834390481076278) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094009373) (lf 7084369471799921393704) (lf 4094009373) (lf 4094009373)) (node (lf 16577781927) (lf 1130537656016338952) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 1153022670817132582) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 7315234859) (lf 1144052854756982908) (lf 7315234859) (lf 7315234859)) (node (lf 15772262603) (lf 1080958476085887020) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946281) (lf 1130517868027969592) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480971) (lf 89620801650718) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 918820091662532636) (lf 1482805) (lf 1482805)) (node (lf 65427317907527) (lf 918833285802065972) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781943) (lf 1152999579059339272) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478020865789331144716) (lf 1144021519279570988) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558581) (lf 864777996316704798) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892547) (lf 6443155528) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 1153003977508569102) (lf 17249050817) (lf 17249050817))) (node (node (lf 88859811120685952352403462) (lf 918839882200670272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 92364748685352) (lf 4362592287) (lf 4362592287)) (node (lf 15638241449) (lf 140754333827084) (lf 15638241449) (lf 15638241449)) (node (lf 3375425) (lf 1153052358839484472) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 878288799225069596) (lf 13355786375) (lf 13355786375)) (node (lf 3154468903) (lf 756690504137375772) (lf 3154468903) (lf 3154468903)) (node (lf 8117504253868195217548) (lf 819750794525327406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419363537) (lf 1130537660042870852) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3422724115) (lf 878297596123529256) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 6420223629252828135454) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810587) (lf 7527136373262611120182) (lf 1810587) (lf 1810587)) (node (lf 2007225) (lf 8560027915313891016712) (lf 2007225) (lf 2007225))) (node (node (lf 12819095703) (lf 1080971124630487086) (lf 12819095703) (lf 12819095703)) (node (lf 12416622761) (lf 1134993975838244894) (lf 12416622761) (lf 12416622761)) (node (lf 7852564517) (lf 9372026965513663807564) (lf 7852564517) (lf 7852564517)) (node (lf 3522827) (lf 1153022669609173012) (lf 3522827) (lf 3522827))) (node (node (lf 2751782949) (lf 1144019866924638272) (lf 2751782949) (lf 2751782949)) (node (lf 17114325167) (lf 9298239969427482083368) (lf 17114325167) (lf 17114325167)) (node (lf 68726792429613) (lf 1130494775867523092) (lf 68726792429613) (lf 68726792429613)) (node (lf 3457353) (lf 9076861042636729712710) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 1144026466477916236) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940561512800755778) (lf 9371756731943835041836) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 9298240007368016167116) (lf 1130537656955863062) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 80396297311661228071944203) (lf 85768349966364) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 385069) (lf 783712102841171996) (lf 385069) (lf 385069)) (node (lf 1712209) (lf 8855355985369596788782) (lf 1712209) (lf 1712209)) (node (lf 1675407238955417700) (lf 1130533264412213352) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 3691175943) (lf 1144006672784883747) (lf 3691175943) (lf 3691175943)) (node (lf 65424633258007) (lf 9371720695450234617886) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832738461) (lf 1135007169977778230) (lf 14832738461) (lf 14832738461)) (node (lf 114852565098911132447113276) (lf 1153035862943596552) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1466531) (lf 1080962874132160564) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 8855220874082240544808) (lf 1400987) (lf 1400987)) (node (lf 7449927719) (lf 1130494775062216712) (lf 7449927719) (lf 7449927719)) (node (lf 3178789) (lf 1153022670682914852) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 138546787385411) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 94564443029548) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192058031) (lf 1130511269750145062) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835717) (lf 878297595452440606) (lf 112711552835717) (lf 112711552835717)) (node (lf 925737) (lf 819740900531290140) (lf 925737) (lf 925737)) (node (lf 1728661) (lf 819754094670823476) (lf 1728661) (lf 1728661)) (node (lf 69826975260759) (lf 140754334679156) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 153933104447496) (lf 918841537910636588) (lf 153933104447496) (lf 153933104447496)) (node (lf 135801968418983) (lf 9297969747952281223198) (lf 135801968418983) (lf 135801968418983)) (node (lf 193520556818512) (lf 1135012667535835200) (lf 193520556818512) (lf 193520556818512)) (node (lf 9445881521099734106334) (lf 7674737324360576057356) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412526040113757855906) (lf 107214598307894) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559213) (lf 819747497601056808) (lf 12953559213) (lf 12953559213)) (node (lf 62129453998121) (lf 1130493675819008012) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424565) (lf 8707800042780114944038) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 6420178592157042720796) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 9372026947921477763116) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211049) (lf 1130537659237564472) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745222791) (lf 1080953531370700830) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286629) (lf 9371864809538799108124) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248573974) (lf 9371864822732938641460) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249001717) (lf 7674512142180183867400) (lf 17249001717) (lf 17249001717))) (node (node (lf 85837127663780156267462668) (lf 819750800632234030) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825655849) (lf 86867861635102) (lf 3825655849) (lf 3825655849)) (node (lf 1925283) (lf 139646433230920) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 9002839848374808018958) (lf 3187075) (lf 3187075))) (node (node (lf 100616656707719) (lf 105558888177728) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523341879) (lf 1144006672785145896) (lf 8523341879) (lf 8523341879)) (node (lf 16040960235) (lf 1130511268139532302) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 8560226106682844512324) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 774704902311346204) (lf 11208417415) (lf 11208417415)) (node (lf 7449468967) (lf 8855193845887406506012) (lf 7449468967) (lf 7449468967)) (node (lf 16040730827) (lf 8855256906177794457646) (lf 16040730827) (lf 16040730827)) (node (lf 141303419314385) (lf 1044943972181000219) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7748434236364146507923) (lf 878301994170105896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 7527028273677414498334) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826971) (lf 9298023804341949300790) (lf 1826971) (lf 1826971)) (node (lf 1908921) (lf 8560036922513145774088) (lf 1908921) (lf 1908921))) (node (node (lf 8191210140077751713934) (lf 1144021519413788718) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516147) (lf 9372080983420424912926) (lf 516147) (lf 516147)) (node (lf 15638241477) (lf 139646433230934) (lf 15638241477) (lf 15638241477)) (node (lf 3375385) (lf 1153052356423565332) (lf 3375385) (lf 3375385))) (node (node (lf 3825541159) (lf 13086933064) (lf 3825541159) (lf 3825541159)) (node (lf 12953575609) (lf 6715398563727063498796) (lf 12953575609) (lf 12953575609)) (node (lf 139104396091627) (lf 1130512368053829652) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408215) (lf 1153049061915164752) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 131952334995542) (lf 128105521160359) (lf 128105521160359)) (node (lf 15369609413) (lf 819749696624312364) (lf 15369609413) (lf 15369609413)) (node (lf 9298226494919463764140) (lf 1130494776941264932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155085) (lf 1080949679992627228) (lf 1155085) (lf 1155085)) (node (lf 7583686697) (lf 9371729701549977747484) (lf 7583686697) (lf 7583686697)) (node (lf 6510223437) (lf 1080959575597432878) (lf 6510223437) (lf 6510223437)) (node (lf 16443662517) (lf 140754334580840) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488007) (lf 783720904101576748) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 783713201413275678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523620447) (lf 9372080996614564446262) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345000124) (lf 7674485122781442850828) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274414894044227608610) (lf 1144013272338382900) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548349) (lf 7084360464600666636328) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 891797947497889800) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 8707800041680603316260) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 139651063988320) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 918828888426643500) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718443) (lf 1130533259983028262) (lf 17114718443) (lf 17114718443))) (node (node (lf 918828891447050372) (lf 864777994370547742) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031301390908245950482) (lf 7527136358968959959068) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810581) (lf 7527136372163099492404) (lf 1810581) (lf 1810581)) (node (lf 69826975162423) (lf 6789032397843495747592) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 237595) (lf 94568939520044) (lf 237595) (lf 237595)) (node (lf 135801968320663) (lf 7527091324072197799966) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 1144019866924875840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 9076861010750892507148) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368103) (lf 1135007169977540662) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 864783492264230952) (lf 12685058205) (lf 12685058205)) (node (lf 13282128667113555558440) (lf 1130511268005314572) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424567) (lf 1153049059096592422) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 711654509474201628) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 810743595270570030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194641) (lf 891820488761327684) (lf 7584194641) (lf 7584194641))) (node (node (lf 122893) (lf 1134993975838007326) (lf 122893) (lf 122893)) (node (lf 64325255864341) (lf 1144000075715493916) (lf 64325255864341) (lf 64325255864341)) (node (lf 778315) (lf 1144013269855027252) (lf 778315) (lf 778315)) (node (lf 2105591) (lf 7231799291609604079624) (lf 2105591) (lf 2105591))) (node (node (lf 14832345229) (lf 107214061240366) (lf 14832345229) (lf 14832345229)) (node (lf 106115288719541) (lf 8855355976573503766558) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315726437) (lf 112156629188684) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 7674521155976508391444) (lf 3326211) (lf 3326211))) (node (node (lf 127005338427527) (lf 107215269396544) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575607) (lf 9371864816135868874792) (lf 12953575607) (lf 12953575607)) (node (lf 68727060930667) (lf 1130531059349127182) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 1153035866970128452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 73733) (lf 878300893853155356) (lf 73733) (lf 73733)) (node (lf 96218744414351) (lf 6641602571436743295004) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040845521) (lf 864786791738638382) (lf 16040845521) (lf 16040845521)) (node (lf 1153054011731837136) (lf 1130534361642156102) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3557007381) (lf 107213658587176) (lf 3557007381) (lf 3557007381)) (node (lf 6936804533563976614036) (lf 9297915704756752678942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956932425629850) (lf 1080963973643829302) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 7674674271766769500168) (lf 1040507) (lf 1040507))) (node (node (lf 12886196380) (lf 864790095440904244) (lf 12886196380) (lf 12886196380)) (node (lf 94905178124558540946620442) (lf 774711499716657192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15906676901) (lf 1135039055815114848) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 1153012774138593302) (lf 3375389) (lf 3375389))) (node (node (lf 57728185999399) (lf 138551552344136) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559289) (lf 783720899605282860) (lf 17248559289) (lf 17248559289)) (node (lf 139104127639725) (lf 1130537656821645332) (lf 139104127639725) (lf 139104127639725)) (node (lf 3539287) (lf 1153056758496673872) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 128104447385737) (lf 138551552344150) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736542807803314182) (lf 864785691287486508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438324271) (lf 1130517866685792292) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5167620109) (lf 1144003926019784732) (lf 5167620109) (lf 5167620109)) (node (lf 4362444841) (lf 7527082315773431414812) (lf 4362444841) (lf 4362444841)) (node (lf 7583965257) (lf 1135002771931267118) (lf 7583965257) (lf 7583965257)) (node (lf 16980549813) (lf 1108015261108060268) (lf 16980549813) (lf 16980549813))) (node (node (lf 100065692762246) (lf 878300894926897196) (lf 100065692762246) (lf 100065692762246)) (node (lf 93696104730988573316399126) (lf 8855220868584682405918) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523603999) (lf 1144019866924679232) (lf 8523603999) (lf 8523603999)) (node (lf 69826975227999) (lf 7231790286609372577804) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 95119098552453) (lf 878307492667850806) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389140541) (lf 810740298346299432) (lf 8389140541) (lf 8389140541)) (node (lf 16577847527) (lf 1044920334828765192) (lf 16577847527) (lf 16577847527)) (node (lf 3260711) (lf 1153035864822644772) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3277175) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 1135039060579942512) (lf 15772016811) (lf 15772016811)) (node (lf 12101532530700077023240) (lf 94564443144236) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911023) (lf 140748628738075) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 918823944785068062) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 85768350007324) (lf 12282388627) (lf 12282388627)) (node (lf 16443482309) (lf 9298023803242437673012) (lf 16443482309) (lf 16443482309)) (node (lf 17114783987) (lf 8559919828922833928200) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302683) (lf 1080971124496269356) (lf 1302683) (lf 1302683)) (node (lf 9076626847213796245654) (lf 9297978755151535980574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876163) (lf 112155958018120) (lf 1876163) (lf 1876163)) (node (lf 17249067249) (lf 6789077437138304417806) (lf 17249067249) (lf 17249067249))) (node (node (lf 88858040197222780681601030) (lf 105564055601216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091037) (lf 8855301938875533361192) (lf 16980091037) (lf 16980091037)) (node (lf 132506789404841) (lf 1130533258238197772) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440955) (lf 8560226100085774745656) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4765048839) (lf 100066497421366) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674252) (lf 6346436651858344083484) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912724033677) (lf 8855247898978539700270) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419363565) (lf 1044942876092203076) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5435924489) (lf 774711497837576227) (lf 5435924489) (lf 5435924489)) (node (lf 93091568025198314593337364) (lf 9298239962830412316700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827037) (lf 9298239976024551850036) (lf 1827037) (lf 1827037)) (node (lf 17248985321) (lf 1153003977105915912) (lf 17248985321) (lf 17248985321))) (node (node (lf 10551960965571011592206) (lf 95668451147822) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953526455) (lf 1080950779504410654) (lf 12953526455) (lf 12953526455)) (node (lf 7852630117) (lf 1080976068271931468) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 7231952420594004721684) (lf 3482023) (lf 3482023))) (node (node (lf 8486285992611741450374) (lf 1135012670153392192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292335) (lf 1144006672785260584) (lf 12819292335) (lf 12819292335)) (node (lf 68727060930637) (lf 1130538755930636302) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162439) (lf 8707800060372300988486) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899282953) (lf 878307490923020316) (lf 4899282953) (lf 4899282953)) (node (lf 855780147877691534) (lf 774704904257503260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040648847) (lf 9371810776238875213870) (lf 16040648847) (lf 16040648847)) (node (lf 16577896691) (lf 1044949469739221019) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626117) (lf 92365419511843) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 6715389548831227346974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321693) (lf 8855355989767643299894) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 7674728314962298044424) (lf 2056427) (lf 2056427))) (node (node (lf 1335331) (lf 107214463893556) (lf 1335331) (lf 1335331)) (node (lf 1548443) (lf 9297933724652820332584) (lf 1548443) (lf 1548443)) (node (lf 9003074085041038983332) (lf 137997836312584) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490077) (lf 1153035863883120662) (lf 3490077) (lf 3490077))) (node (node (lf 7046766629) (lf 112163272966220) (lf 7046766629) (lf 7046766629)) (node (lf 581699) (lf 6715425585324827770924) (lf 581699) (lf 581699)) (node (lf 132507057823917) (lf 1130494776001740822) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375457) (lf 9076897092324469669996) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 7046897705) (lf 1080976073842098252) (lf 7046897705) (lf 7046897705)) (node (lf 1663171) (lf 810742497369554988) (lf 1663171) (lf 1663171)) (node (lf 139104127590573) (lf 1130531059885998102) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11275411590) (lf 85767678877724) (lf 11275411590) (lf 11275411590)) (node (lf 8781505959233624260750) (lf 6715398554930970476572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159822) (lf 1144009971320029230) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007157) (lf 1130538760359821392) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1134999473395925027) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 774706003769131038) (lf 65424767508519) (lf 65424767508519)) (node (lf 2072797) (lf 1135007169977696310) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347516) (lf 1153030365385375752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 98966986031156) (lf 1351843) (lf 1351843)) (node (lf 2056383) (lf 783718698971414568) (lf 2056383) (lf 2056383)) (node (lf 7047274535) (lf 1130484879457419272) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 1153012775078117412) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118005452542083208) (lf 131948912312387) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120453701) (lf 9298023798844391161900) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090799) (lf 140748494503963) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552835723) (lf 774708756708950046) (lf 112711552835723) (lf 112711552835723)) (node (lf 925741) (lf 9371756723147742019612) (lf 925741) (lf 925741)) (node (lf 1990867) (lf 7084369478396991160372) (lf 1990867) (lf 1990867)) (node (lf 139104664461493) (lf 140754334629998) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825393673) (lf 878307491996762156) (lf 3825393673) (lf 3825393673)) (node (lf 135802102669479) (lf 810734800117071902) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457348688) (lf 9371864829330008408128) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 6789149493632830849036) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229502117) (lf 918841538581725238) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107757) (lf 819747495990444072) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 1130538755527983112) (lf 15503777959) (lf 15503777959)) (node (lf 3277107) (lf 7674728331454972461094) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 1144052852273938499) (lf 3020201997) (lf 3020201997)) (node (lf 13758980235) (lf 1135001672419639340) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946257) (lf 1130531062167699512) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222795) (lf 86867861594142) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579237) (lf 918820092333621276) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 918833286473154612) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 6051198663690790535176) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164980977407000588) (lf 810743593928343587) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 31339772813353) (lf 8855301933377975222302) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892515) (lf 131948912230472) (lf 1892515) (lf 1892515)) (node (lf 141304224686273) (lf 7674584203072756809742) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 100617059377319) (lf 918841539252813888) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523358271) (lf 92365419773992) (lf 8523358271) (lf 8523358271)) (node (lf 16175145129) (lf 1130485979371716622) (lf 16175145129) (lf 16175145129)) (node (lf 3408193) (lf 7674737355146901635140) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134610055) (lf 756694358065217564) (lf 10134610055) (lf 10134610055)) (node (lf 3154468879) (lf 7527028272577902870556) (lf 3154468879) (lf 3154468879)) (node (lf 8707854109071898132620) (lf 7527091332868290822190) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419347177) (lf 1130538759554515012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 810740302842593320) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 6641584558137745408030) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827027) (lf 864791189785149494) (lf 1827027) (lf 1827027)) (node (lf 2105577) (lf 1153011673687425032) (lf 2105577) (lf 2105577))) (node (node (lf 14966579351) (lf 1135002774548742190) (lf 14966579351) (lf 14966579351)) (node (lf 12953526441) (lf 1144001175227203614) (lf 12953526441) (lf 12953526441)) (node (lf 6778560549) (lf 9372081008709192351820) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 1153029266679037972) (lf 3375377) (lf 3375377))) (node (node (lf 31338833174565) (lf 1144021520621748288) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325151) (lf 9372026945722454507560) (lf 17114325151) (lf 17114325151)) (node (lf 68726792233005) (lf 828743703551475732) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391821) (lf 8707908152260916215888) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 1144026468625399884) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 7084369473998944649260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9298240007368016167084) (lf 1130538756467507222) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9597722763) (lf 107212853477404) (lf 9597722763) (lf 9597722763)) (node (lf 7583686701) (lf 783712103512260636) (lf 7583686701) (lf 7583686701)) (node (lf 53331750395977) (lf 9298077843139431333934) (lf 53331750395977) (lf 53331750395977)) (node (lf 1675403390463279156) (lf 1130534363923857512) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 5838921751) (lf 1144006675268616232) (lf 5838921751) (lf 5838921751)) (node (lf 65425170161703) (lf 6641611579735509680158) (lf 65425170161703) (lf 65425170161703)) (node (lf 16980353181) (lf 1144014369366736950) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 1153049057083326472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 2056363) (lf 9297942731852075089960) (lf 2056363) (lf 2056363)) (node (lf 7986798663) (lf 1130504670667014152) (lf 7986798663) (lf 7986798663)) (node (lf 3195173) (lf 7674728330355460833316) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 3154485291) (lf 138551552344160) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 1135001672419442732) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114734831) (lf 1130512369261789222) (lf 17114734831) (lf 17114734831))) (node (node (lf 112711552966797) (lf 810737553727979550) (lf 112711552966797) (lf 112711552966797)) (node (lf 925761) (lf 8855256896282189807644) (lf 925761) (lf 925761)) (node (lf 16443400389) (lf 8855256909476329340980) (lf 16443400389) (lf 16443400389)) (node (lf 69826975260727) (lf 140754334695542) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 153935386165268) (lf 94563771899948) (lf 153935386165268) (lf 153935386165268)) (node (lf 135801968418967) (lf 9371756724247253647390) (lf 135801968418967) (lf 135801968418967)) (node (lf 193520556802128) (lf 1144019866924793920) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445881521099734106302) (lf 8560226075896518934540) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412490009117514285188) (lf 1080963977066709046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559197) (lf 8855256902879259574312) (lf 12953559197) (lf 12953559197)) (node (lf 13282160193960349040712) (lf 1130494775330652172) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506485) (lf 9002947947960004640806) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 6641539521041959993372) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 9372080991117006307372) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211025) (lf 1130538758749208632) (lf 7584211025) (lf 7584211025))) (node (node (lf 11745353871) (lf 1080950779504255006) (lf 11745353871) (lf 11745353871)) (node (lf 64325524332597) (lf 85768350122012) (lf 64325524332597) (lf 64325524332597)) (node (lf 778333) (lf 98962489655348) (lf 778333) (lf 778333)) (node (lf 16577896681) (lf 1153002877594271752) (lf 16577896681) (lf 16577896681))) (node (node (lf 10537312397) (lf 864786796906020910) (lf 10537312397) (lf 10537312397)) (node (lf 4362543157) (lf 1080950779504295966) (lf 4362543157) (lf 4362543157)) (node (lf 1990851) (lf 1135039055815114824) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 1153022669206519822) (lf 3227907) (lf 3227907))) (node (node (lf 127005875314855) (lf 107215269314624) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228243487) (lf 918826689403387944) (lf 4228243487) (lf 4228243487)) (node (lf 15906726059) (lf 1130512367651176462) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 8707800059272789360708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 878296495806578716) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 9297915703657241051164) (lf 7449468943) (lf 7449468943)) (node (lf 14027415695) (lf 9297978763947629002798) (lf 14027415695) (lf 14027415695)) (node (lf 9445818464107210014928) (lf 1044943975603830854) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1220629) (lf 864783498371137576) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 756691604588527646) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728715) (lf 9371810780636921724982) (lf 1728715) (lf 1728715)) (node (lf 1153056760913526968) (lf 1153012773199069192) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12953313437) (lf 819754099167117364) (lf 12953313437) (lf 12953313437)) (node (lf 516123) (lf 6641602578033813061672) (lf 516123) (lf 516123)) (node (lf 15638241445) (lf 1135039055815114838) (lf 15638241445) (lf 15638241445)) (node (lf 3408153) (lf 7674584207470803320854) (lf 3408153) (lf 3408153))) (node (node (lf 2751782921) (lf 13087014984) (lf 2751782921) (lf 2751782921)) (node (lf 17248559295) (lf 7084333445201925619756) (lf 17248559295) (lf 17248559295)) (node (lf 132507057873101) (lf 1130517865612050452) (lf 132507057873101) (lf 132507057873101)) (node (lf 3424599) (lf 8781713142954398154832) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 131948912230467) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758931077) (lf 8855256905078282829868) (lf 13758931077) (lf 13758931077)) (node (lf 9298240007367613317292) (lf 1130504672546062372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1946263563) (lf 1080971123422527516) (lf 1946263563) (lf 1946263563)) (node (lf 532527) (lf 6715425576528734748700) (lf 532527) (lf 532527)) (node (lf 7583965261) (lf 1135002771931185198) (lf 7583965261) (lf 7583965261)) (node (lf 139104664576181) (lf 1071986461069115419) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819742003734659206) (lf 878297596391964716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104730989123407855638) (lf 7527055295275178770462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338079) (lf 918839882200711232) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513899808129212) (lf 1152999579327774732) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88255274378863047984037892) (lf 1144021519816441908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575925) (lf 810740296735686696) (lf 4362575925) (lf 4362575925)) (node (lf 16577798375) (lf 1130512367248523272) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 8781587017975575740452) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 1135039055815114787) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 8855355984270085161004) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 1130534359494672422) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828892453707914) (lf 878307491057238046) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282405043) (lf 864776896805077020) (lf 12282405043) (lf 12282405043)) (node (lf 2007237) (lf 864790090273521716) (lf 2007237) (lf 2007237)) (node (lf 69826975031351) (lf 7231754255613330292744) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 253979) (lf 94564442988588) (lf 253979) (lf 253979)) (node (lf 7010591510958326464662) (lf 819741999371829278) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 9298239982621621616704) (lf 1892581) (lf 1892581)) (node (lf 17249067261) (lf 1153051256375050252) (lf 17249067261) (lf 17249067261))) (node (node (lf 30239724216359) (lf 1135014320695902262) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 7527136365566029725736) (lf 16980091061) (lf 16980091061)) (node (lf 13282160193960348811304) (lf 1130512367516958732) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506487) (lf 9076861025044543668262) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (node (lf 846771849111306380) (lf 8855148809891132719132) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 7527082325669036064814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161873) (lf 1130512371275055172) (lf 7584161873) (lf 7584161873))) (node (node (lf 122889) (lf 1135014319085289502) (lf 122889) (lf 122889)) (node (lf 64324987297813) (lf 1080949679992864796) (lf 64324987297813) (lf 64324987297813)) (node (lf 778267) (lf 1080962874132398132) (lf 778267) (lf 778267)) (node (lf 17249001657) (lf 7305586267904576503816) (lf 17249001657) (lf 17249001657))) (node (node (lf 8117414155484147122316) (lf 918829992434565166) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107974313) (lf 9298077834343338311710) (lf 101717107974313) (lf 101717107974313)) (node (lf 7852597349) (lf 1080976068271849548) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 6789140490831622602772) (lf 3350935) (lf 3350935))) (node (node (lf 127005875298439) (lf 1080969474624847936) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575599) (lf 92365419888680) (lf 12953575599) (lf 12953575599)) (node (lf 68726792478797) (lf 1130533258372415502) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227973) (lf 9076861041537218084932) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335881) (lf 878301993364799516) (lf 335881) (lf 335881)) (node (lf 131403384971431) (lf 6715389547731715719196) (lf 131403384971431) (lf 131403384971431)) (node (lf 14966988943) (lf 864786792409727022) (lf 14966988943) (lf 14966988943)) (node (lf 1153054011731804368) (lf 1130537660177088582) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 99516339626131) (lf 918826688060915747) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 9371702681051725103134) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 1144014369366540342) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 8560117987306438590472) (lf 2072827) (lf 2072827))) (node (node (lf 12886196380) (lf 878307492533633076) (lf 12886196380) (lf 12886196380)) (node (lf 1564861) (lf 7527046293573482151976) (lf 1564861) (lf 1564861)) (node (lf 16443547845) (lf 1144046255204073568) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 7674674279463350894614) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241161) (lf 139651063988296) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 8855220876281263800364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307900154029) (lf 1130538756333289492) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359067) (lf 8781713156148537688168) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 128105521160329) (lf 139646433148995) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 7527136367765052981292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438291503) (lf 1130531060825522212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5167751181) (lf 1144000075715338268) (lf 5167751181) (lf 5167751181)) (node (lf 368681) (lf 810733700605444124) (lf 368681) (lf 368681)) (node (lf 7584096337) (lf 1144009971320225838) (lf 7584096337) (lf 7584096337)) (node (lf 2007269) (lf 1130538762238869612) (lf 2007269) (lf 2007269))) (node (node (lf 100066162565254) (lf 878301994438541356) (lf 100066162565254) (lf 100066162565254)) (node (lf 101717107957927) (lf 9297942726354516951070) (lf 101717107957927) (lf 101717107957927)) (node (lf 2089183) (lf 918839882871832640) (lf 2089183) (lf 2089183)) (node (lf 69826975227967) (lf 8559955859918876213260) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 125905692598437) (lf 100060390514742) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094074925) (lf 8855247895680004816936) (lf 4094074925) (lf 4094074925)) (node (lf 16040911047) (lf 1130531058946473992) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 9076861023945032040484) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1144046255204073507) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532530700077006856) (lf 1080958476085805100) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 17114718383) (lf 140754334040102) (lf 17114718383) (lf 17114718383))) (node (node (lf 3154239499) (lf 918821190502998046) (lf 3154239499) (lf 3154239499)) (node (lf 16308953267) (lf 1080949679992668188) (lf 16308953267) (lf 16308953267)) (node (lf 14832672917) (lf 9371810779537410097204) (lf 14832672917) (lf 14832672917)) (node (lf 16577880247) (lf 1152998479547695112) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269907) (lf 1135001675037114412) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651826838) (lf 9371765731446508404766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876131) (lf 112156629106760) (lf 1876131) (lf 1876131)) (node (lf 17249067201) (lf 7231799294908138962958) (lf 17249067201) (lf 17249067201))) (node (node (lf 88859811120685952419553314) (lf 105557948653632) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 15638257833) (lf 1130534357749841932) (lf 15638257833) (lf 15638257833)) (node (lf 3506491) (lf 8707800052675719594040) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 131954482479139) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 6420223628153316507676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 9297969756748374245422) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192107217) (lf 1130531062973005892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 663565) (lf 774711505823563816) (lf 663565) (lf 663565)) (node (lf 93091568007182266614972436) (lf 9372026939125384740892) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810643) (lf 9372026952319524274228) (lf 1810643) (lf 1810643)) (node (lf 2105589) (lf 6125057697579801018376) (lf 2105589) (lf 2105589))) (node (node (lf 10551960982613777399830) (lf 95663954616366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12416639145) (lf 1134993975838162974) (lf 12416639145) (lf 12416639145)) (node (lf 7315693637) (lf 1135019264605683788) (lf 7315693637) (lf 7315693637)) (node (lf 3514795) (lf 7674674278363839266836) (lf 3514795) (lf 3514795))) (node (node (lf 8486322021408760414342) (lf 1135012667535679552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292319) (lf 1080956277062631464) (lf 12819292319) (lf 12819292319)) (node (lf 68727060930605) (lf 140754333843470) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 9002947965552190685254) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92368171745412) (lf 85766739353628) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260774) (lf 8855211860285916020764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040845455) (lf 918829986596061230) (lf 16040845455) (lf 16040845455)) (node (lf 16443662547) (lf 1130531063778312272) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 92369916264488) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424645268) (lf 7084324430306089467934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369933) (lf 9298077847537477845046) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 8560172030501967134728) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 918833285130780707) (lf 303139) (lf 303139)) (node (lf 2056381) (lf 9371720700947792756776) (lf 2056381) (lf 2056381)) (node (lf 1892455) (lf 138001863180315) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 9076861016248450646038) (lf 3522845) (lf 3522845))) (node (node (lf 31338833158153) (lf 112161125564492) (lf 31338833158153) (lf 31338833158153)) (node (lf 614467) (lf 7084360466799689891884) (lf 614467) (lf 614467)) (node (lf 139104396091597) (lf 1130504671606538262) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408225) (lf 1153056760375722092) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p37340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x208a244c041042e0212242c48509d212228bfc5630d1d45f60208084a2f7092c2af845322bd20de3d0868f0f8620da8bcc163023145de06a91651e4945d602080808f73214c3dc837488d71414235517383c6021a8b8c305228945ae8b58080a2df0624827516d807a02028b5c03d024a3d628a1c05d228643b28b4c03d00fd459e01d807ea2cb00ec0405163860a070a8acc403008e45627c9c4b909763e4c7c751618886121a876c18121d9457e2e585eaa00b172c802515d895213d28adc3fd0622447c8a2913da27a1f828acc4610831450e8a187a0a2af0fec20851558b16439a892c04301ae44947a35153829e010c059512ba2561e827c9c5631f310cce35e8550865b0cb41998392901b454c7c947d99086203429a41df8312077a3a9c7530fb1454e3738f9ca2a3060402890ed8b2243b28a7c32703bd4536180811ca2970fec0168410a2931ddc3c15147847a0e4a8a2c1810b26070a84fc59b213d450e3e187e321d1450689985aea24344843d0513f829e05ea89ec7fb0f3d44ee3758f9ca27315542da5137a26216d289ac5b52267439c898d0d1102d44be13681c0a25b0fec2b18410a2571f0c3f190e6a2530fec421802d0faa1042893c043224b053c87a512386224442890c7c3103e16c288fc58f098e107a88ec06101090cfe2d1806508490cf619e8381067d43fe01d90fea18705fc86151118302444288dc03f223301940425117823a003c040511583020c1c0fa81c321be16da889c00b023144462c3805903850bfe10f80868207068408182fb85fe0de417d504f80e2413a82dc3e520b5047e1ce83970732302a08dc11f002e046a84bc6c3212d443e0c380450355185e22184828c27039c08245398c2e14e4309510d8b0a16d2885c57b03650ca619a8329044512c625884f48647023c058432186460c841c95109813e3cc2883c3dd066d44160738118a20716142c38fa8832f05fc018824d032d440608082f8a1ff023c05a41e1831216940f050fd87ae417a87dc85b0f830dd43e887c0a1f30c5c42b87b5907e1ed287bc6f9072543d604780b2a1e7129c34250f1908620c2877c18b046e009a876c307038543ae00c8550a1d3164c873c3fd083943961fe805d083d20ce4158832a1c706242d08550a1c316cc0e090df8f9e205a86ec439085a365a86dc23504f9436672682d11be9211e2a886fb0d031a0427a4759908e1d6486bc7ff0a51435627d8704a1a70fec20750d190821f72867c307174d43360bf81968e0f1bcc38350cb80c20202864c2230456072404047058de61c1233fc6fb0cfd431e1fd85590866103a862c4af09e919fe33f84f4a1870b442ad80350331430611a809101a142fe35487148177148c1f38732816f02dc00680baa0430dc41b49020a17b04dc1e5810902bd42ee1ed86f90d7a1cfc39850b9874e179c38550b7900a201c3e650b58dee141c34d8718a1670f6c39950b1899642be3ad87848e2f142c38b467d8dee1c5438b867d0ae21542044c187007e15e417782190361021e044800b010d42b637c86bd0e62139c34250ab8a561c9c854c8510ff9429e09990a590021dc641f8770a1470f9439a50a18ade08442e4509f83120c9410a81dea13b19342c085b6a137156c0cb5099880a109284bc3e10e5d12f625784bd09e941f61d78172800f001c000907ca12b0afc1c95093880a16642125091856e0ce2847c16301a2007408c508d8e9205e2845c841102d41de09d9076a113039c08e47358df21cd2843c1670915421628284f4906b08d412b4829908220a23a9c7531069420e3c78818a10315ec0268418a0ff1fec3ec479782c6045c00e80d08f1f210c3c740e981d20e4a3abc7570f2d024e0a08092a0fb15642da907ba086104283cc09d013e29fa83bc4f506fe055a83ac19d004d41be239906ea0cb140c27e8c468f0341943c050738c320a0a3b1c7810ec61ff429550718aea1842837c471050541b62d281dea0d706240f0506981ce045a833c0cf0505419642987fca0c703fc07c8026a0c3033c82fc235050541763f9852aa0b71be428f863f0e6541660c485a703c1415e39f87371a65209641d8824a0ab41546ba8603188d41562ff860b1889414e37b8716a0a3210c3ea504f8b4e077a3ebc82510761f5a3f5c8530fd541363bb87fe8fe740443ff47ef900e1fca3adc75b0fdd412e3ec87fb0f2941261d69030a08f1eb441f8778a00b14d480287d28e5f1be43975045800e00042ac840f0b6a410e3ea8843103141062e6860ea07f08d413f503d846a182481dc19f04b140e63af884c905b02542e990308ebb1d744165023874a408a81bc851108940d61c48286a067062c0c68392a06308d412e502f86f609fa816c6f70776182c38c50138de6404a815c7630f620c5a80ac3c12029405e80b83eaa0531f1c3bbc8490eed409e0cd83b304ad1eae42487aaa04b101c20484f4a047140c810c5df0e15407e15b901d846a0ecc1c9501b826a140c0a4501981de04ba80bd0110f8d40561598316a027140c384480b8f1a1f3e42087988ec31d843e7474d8e9a202c29a50119092211a807c7c5201b214c3c0500b90b21e26403878890a3214c428500987660962803c535102e4016420880aa007214442987c48ebf1d7c3be5001826a13f41cd81488a5f04dc28b83c502bd14b629784cf0a59) (ReplayFast.packedGroup 6 0x14c2599c10f02162cca885d043081943ce13581c0a1d3042c21050e180ca0202863c0372259430e10b85b980c6020a2dbc44308c914c62dc85310b6d42fe291816ca173111c04950b38dc6130a851c49317914286821908ea13f423c2ac8037103241448ab509b80aa09ac2c381c0a11f15642d9508b8b3e4262840cf9b227a404a836c44f218d408602b9020a02b40547cd50598aae16e2816c5730831408e2e286d90dc61a142a844e789ce13bc24150219f36164c13590158fc6466c0e04f598b420772429c4dd10a53c962d3909890a71384241484980ce445a41fc587222920f60218f589077161c792482f8aaa460a415c58723251e5e0338796902b019c847441188061042409c64922f5204602e915a901f0ff488f480780ba45c20bfc17f2135201637990b88ff713ec81047f98dee42fa0a4c1350291056e09b815a82c304dc0b0470d8de61c320cac17f0329064e0bf8192833305fc0cc414b826a052a0a6c1350299051609a8144828f04d40a3440d87f61032209c3fb08251fde1a2901482bf04dc0af415d826e05720e2c181038906f60c081bc883f0ff420f41c1830207020dfc181037d1c8e37a87228e531bd439447258dea1c92390c6f50e411f4637990228e131bcc384442187fa1082385c6f30e151c9e37a8726811b1f44046478b8fa21e2a3bfc7d10efd1f0e40388048ee7201c3b9474f8f861d3a3aac7c30ea91d463fd87508fc31fec3f047e9905e1fa23f2c82f0fc91dae417876a8f5b20fc3d647a590921e923b2c8490ec91f9e42487e689b7214c26d47b190a61ec215ac82b05691efe415883c846720ec1194535902a14d23dec8130a691eee40885348f4f203c29a44db8fee136a3d2c7f909b50dd63df83748f471ef41ba47658f760dd215ac7a7056908ce3d182328e9f1e94119408d8eca0232004c74f00111d463a880088eab1d54004501f80ae4552809c05d22893e760c3910a8ac31bec87941978ac2065a7cdc05d21d11c5e37b87169f3308048614f978df242ca7cac59b214103b609f80ec8d0b1bec342423f831608fa396c6f90e591cc637c87308e671be439941dd831207720edc18903b5055e09d81568367061c0d941b1830e06c20d6c187035906be0c381ae83b306240ec45d18dfa174238ac6f70e291c4e37b87128e231bdc38842c3831a0b0a0d5c187035505b609e816c8e331bdc38c4f938752404a20cc40308313e46036906c9f13147c8514f858b4642aa7b7c06d213d02ee37c80ba9e8f01c482c47a188064202212c50b2059104622e8418881f0e241c1833884c310947c8841100ae3d1c207826100c23dbc0b187a100fd3dbe2128f91082201747c280571e8e103c130806102c6423c0e3811a8f43003c08c44258f42103c13085a7080a0184212480d8cf61a3a3d0cf85081e45cc406858703021014207826100c2463421291170b3e0c047cb826d0c9a44840df41c38b0e06048c881c284c3103c7b787a100c63e4c8b58f8884b7096c1bd82609f27103c70e87a19ede1e847c2481f8c8a16ba3d0c40f00b21044406833f1f360c440f891110f421f0c40f880d03e2103c8c68065080a161c212859f1f2e3e3e32685b09eb3053c082801d01613c960f890e09c3b084c043433f880a0cfa421c5cd0c1920c60ac81788f3316143cc908b22191f562b99158882344ec208477d87ba407a208cf91081e20347c4841108523e3c02084b91eb204948658f6e882320342088f8903ea46347c88585226910464068f910b0a103c70e8f8500c610442148f8f231a100c02084b7010a3e640f182131f1212e47ac82d5024a3dbc7ce86d51f3619ec4188843103216c432686531f2e3e542e685730956438c342832b01d6047220ec77d06ea201c3df4411881e3e1403184111eb200f420e821300fd10767ac8f931f12203420e8f908823103c7c28063101a45dc10991950fbe210c3ea91671e4a00bc208917d1f1d4656207919d1f36084c0318f9107fa447c7b78325232945de20780631f1204947b791a1066a046c0b191771e8d46368c6880ca3433e6c7c4880d040e3e744068f910dbe3e642ab82d5229e19ec8cfc819108620c6418868ea33b018c10984bea3371f0c3d05183840e460a8b1c1f522c545361f181788f3306043cc914d038510762c283fd040e1072233c44308cd466602f8080a1c30604136864d21c1465e86f85b2a25716148955195881e0474007807ea32707d48769191a1be16d2836c189066a41b2892d1310b6533c618484c719e112fe0c4912488230fec2ac8410896312fc258518f8302070a8b1c1810b0e458a8c6c5572319107620e910ca31b3e642ac84b71f1d462e2c290e6a313053c08251878312461a897c0c7004d103e89d840e9dc70604897440f9f12103c771812702523dbc7ac806f220a058c06b8f46a09f0624193904ea30f0c9482751858ab21604420c64d0b65103e771880d04123e44218840f0dca3e64420914e881f3b8c7c481291dc63e447ac880d0862082425c8f931f1e103c886514f8aae4432420c053101a10c43eec5852265107640b88410fba1072892c5a5229d103e016880d0ab20fec40c88430faa103c22580db224a3c9283dc3fb005a41ea851c63f2145460e32985b2a3031e8429a87c3102912b625684f4a157101403784249047145485544e99086)) (q (ReplayFast.packedGroup 6 0x2ac0ab524782c249163c08528a487214480683d3244e058430c80bd091545862509160a4830e9404d814a9e133f34784842b1fb548fe0e38280a47b0ef438a523b8a1e4842142c57903650a0614283830501201627c905d100948e62ff8462a46f08a49178220a46b071c19e5233838e48c6207827ea45f15bc0d9522d8762414a915c06903b148a67c28f250671489e1e9851d0e4d48962248092a44715d40d751ef81de47ba910c4ff0e15487e05e9072a43b15d40d6521b8eca1ecc1895219813e116290bd2152072053290ac5e7242713fc3865211877a414a907c4ff10090dce1b9824305b5483639e8631212d482e2e3822aa413041c265520783a2441a3a8c7510f7948162fe85f10aa1480e1e387248fdf1fbc26552018c361c9a8ffc2b705f147f60e68336a3f71ed43c241db8b42076a8fcc8510e4d47de15e84a901d947d62ba81b0a3e7174c38551f183360bda8f7c68705f147b60db8314a3d701a401351e98f8614928f3c3d30e4a47968058160a3c703d40a451e1871209628efc38304b1475e1eb8282a3a31adc39251cd821e0c5a8e4c2b30f71461e8c3812a8fdf1fbc42c51c58af206b28c8c84b0fd211628c3c7770edd45ce02481aaa24b041c355833aa1e7071c13e4fff8ade06b23c3c76b0f0d3fee2b391ae9ff315bc7f8c03f035d3c460fc91ae85ff164c0e0403180623c4407082ff1fe13f9632b85b28967198c2e442ff85fe11e42594fd78af610427acc0691eb13d4e02281ae83270b440c94f35809243ca771c06d064a077a74fc0490af20bcc0d844b3806212cc7884e9d8ab6160432691d1235d11be106918685ff00c478882ff01b63cd217fcfff1ff200c4788846f087210c421b8ff11fca3f5c2088537097242ac17f44ab8086053c30982c5239a455a237c46f1fca3a747a984ab08e63fc274ec03101ae3c42420c273235511be0188f1108de12ce06b8f5288df3a7c74e88411fae12ac2378ff0895700c40708f1088df12cc255846f08ee13d2424c581224921067ff8ff90ab200c478880531ff6160442491331081104602384108b1b16347715135829e0c8a879c21b0ade3ff617681b09f6f0b4c7db4fc38ace434a7dbc56503313e7e21590e68ba311142e84f7f856e0cea424c8491ffa3fe40188f1103de08140fd8fb71f863e7c7b7804905ff0bfc7bf4ffd806208247884f6b8b4e0772424c0311e2221247cf820303fe3fe43768fc2909300c47888f6b1f8621240f78fb69ed700c41028f109093078c0188f1104123fe42b78f6f03623dfc17682ff82463daa0bfc06322cd00c68b9803102fe3f94032916482ff00c401d91351f8605fc2c285931ff23edc10f85b882ff44d47e1817f05fe3fe20bfc031007644d47e18ffd10920054031805f1f6e3d4c84d879b0f9e1e3c40b91b11fe2021c10c8f9f21e610a47eb845d016a12e41208f6b006a05fa879cffd1092018c7db805f1ea6464484d4849a2ca00c604381e3226a3f0c1098fb710923dfc02c821f1ff2161c10c8f9f1e6a00c4123817f0f1a1f3c8798f53038209b47fd878f10323ff423e8fe5238a46c632b842d0b65212679a8087226a3f0c0f18219043e084c7cf8ff91f6e156c8d7878d0f9e426c7a9884901be3fc2424c849236146de86990430b6546be0188247219944d689a8fff1ff1463e01f821d223921260308081005200fc01d8f9f1e6a091c866878d0f9e2124809516380b20c148c75135a36e3edc0f68587226a3f948e48ffd0b62205c3e7909b22c63d4c02c847d1efe3fec13681bf10930c044244ffd8ab2155c7eb84b71ff9458e2c3909b03823d4c13691aea26b46dc7db858703da017489a8fd7096e3ff42ab91d7085a3fc48ba916300be1f3c7a988170b62190c251845d01aa3cd28ebd1351fae12dc7fe8557236e3edc02e858703da16d440b87cf22c544d68db8fb700ba161c0f68559085244d28dbd1d7041e3e7c8db82d305a23ff425d8f6aa36f3ffc7fc8207236e476e0318080a3af475c03191691ed6476c16a82d11ffa3e7c01f91dd8af206c28edc0631ffe3fe41038085236f010401f8fd7236e3e7a7ffc6e71ffd475e8ed91d70dc63fe28ebd1db096e3f5c1628063040e46dc8eb8f9ea36f156401c908303323f943c791c9103214c42d884330b0246da8edc063068647648b682faa10700e42148199210644328ecc06323af00fc107807ea3ab0ecc81851d38ade06ba8e8c78f103216ca8e7c50508cd47363ed87570331472e89b878ca393195c32691b7a36e3fc28e3c14f02e5471623c8ff0a38700fc04051c183be07740d8877d035d46fe2bd81b0a37b0e0c12e51bb8af606ba8dcc03f0355458e8ba916300c23dfa8dbc4711ff546d618281c2a36700fc03f51b188e63f928d7c47d1ff546b601c9156a357161c0fb81c0a353164c02e826d2029469e2db844309ba1202850c5a120d53d6613d8f58a0db428483644b587be0cea256c4b5095946961ea83f6a34714a43d287fea34316940ee519584ee0e4a8c9c3e91061463640c85aea30709bc310517b8a4205b28bbd0430b5d45c62218462a2d70f841c9515b8ae618328acc777200145562aa86510b5d45160a1817aa27b01648b1513b829e024a892d0e70c96449289bd0d11f35447e2c290e70ab244da88bc5590b6944562ab85b4a0db00cc83651118cae) (q (ReplayFast.packedGroup 6 0xd2c6855367944a28a42a853658c7e4d840bc536389fe140c563536187ca41829afc3b3020214240ab825505f54d7615c8026a6b70ecc80e90330576154295fc3a70a064afc98753598a1a055a9abce6f05f94d5634382fc8d931dc409846c78d921b1a9a9c23b004d4d460e480c905014d3e15482a316f54d262828462888f09fc9a48282888b1114223823ea69b0f9c0bc534b852e0a8c5fa534980d2077a9a3c73d25954d1615d8392a68703040b052fba5f60bf29a0c50902ad0b8e1d982e2a67f2f3c95a8a6aa5174a2c85e533da04a43ba99dc01d02394ce6154829717154cde69882a718454cd61568bbaa667018c0ec42e5876604ec0ab82e520394cc615782a318894c2e282930aa65f069412d42e384b20b8c1c947358a460f9c39a532d8202055a995c14f05f94ca615482af17bd1b1e3638550a64f1cf482d53258d863e22991c3c1202d4c863b083eaa63f146c0b0531d8eee4ad298dc3b9263302bc12e5317815e473a961c0c125854c563188670a5bb4b7466d531387be0e4a988c19b25920bd2986c1110a36057a985c17b26130ecc08080af02ad48862ee9220a5bb34d4984930b261a1a8c1548be3146a28c414b82a324f2327c62485f10bfa4b72986d30d1a694c3e2819240a61b0aa414b82a317c6327c624819b046a4022985cd3506ca0aa45f153099a6a4c1e1578d76a60b0ed427253038fa2140c81c9240a603040417d52ff8aa24be40e98338a5fb068c2a852fb8712097a97cc6bf0d8a154296ed17907024b7297bc14f05e94bd6312862b0aa112d615b84b4a5e70ecc0d3928f846a0962316c6270c5a1542411c6f5104540be1eb902e863710a418d4849885a2122862c587251d366609d90c49b2b36546cc4373873e0dca841c567210546c62c291b0a0db10cc836511f8852447a272c6a309c948061e89200903f160440f52a98aae4a0a936c56525513e7e0298f9ea4ab146c93651f18a1649528f1c3a123c545e61d991f0832700d40c94e9d83fa3a72420c06722f104e60288840811b04e404642b5830a0ad23a7c1830e9d08ce0c18232a5e30e9493452e98a3a4ba28e8c3cd23a14b361db92cca58b0ea4962472d8a3e1cb2977c06522cd3f0e01c8fc28e57167439542ff80ba0bfa908c50f242106b62bc81aca5db01848825215874e485284dc1f12135203e02d880ea5c7148497152ab8aea4aaa8ddc04d237548f6287923c9ff308747fc4f2580e23c927cec04d1f3918ee1f2863b039640fa934c50124d14bae07f815689cb0adc08084e4a5d30f4c39251ef8752140c3bb9011029247bc7c952e7838e441a8e8c51923a14b9635f86c50bdd4ad628092b4a5c70f8c067816ca5c3145429452df846a0ee412b82590152028c01381c90446088432d805f05014b7696c85510df60aec80e52db857247aa96cc1cb0c5a40fa96bc51309fa14a2858c6310e7a02ea26bd0b102bd0c2e42887270e46135c18587b8a5ab146c085815ea05f40bc1fb52d38a2e1bd429588230ffa186480690fd017a0582968c52921521c92879c3dd21e54b3e29183e70e614b3634e8712a59718bc05d52c987120de40cd8258a3d709fc141808f23d547861d991e105ed4b1e1d98365033647848f852c58a06052a396c6390d821cb2961c10902b54b060a592bf8efe213c38552bd80d2078295dc60b0e2d4ae631a8550a56f1d8c0b044678942119a95ac09d02954ace1f286310e5d4ac634a855086671b0419952af85ea03dc87752ad833608aa85fc3e7217d4aae0228255036541ee2b892848637156483d910c86330c6c1b68318a35701448d5481f8aaa207a244c06309114aa616b8198909301744245197a32e0702953c45b0c194a9602f8482a02b017480a52a3a2ca0882866c0390ace4332950c603016543ae00d90eaa53f072413e50158b26405294ec60d015a183a94dc0f5028944ce8999114a533112c94bc55921a51cae2e6872b0cba190294ad05d0e1545fe22d87a09cdf011494a47538ea645fa72ece6f0856397294ac57504aa06ba944c05f25114a4e37682f8a52314740b0528f8aaa07dc2d9528d8a060ea4385528ba01e0faa7b5c0711ed54a2603284829b3b0d8c1fb4d919b22367293fc7b90ff9412e01c856720963fea93dc573008249fa825d04b21a54976319827ea3cf04ec09e81749cb314748f344e586b20be21bec37d09ca49ea72ac04924b936562388d91086e10c472a4d919b2a10a46c84d999b3210dc21c8e589b3336642198d90a50f017441d4e5588e2395220fc053083d4a162e690e2a507160c2da52818ae649fe22d8418a4f71b8c93d496f860e25ba93ec5410c2949ee3738714a4eb19142d8507f8af2130a3cad2750f29209e413907f21a549e609d9277827a05ca923c517248d49d683f8412a4e7101424552718c660342937c3c507d549b6085815ca4d7141c3fcc3b70ff106b617781aca4d302840a545ef8bde17ec2a852118e864842933c743077a143c91e90530d221a9a932c3c106260fac931c7b50f9149860c5818904f9497e27e91e2a4bb0bcc142525b84760a0a92cc403080e118a353c5f90bda154234bc6970d4e154292bc5130a2a34ba92ac5ff08d1494e27e9240a18b0ef428786f70bfe12842218719218a118a928c4fd24824134294524f89fa4904926d04d0a55492e3c0852ca493) (ReplayFast.packedGroup 6 0x2f7aa05c3b307ee514c0cd8223281a502c0b953bb83360ecc1d493bb22f20bd434380ef1f2640e480d53bb8a060ea41c492c9204e174c9dd54558712409c0a786dd05f5502ea29819b0442088c1d983f702de4ff40cd85bf0b8a1b740409179258e4dd400a801b00320aec813940b016550eea1d83168d8b0adc1d993b30d8a1afc36682f9220a05cc875813b2769514e1d983f728a351445c582ad0e92326aa28c29b05261d245ef544f80c24feaa26c38904ad4ff60cd83b3007a00ec9fe53f5a7ea3bbaa25ce531d2a080471454499ca63a541058da8a88f0e4c2798092801b00340685441a88231aa95cc51d07a63de40af83070f122164974472d8a3e1cb495c8732a88b31ac6498c9f1636510e28d83d323a204449e554419a162ce46879409879e50228c3c3a9230e406aa1fc3a902864cfc81c93bca87b0b9c1c9543b8f621dd2a1cc34d1f494fc61d9806127e201fa7c3cfa51dde07fc7c353f1834a4fc2a1bc06d22f550d61d981a501fa0bd2a19c2b70d860ce2a0fc0a9283d50c6030811ca76f0ea49db5057a5ba34cc1b19056a85f419c6ba542d8076095aa10c0cf04f9505e0d28259253a095a82bd05725ba34cca0b83d7076650841fb500b846a09f481f80bd0c32402c948542b817a18cc1415429a81235d2a13c00f023950960e9827ea847018c8d0542197c250763a482ad1ae9505e5f082931939500e2ca8640a0af415ca01819b0766504e15b82f5020205ca82bd40316ca28bc51592dd1a6634341e5941d20ae35e43a48d75281232741eb8235204e066ca099421282d504e0cd83b3046a096493c8223207e17142df85cd28264d6e37d935aa84308d4813803b0336018c0b9941f8766053c051935d05e9415ea0e92dd20ad4e2681380a3271150760cd92dd1a660ecc1fb83810706506e17a91c7204d500e96e8d33145e28ac09e83d928324b7469983d902de0ecc1fb819b145e28aca0182210456166c2e286dd22f24dd417d91e105760ae48138043282615448f585f720d600540595403a5ba34cc1ec941b046a409c01d940303364322a0dc3b325ba34cc1ec83f70e9235d414d8c9ca8330adc8bc83b327661a549ce541784561b748bc82fb05760ae4021941323d5500e10b940301015056115822300c60782850c22b2142088aa09c19b0b8a16fc36e85510b9a4782850c0632141504606790fc895700e425554098c364d0c805d00b244d4e769da855125f2073c19c51fd822a47f29c5c7b10ed94b761f492dd27160abc6ba53698d864b3a96ed2dd06ca504296ed2dd078e50241ce938b02f604eca08939d109e1d841f582af144a28a49f19368a73b04049ce5411a7164ca2a07c5192401503636e935f258d502e2fb8550a8134e2c9bc53098a1a4c22a03c23520cd4bce2fe92f2a7174e2c11a9405a0ce05e2a01c0c904f9419e1f19066a80302a412b538ba7160a5c64e53ff82120c5a9f0c09526594e2e0bd83b3073a4ce40cd92dd078e0d942e3939904560624031938b109e1d8414b83eb12c20d2c63582b7039e45e417a869501fa03dc90290ef04b14e2e0c4938b273a41ac07e80f70a8a009c87793e0a5bb0b1496e53fda04e0e2417a538b86ae0ecc0cd82b727154cb6284932ca7f7017c8bd53f98a3a42f2228c4ff08a21c2a9fbc07700f22f1a9facee703d63c3a9f1c2b727661df437d93e2a7e70f041a583eaa6ab406c7c980ef26a90c6608786b706314fc601e82f4a7df0ae407382f4a7db0e7438453eb8d3a1d0c91e53e9846a0edc300871905de0962127c13b049e0e4a833c63320cd4f9e871827ca7cb18043a192cca7c70adc3be83dd0dfa4bfa9f0c0a3204d4f7e0c7807304554ac69d192b105f54f7635081a305f54f6e301825aa4131aac90453d9a04a19f29ebc1a105e94f563558f88a74318bc9d053d38bfe1c5a9e8c39b25694f3e5c580c115e14f365838b6326062952990cd0b26062ab242dd32110b54b6e1c0838925b54f2e805815ea24b4ba4892815ea78b148431993c4a793137c2778468a78f171c33853c5819e45829e1c18d26b94f0611a83e50c624acc22385a5207d4efe31880baa77b2f7c9108bcea43f489c90f9290a777025496053618c7e4d829dcc38105e94ede80887770766140c8f792c50e164e9e1c48095274d4ed637e823907254ece1d981a70d420bda9a1c51d26854ec630c8672a75f017c041539d8766066c9ce53ad8d864dda9d5cbf526062a3a9d4cc45261e2b5a9bfd37f19354d660579358a74f174c12e53a585760bd29d1c1a70d420bea9d0c51f0e654e7e39e9096a6f7032c9bd539d85ea0bec96486872737174c38353998b8e066c1115397845a09629cac5030e1505861e78160a7274044385512f819a44ba9c8c13f057240729c7c50307524d940a4537381924dca9c6c0fd24914c7e06083cf263d4d9681c8f92a5bb05e496e934726c94e2e08082f4a71302a401353878cf61d4a97bc5092049093e1d9824f25ed4e1603681dc8faf1f5c2f5538381ee03f40135101876a44029c0c3b307120b9c12b537f81822d8a9bec10102f54dee0628026a6cb4d949bcc2af052e326a9bbc51f0e614d969b292dca6eb0e241bd82f6a6e7030c0135365a6ca4cc2939c40724e54dc6681810b16714dbe15d86848ea71d4c863536d85ee0be402481aea6d724d449c8550a6d3)))) (q (q (ReplayFast.packedGroup 6 0x52049a1534ba69651d463b52fd8202440417d82bb25f952161468c9ca9070a3458d53fda7fa2fd2a40c78906e951fe3a8947b8d460ed4a3d547d85ee15d49b64681a5ea11d42368680a8f70fdc1c09100a8f31e143b8812aa8ef088c115806320d54f861da93e0a8e3142ca385475852e0a3461147518ea205eaa38c5ff0e311d463a8874528e151ce42c878925a951c69358750a08315d4820546f951e0a3453e545587d205eaa29c5d3239f12848e74751a8a605ea0dcc1bb03721d42a29d45503aa514c9fd546d988a51a4624546b8e7e4da2a34d40f1879517e3558722a8ab07549d594538e920eaca1cc17307b20fdaa16c6c306754eae64e93ab193550a603c8c2ca84314848b0541f8e920fdaa0dc3c907a2343a383c8450bbe1c1aa09cd7928522d929fecc49160e502462253fb85360a346225365a6ca4c3a9f8c3db0e820fda990d32118294fa63bf93fca79b4f345b253e7879e0f445b3532987b64ca29e7cc4701362b629ddcadb0136312299ec135083915de25084870c5615442f7857708c54ca63a093a08d8b1b14146829316f51b165c5829f17e907560ea83650d8a0ecc994850f267a4d7c38c533d8d521b12995c52320494ca6995817aa29b169437744d7a0520faa179c51b09ad0b969948bbb055a34c20eac1d526561b14172817b0a1e0bcc9f493289037059c08a811326790b960ea932b0d8a1bdc1d989d513a20bcc11a927902f605e428783e327224074172869d057602a438c93730c0e17d49f382828d2f209440d42eb80be018c13e41d585e64cac36286f70766453493c817b02f24074819850f27760bac174815703aa093e290902483ab1bdc287824f0bea08d499a939126e6507c34b81d504f94536179932b22990bce9959338849f0ecc179824f07120ba412c42f38766096c1798156a777143c37b83b30e324f3c1c493bb28aa0bea9ddc3b305ce4eea9e7c3b30726094417b53cb8dee4b3c05d85230b3a4f6299cd33928254eee12a8156a7130adc3549178a3bf1d1c30091df07ed4d6e88e93fb00fd4d3608392e2a66b0ecc0d29400a6670ecc0d2942ca6571b143a2926b0d894ae61ec92b8a5bb168432052b98e8a0fda958c09d028d1b7614982ad19351b1636286dd07ae4532915c0a3012541ee1d492b49f47081410481ef1f453d1630c92268d931b243c246dd8d8a1b741ed934c956f0ea480d46dda5ba1b7455b836528252ade36e92dd0d8a0e0c1c083b32826066c813913f05e91b7636283ed0d8a0f641c1838107661b7436283d5156e48ac0ec933300da0f541ec907b07de4ac49e78af102123d12958c2931636517c5c54ab78d8a0f641c1838107661b7436283d5156e41ee63582931759415e3018e59894219d255bc6c507b20fbc1ea8ab70d8a0fbca1c86c507de0f641c081b716360d3403b81091ef24fc477c4ab7a79e2bc45f18e5902122adc3cb8f4b060e3d3a55bd2b91ee91b760cd941a8d8b1b7436281788dbb2adc9e592dd0d8a27444ea86dd046a0ecc09e90570b424ac49ad92e30a76069c771806d02f6096412b938920f64caa82bd0610db92ade36281790dba08d483386dd046a1b1496e8d3128a60a0c09e93cb20ae4cd42d089d113aa08d41d9819b2776072412c8ab70b9a4e249d9935aa7974b7436286dd207e50845a2863f201634d29d1c3d30a3a4f2c91346c586c61b12958c6fd0b9a0b8a362c6c503121b7411a83b307ee4ac49d1819b204e072412c8173283e02bc29e854b0e921832a33c63f1f1251962d28446a7474ac41d986dd07ee1b140c4874902e604eca3286dd256205cc9d186c4a82f01dc1a68ef4a74708d49d1813b282e077c223801b0c6e4d6a9d1c3b3034e4e8ca2ac14f04ad4d6e9ad90e2a82f0ecc1fb8749031208d42a2863d282e43f489782b901ee1b7c17c52b18dba1b14a2a81c702de415c1d993bb111e08d40cd8259039607240c480cf20be1734958908925c5515636e86c5027a0ecc1fb8189046a1d24a29828328aa51969f18901055a28a2a2ac5a103be01b49715453819e1b72a0bc5410a6e0ecca0b46c586c61b12a06c4291e051b16a1083b307ee1b140cd8223281a05ca362c6dd28420ecc1fb87490e7e1b14a298be3055a35daa29d455055a514a805c3d32015514e685945316c51b1615b83390d8a50daa2acaf1175a514e1e5900aa89f3bbc0f88f0ea86f0adc19b54218dba08d4a1046dda5ba50dc63b829325ba50dc36e836517754e261c482b927114d561d49354a86f0d8c36e52c18752140c9605419a6ca4b129fec84f0e194a869508256a55f21448e846dda5ba0ecc36e89d513a25064a09819b27fa0adc0e682f502f603f495753fd8dba05e496e86dd2832504c0cd93fd286d506636e9419033608840bc93fda7fa4b744e889d502f6513c957c19b07664abaa0cd2dd0dba504e63b82931775502e9bd917a8dbb0ecca05945303365064a09819b07660fdca32822b28aa1b748bc545583365194115945502e551960cd81890766018c9fe906b0a8a05cc957d41f204e0e249575419a0ae514ca059465277605bc0c4813d111e5062a32c19b28ca50de115859b286e41aaa32c06327fa0202a31cd8f040e367aa30c4dd09c2122aa2fc077069a0424769543780d250daa2ec6a305ed516e221848aa8b313cc24542018402420aa2bc29b0526) (ReplayFast.packedGroup 6 0x336ca048cd6a80b1a7c2a853e98a060ea49f492c4a7bb097412c91dd808a47729e6d4570dba2e2a3a8c01f002202ca0eac04500860bd204cd3f91aed002600483b729164cb4004948b0a1e50149e6809902761d440bc814f076e1c6437b83e320660d949ee82f90b7a0e2415d82b902d60a0c13e824f250905469eb942701690266a4580090ea24f340bc81d501321a741ac8150813300243a8948b076e4f3499683b70a1e1a7438c817907c602640a793568333156c0cc548ba79a05eaa44c3b728fa1c62a23c2f900920bda0b5c16b204a4dcaa0cc4a709e94f369e68745001150163548008a7af005400580b4a79b49ac00453bb8042004c05853a98a3a0f4c0af53a5876e1aa42838718a5230f4c948536d8a0a11a427784c2a6a718dc01f82f4a20f441c5ef534587d6403c9fc533783ea3bba998c523019e4b8c31f8f8924c33e14a2d51e58476029485c5107a60629aa0b3c0cf220d0026004816706ca07548cad34f1ea73d4c611514d821e04245ad51478c3202f414051078c660a02864c7710f09059e1b1800882a3432415b906507ba0ed409d82f901fa03dc0a8814f220e14f49b692e702c6059c879838f2049441e01393730476511a864c3dd031249840b19436a0cb045490345db836a041c18940098012176c0ea8f8ba6624cda2edc5db07120024a0287509ea70a7c5dd4f458b764532793c85b0e4d36ce11d92248617062c0c4827e801300241da84e5061528963a482a71ae924ce1da932d0d9b04047a9463da44e0f4c28e91e48c6f0bd4a4481ae86170c2c00445dba7fa0022185c30b0ea20f5c1da83f70e7e1d240b782a71a1635dc5b193f90f1221643a7430d9a1635dc0818b6286171d441eb83b507ee1cfc0b781d5160e305462493f90f1221640d043038d6e1ca2174c2b70d421a5497f42758dfa451a119c5190e4d065613a9106821b18dc31e8550820721447a286f5079604dc806885125220c3405e87b9045a0a0a078c1150226009a04cc389012f033c9719499011701b413e400982f61d440ea83ab00120adc0ca949d25ce025c15394a31452289434382f905ee0124073927902e64dcc8fe90f3071e022a04bc2b70756311c53e91ef10aa24d449c83d7056e071c19c86ab25ce0eac1fb873f0d9a1b4c6248c3d05f20bdc11485190092039c03092ed0e42009c9b9861924b5022e1eb83ab20660be41c980fb26a500260ca808b24f20eac3a883d707ee075439f85db0c3200241538d751aee342c56b93a90de60e9c1e6813501364afc3ba824510a21ee4185872305620c0c7938db3232900262ed861907561d441eb83f70e7e07540ca949d188e312460a8a7d20ca31141e683a905d2035404c80971f164f3435180090d6e30f2004c3a9026a0f343798935126624dc49c83ab07ae098c391885510ae1ddc80891ef0f6a052438582b107120ae407885d50eca040c1199373001209f408681b506390ba60ea82e9188d176e1d5875107ae0fdc39f819503aa176c06a93bb279e4c8486482a701362b5a864c3cd03aa52743a88a7d20ca31141d48f8b279a1a8c86488550341432649a893907560f5c8f7838905720a0c08193729f174a443c18789202221643858649244d176e1d5875107ae0fdc39f81d50bb60a9c6ba8d771a164ea43ba88510e9f47446b4430d879a1474974830d02bd176e6238c49182a0ba653e92c50eea21440d0d1d1187906561d5875102830f5ca0f408b87561d441eb81d5012a022c9f8949d05d2050434385bd064618fc1414141a8320a9ca51408b83aa02541d5875107ae0fdc0d085bd064602c4a4d92610042022c0a0823b24b609f430c85c3219216840ca82a71aea35dc6858ad70de64ea41d383cd026a4afc3ba875f048a21441ba872305620c0c18682f90726372c07780d7230d065630c81e304c60b1462389371266312460a8a7d20ca3114a0c86f3258a0f3409a83a90eea1dfc3af8851109e1c8c385867b0d6a194c2ed85d50e9a14d431b878d0e9e15440ca8375034617141818f8aa193198431681a32191170e37d93448b7b010c02282fa834302541d5875103aa1a1ca509419054e528c17494a503410ba61c4823b0162010c9eb41a1816e0eac1eb83f7034208ac11086670b7a170c330818905061744191801300864e942a841a187ae0eac0c382e90af2068419180b1050600840a0948b0c5952961eb803b064602c4319925aa94735d49b28ad6a833311ca0c8a7ca9430eac3a883d707ee0754a4fc749293b52745bd82a717bd527614f82ad18895266a4c8282a9370c8c05880150476496ca4cc27d0b42077aa4bc07716f55256287813b24764f2c2e680baa8271a7439b923c8e2f142c38b85f327954e3628683b527191d460ea949528261d441b18178a92b1d44a49c36302f551fe35491008ea307543a893fb28fd52463c2948d8ee204baa3fc1d517ea1d441538c9a8ea351fc39e875093ff27fc5018026a7fb1a8c8804f53a9123d4c17a47518ea207549fe941382de4d2a9fec1d5291a4ff41469490a7cf4f9ca0954918ea20ed42729444a91b52340bc548f9636327c9fc8c6aa24b14741e99124a91b1d24a3f5485a90a311aa45c6fb0725449680688512249522617a857905f151fe0ea947f2695521e037811c8aef110c25084870c4a15da8fec3df23f94c4e15b9312a8eb)) (q (ReplayFast.packedGroup 6 0x1474948815f017a041c9bbd37721e54f3e1f086c3275b1cfc39853ab87c24eb29bbc38925cd4c861f086c30e7e4dda081c10302e54afea4687789bcf1cf49b44db186920d3c6744a25875252aa121c09528a5040e081817a834312a425382c28207040c0d08ad9279e2894686800919b20acc1b383a1026a311c6f38d751b620d2407a8c9d028a42c43ba87791af21eb437a83cd05b2090c3dc4de7854e311a6d8c3c9188e08bc66c82b3074204d41a480f5028a1dd43dc8db1107a379a512cc47144a0d9c9909484a30f071c0b341a18206068495f8749230e0d9c14693fb27554afe0d0810306ce4c8495f946ea67b00fc142532187b24c8295fc1030342461ca358367267a171c1468c9f19261464987877510a24afc9b285d30d0e50fc338533d820606848c3828d2755461e1b38a7d230e4cf49fdc6d527bf071c20791cd24694cf63a48c4528d631240048c0717ea0d1c3ba885128d1461e1ec918717ea4c861fb837906f64b9c8e6c16321e5461ea358c490012301c53e83a10a0604d437983d907a2461c2e383f706f20d1c07a87750ef21dfc61e88510ee21eb44278519264250a409982c923994c8628c870d0ba619c430c87290d560cec08394290259473642883d10f7209a439486ab06761bbc0838687025a4f7c17051878012301c1a3877510a251b20d0c1032642461c5fa81a10e924fea0d0cc1517ea0f240048c07056629f41a383490eea21443d881a1259e1aac8e68c3ca30f4c840049187051a316a8c3d321230e0a346355187a642461c1468a8ea30f0acc9908367267a0d249d585c7230d4c8699094af182952c697180cf020e09f40da8312a95f00246038a7d068e0d2407a87790ee230f4087812e83430684624532186ce4c84a5854a180f204b2990d32128cf1cfc82d542b854e4d9a990c3672642519c3a4942aa93f0f3435b90f923a1519ea66942b854e2b5a990c3672856533c1a49320a87f1bbc30c86ab0e4150ae1b383d9287e0fdc1bd9067285550fe3a4942ba61e1d7c09a83a70de60a9c6858d7705660f34a57919584860dd28c3d30f0ef21dc407a94af031e08ac0398132a20f1d0496548ff81ea0b720bbc22d20cd040e0b9919502062f84535850316f649043ba800907b2519c1ae94a102ee2f8c9df949c82ef2e745d682b314d61bcc1d08135079a1ee411680968207040c47f8176820705ec08183df17c22deca3383f706f61b148339106a05f1a1c37748ffa05e040c5f0816b16f6519c5358b7b261e1dd480683d507ee0dec362910715e20f54a1594b882d729ac0b9850300122e748f1877f109e1dd442883ad0746240447f83d507ee1c2c2e9874928d62f7ca1f8be30a0a461c11a9031015a029c0b59065004e044c36a833a82d704f41c582bd02d6532a8c3cb8b281e2f5a817c103205e05cc8c383d5293e0fdc1bd90672939527e8c3949ea96352c4a67c749299b526ca17c37b20cd461e0b9902f230e0ab411a942ea30f40bc0b982ad230d532e01381d104f95326195827ca30f5324a038ad706a24d348c354c9846a0024a63d06719ad530e2b781b0a97f0afca5ec6930ac152de3a0905aa85750ac94854b3a01a21448928389243d528e11a882d10aa1e0c90f518780ee03d48c342db831e0b6a817d02f2799525e1168764a8cb174c235502fa05e1b12a0fc115245140be08183d5075a507a186c603239d040e0bd830d14d62f84081837b072a0ddc1d683f3294252745bd930f0eea04d43798bad00122e74159902f17c60f343dc8349048652ba186c30d02f5514620a857c861b040c1d6830d053e29f2186c103075a0c34a5143478a06478a186c103075a0fcc186834700120a7ca4b502fa56618c4a32902e861b002414f8c0682070024a5b830d173a2f845d68a6b07460acc37981350a0652cc0818bbb068a0f04a0e87c50f8e1ee43bb9011045a4cfc987901b258a3e4c385945116f5040e5f08a6b07ae519c5bd82350206025c578546797c21d24883410380122e741d18bad2976040ca338be2a9670c3453594b329415146077809528a152ce5d68b8b07922f8428181350de600245ce82b3074652cc07a94b5a3c61dd43bc877f0f721eb4427822d2985514634385d329690c36186817aa83b0f041f5482d8752140c3bb901110590c36a5b941d296e0c343a482ad1a15487e1e9921e861b52dca2894bd061a1d241eb94bf293953163bc877f0f5a213ca61c2d90e16063c2e98258861b1d2418682ad15ad0c363a4949d0e920e8c1eb94bb061a519e11a9466861b0ab418654c1a0f640e4910530d87964c32a5ec3d700122a84a5e8b290e92335c9818c07297f08d404b54bd87520f5c004874919ae4c0c60382352976040c66d9467a8ce18fc81f54bb8752140c3ba8845105b4b14416870aa8a305eca2894b7a96e526c0bd54b9a0b62f8aa5bd439267152d69b6825f082e10540d854b380122e741a48baca9530f8c04b51b9a3723be2a4bd497295152be1d194af261d52c60048aa1180e4c0c66b51bf809a46faa57c0f5295b1de43d682d8a9571ddc808901b05aa3e4aa54c0f51df23d948b494a7807a005c08254a58222146c18b91fb02bd528e14f8c14a94300245ce8b7b17162f845d68a6b05664cf611783a7261e0f24379933ca9370f5c1fb548b909a1d7c8f15457801e005c03f54278012) (q (ReplayFast.packedGroup 6 0x5ac5d694c785665382a5dc5c70c021d0c33854b181de0b629a2c3d326894b662e394d5038e0f749fd941904464b6431388c9033e154497c943f857e0ce2a0cc1c707ba402a13cc23504f2072c1609204a7f7071c1ee903e9e4f0f1c79350f9879a0c0c35b810f21f149961599264a53702041105265868a4992445c88b02f50b0637d82c1072540f61af903ca43f007400780b2a07b4be407892349117222c0b9501ba01a214490f488b8206085480d83ad00122a841eb8235296a1da456c8ad70746537c55683cd05660d244458ac7244221143d894b091170eb4445888f207a506280dc21502060eb41eb94b52035411e1d686010e8e141c829501b846a002480d904719b2331c1d4907b0efe213c91094c6a08f406c82383a1256a50fc6af504787420eb41eb87690efe213c3ba885129be4a6c1e686f5208e40c4947819d21ea02cc87e8015003a18643938511023a05b294dccfb1a164884686501b875a002480d8cd929762144a6f8cad23a2333a80dc3ad207a08d49fd929b012a095c0c383a101ea406ca71529b87424a6aa72c6190e41538e5179418a7f70eb481e93fb079a537c4d589ad2833141409e8521019e110c87e810d0df65062a70c34905b1411e3bf884f0eea0e8409a83d70ba6537c9ca8d0d25c6033c1598349020e411aa6fc235019e43ca9fdc3ad29a24fec067877510a20e8409a83d70dea43f430c87270a2214640b681071a060acc1a49046a7f70d9c9fd43038a320c0a10ac21502e5537633c84790ce1536e1d19220a9b30d3c26b91e2a9af1a5c2f554d5830e062411154d388f245eaa66d379053634c210ac21502f5137e26f8cd6a98b1d14934c35d07ed085610a926917c2040c1d6874528a549a610a8be31716040c1d694c5175a00245ce82b314d6140c37a83d1074204d49348102a98b08540b5c35d02d6040a10ac3d902060eb410a94b58e8a4ae22b0c19d015a096a10ac103075a0f6410a85610ed31d2495c45618012316c14d8cd6842b08542b08768a92f00ec0594769951e1d2414d8ad68ac30854081856128360e8409a83ad296a1bd43b48c9d292e31aaa5ac3a1026a35e468786f3292f140c159926981ea0d24a5a47698e921da4934933d86923432934ca2510aa0d2493447698ed24cf2a37c10f293d1da6a0d85030742478c3bf884f0e16174c3bc87ad0eea214407a86f50ed2096c0c782d9056649a6685940f1a051da607a83ad0742025414d8d0b28de0acca4b46c5857a0cea2b0c2150e9249a410a87490d8a0f6408183ad06b60e8409e94c5193a25744b08c9b0a0628948f187690efe213c7c9870b24421a1c2e98c8b0ac2025405680a701e214144b0895d027a1484221917b2816533405e82bd0952038c19d84f50ca6049c3698e06a99b1274641456184b609740cf838904724be42b0939ca98b4cf451288550a060f4437a83a1026a478c3ba877f109e3e4c16487b9053609a439385191ad11b1608186c50429525e11692728d8b1d243629269993e0a6c6bb46c587421b143ba9269193a50fe07a901aa4d31b143ba83a10f521bd41d6813507a250fc1a380f5028a0b649348095031e2154a4b8256a87f4cf442287750742406c1658f928d8b14841d6835b074204f442886c5193a258464d850301ea478c3bc877f0f5a213c38592210ba6322c282844319261464a1f927305b20e241c7818f23fa13d412d84a9015a43baa1fc36d0c921c9a362c8510dea0f641d6835b074204d41e886c50f7208b499e93f781ea49ca99ec29b1ae949ce1d08503298a406a362c2b10d8a1aac19d81070e4649a66ba940f1ad51c8e07a83a1257e406a362c3d10e4a1c8c28c861b1ad1085608183d9075a4ae2081c1030d8a085439b905a842b05ec0b98009042a301c08186c516f649a460a834914fa03d462483cd05660f5c37a83a1026a4b8c0678107208e1db43ba812b01b60512934c3b10e8a532a3a7c74f1aed370e1e083c71a1d0cce6e18332a3e3100c20393bb23e1370e28594cc91ff0d14685471784464cf411446858c320a1a26fc34f1a6108560bd81030e8a1b1408183b1042a5344535421582e6040c1d886c500121c5c9e980b729a60ec4a4d83d70dee04f4819809b074a4a6c3bc87ad24d2370c1b683430a424b8c83380cf0c66059c1c492730396085433886a709be1a1c47f44df8e2a137c27086851f0a122a934c3a501364a6c3bc8771068603d4971810727ee04aa6e1c09b1b860ec41d2809b25361de43b887752996526c1a1813525c6419c083822d0f720acc67980f500f204aa38bc3a50d8a0f5c08183b100121c5c153949d29960fdc66b8d5d1a160d0c93482b30ef203d4a1f50478f621ee4189822d036a09f238bc3d70dee0ec409e903301360e94004850b0e2e1c5434382a7293a532c1fb8cd71aee342c1a186f5079a51bc07a8373208e0512a69cb9d29a30f5c95c54cd8c0a1a6438854cb87aa52e61ad83f68b3316642a846c58d8a05ca16dc68705b552be28585ff08cd52ae34d8710a91b1cdc9b446c58d8a05eaa42c5d321694ae61b383f68f471eb43d146c58d8a040c1b383b12571506ea0d8c6b079a327aa37c1351a1603d4159946d883a0512a1fc7ad05ba1a1ca1f54698762514e34d943f8a0e1c52a14c3dd038e0d6ca14878910b24ba491386ab0c3248c2a14c35b07a6) (ReplayFast.packedGroup 6 0x342c15983cd27ee2b5c0b78b630132402c0848785036a53aa728c16b27990c0e1e683029b630f449a14d2191fe0eb4a2948ff82d65272423c3dd29651ecea3c815e8e9f0f54934432987620f54a62416b83c605aa13cc4b108d105ae0b5930704f205ac004874f055e0ca23a7c16b04f20abc0048cd71a160e5ca0e87c510a21d3a394c3b9015e4d6412b80ef031e0b62313c3e902f1137e15e942684f309e41af816b0c4e0abc1f4800909bd189e15781c707ba0f1c1f4800919ae0e5c1f587c510a23e2c80593fb16c61864a2f93de8be306048c081be865323fc66b4279a6f205aa0f0c39d0e1505ae9bf81e1012e0ca40b58ce91a6a0d0c00494ef197105ae2e389d113aa00242f8816b247a48ec933860103961c5a0b5c5f10c6617c42e389d113aa19c43138179077204ec1f1905f207e09e40b592de8c4f171c33881790b8e419c0b393c5047a072c30a853b0ae21b2c37745f1a7ce34d40048cb919d20acc6d885f10c32189a2f8c0091a66171c338934b0772180c69084ff19d232e46d88c770566189c28482690be1189e87c8d288be3174c1d182b3079a1bd413685f10dde1a1c38688451ca21ee22f8c2b30d56505418a818f25561ecc0ab87ab296111b62d1884686530d7c9bf85c703c227444ea8d3500120ca40e383dd0452088c01f846d046a4fec0cf827d0c4e4b64061903c88db171c1af81c70452088c01f81b30aea1ca2194d37f03c2025c0bc934b07720d7c2e389d113aa04ec19485f10bfa4be4377846d057e48140e7822904460cf481dc03f219511b61ef835f13a22754349939c86530f7c1af85c7027619c433c903b276a0ca4377850908d90ca61ef92f9033e0ca4a69503b87120afc12c819f25e911b61ef93b50a4218ac236867f214215441c4903aa1430d7c33f869f273907860f080969cab0f2c1e98d0e8e5318cc3384681845e0e7c3b2431d81de4d02170c603263507861d7800906ce171c0f093d30a1e48f491d860105c2055c72a822b062f088c01e91da85c3171c95593d722ca08aa0f0c3af02de532ca68941b0012078466d8d79193e2d9c68786f307460b3e961813729e107860f083670b8e53541d78769070e0e0ca6594d100120b843779415033e1a0495582cf26810b7e159834927fd0b3e0f083af299653442e383670ed20e0c1c394d505c21bbca0a819f0d02180c2e9818f0d5605bca0d800901de0c5ca4787830f0a1dc43da82cf195a33048a694a0859f40443d582df059e01cc11481b50e520acc8a6831c8e5301e467942cf8e5242841678132a1430acc3d594e08e53340c085812c862f2ca45b28b3907460d2415982d90f521ec48a683168d0304ec12e86710cf2055423a90250d010b860f083670b8e53541d78769070e0e0ca6594d1288a0b84394436b87461c32170c009075e0d9c2e387690706142485092ab0976055a16fc36b05c20b7c1d1933c86d70dac1598d0d242633ea850c2570456088c05491da8e5304ec12e86710cf20554236948308ea19fa0f0c3af02de532ca68941b001207846248cdb1af2327c5b38d0f074e08bc37992c3026e0a16159948083c30d9c1d7816f29965344a0d85c70012510428e948f0f12216414286ef0d561ca430c86710a8250540d9800b007e078411445418a6e15d4a3b4285875e532ca6883670b8e0024a228285214218542a094770a124aac72a8156a14314342e38367075e5344a6584a10cee12ec0ab92ab2141523ea0d9343291d0a1628483af299653441b385c7288a19e433894d50ed20e1c09d80092906150ca3b8e55050a01140ab5483a5ea11d481254458a6e15e4a3b5441a9062c1aa13c35f25cd4dfe9bf809727cf0ef4a29537f812e53340bc8097075e4f9c1d794d1075e532c9bf829b28894dfea1383af2996510415983a328361bcc6bb8c9b26fe2d8c94881370f061e243b2885904d2489a9f3d3e729a23272a13c0091652509c62d54f1856604241a494ed8f061e143b287b504ca0c4aa66c00902de32e4a7694cd046a34d406790f319d236c4a77c2b328de34a2a76c16f1f154aee1dd92baa9d71ed418954e987760e4aa73c35f0671538e9bc94cda99a31daa6fc19f0445514634f9450a877095c2e685f58aea1832081c01f0032034204bc17b02e6040c2fa9361012d17d60b9943b012e040c28385f4a7970d2418b45f5875a0f6c37c813d20661cec91685f5279550ee0b994df14d62f842818009173a2e2c04b8103075a538c5d683c905660f6c39f92cf07ee2f5c355834323c6043ca1d54e3a8d6025aa6fc097020653061d68214a95b174c12d51c987924722269c3a1026a1ea43d787b90ebe134c8f1441d8566107299fc393031e0ac495cc3a101ea52b48f1527387525302445c043020908561ed873f2571025e04b817a82d706749b94097812e08540818be3075a0f5ca5a800919b605cc6bc83ad15b608d407a94df1a1e0acc1a49272812f040c10a82350012222c5358b9d074205ac04b8af129ce2eeca71933f0eea1ddc3e3901b07ba2eb41a2c3452839539e04b8af1020600245ce8a6b074208d41eb94e3267e406c3ba4097812e05eaa71c3bb0c164f74212409782060f8c1dd8235298a025aa51c3d7075a528a0b5c17b11162f8410a8103075a29ac2818009173a0e8411a80f523c61de43bf87ad109e4e542e98259031e))))) (q (q (q (ReplayFast.packedGroup 6 0x39da751cea3213a39d2751c585213a445475186df1d4d54d6724927b1c8954cea998dcf1b924a1c6ec5533a1a21f3c84d8e37203e38ba8cbce711cbe10ac6cf50cd8ab2155c732480b9016433202ac05503e209ac8cb55318e920d8ca4d552f8926177494a552d8ab210a4886552b8b0e16d2210c05b098e1082a94c2d50ea5465e2c39196a9930e24a645527a5c242dca0e55258c36208aa91c49f01824adaa90c3a70bbe4a5295bc51709f64ada9d6c3db2759477608490bd06925242842c44321094396016855f22ad3e1e17791dc83cf3e1c0f981e71dcd209e2c990e49027114c01988271025547e282846890b7216c901551d8a2a47a49014d41893612546a04315862a335aa8dc38307ed54661d88712aa2f04241e5937ea5f70ecc0cd92fa8fe7140c29287f31f2551963ff877720224b14946809528c9452655b914902bd51be8f1914925a94b6e159946e85770aec08692daaa2b1d1491654f18d3a53c2199c7371f164b3c2f98332aa270ec43a393d2aa2347ec3e654698e8a51a2a87c3e50e5d543691390a9a15214b2a85c5ff2a131d0c7c555078e864aeaa82c5ff216917462f985d08d4b18143528718a1f71bd411790fb240150ce1e892d0a7bf0d6c9ef539986b250ca958c50125614d8e1b293988f530eec3d4526d89f64d8a01ac03524d9497e1d0925e9b67031c6d9479980ba1e62969c3d325a547ae18591eaa487147492150238b7e408a94ac4fb252948a60379228aa070ed49c193c305f954061e68c6289af0e6c26b42c1827e0b02a7fc3d1115953be28a94ef0a514c5e98b87fca9fb0f1c1e183c118e153ee1d38708a9f313ec27e889aa9ef0e749c944d789ae052aa7ac5150a2e144c5b054f389d6120aa1bc4b92691507e25b82f8a58703049615395a072483a9b7c3c525a94c1e0369104a3c31ddc9628095076609741c491ee82c303040b0508d81ae035406c8eba9d63454c17a493381c2037c75844ef802a002c05844e7a72a14aa272c5a70aa1138684693070a4213941d984e10cba1994315862528f21bac3a486df0daa478427781a709ce120c9b784070aa11386983852109ca0ecc36f86eb0e92458427084ef9e4a4df449982f907020ae42774ef39de210a477953fda2623e7a93ec6a1034e15f2499c2b707be507ca1b44e58a424c1c49986610cca1d2435186eb09ca185c42984e726fa49f2499c521260e45843a486a30dd624cc270c48b26fa1382499c6eb0dce1d2498384e59e4a08a40bd83b5126613949fe838109df521c8bd44e189de138493ed27d098553c61db8718a3d347a442c54efa3f21ff2a75c28d1851538e28a9202a99b0a5ca62c2a317f552e61c0837705ed076e0ed81dd07be04548bd5479830e51e2a59c50f0e3152c61e388228b7b16f487a54ab880a529627584f30901527627d84f917a54c1e3a4930702f1525624a849b15754ff600782b901f618da983c0cb018a148409e86eb02d21d24351817b076a4ff4284932d07120e2c2de9025260d4cb61da932ca91f01e40985313827a4c4aa31d463040a082472348e591e20a5c472548384b2011405954818736052aa3cc18b04b1517e9078b1ea88b15d430a54418f7e1aea923c3d3248d506e2b5856f05ed501655c809d1a4d500646f82a311dd4b7e26e92dea5a314549684fa39f4650040f882071dd150067d18eed03da3bda9ffc50b08c54fde1da93c305f20bdc0c39382a7b3143423153d7852e0a8c48b53bd830e4ef293ec7a105f53fc62ba8ff0a48b14dc93e415d8a2e49140ae41d583aa02ca9e6c4fb09fa13e456553bd831208829cec39d07d54e563c0815ea6ff145c922815ea6e300fc9d7516b8df20adc8b540ed82c603b29aec4fb09f22d5a9acc4fb27d94d0e1468c74a67b13ec27c8d24a677126c6a15317a01a42f2983d03326ba0e4a975c60309424c5a96fc4e109014b0e1e79246a4d32304454920f11ad47b61e491eca3f71f0c296443b80f2126c21d5037802a4cea132c3cf026e0992349c69328093e2e28394aa9ca30f1c1e28b66862b0d445ef42e587521ddc80892c5272a0254a564285a40240dc91042718a02478a132d00d0f621ee40ad82710625026604c826520b64f32132ce511f16025c09d80990df2416c28f94e31f2e0ebc1ed83f70c6a18e4819873106860d84355926904ca0a6c62d8b1b18d60acc1728c9284cb326c5b18d0b19ae0a1413283c925860acc8fd8314850b326c5b18d751a16335c1e481370de60e8c14292c29ca302641f080971ca24b661d794b8a29b45349b852698a1e4f62933c35b06c20b0a47fc10311fe1542006c05f001a020291ec35f038e103c87952138aea06ca8c0c3af042942867ce81b30aea118a81ec19d28013e2e04c809702de394682d94e29a430f9c09d86f9077a40cca4a4683a6d20472197c32f0d051b760d880170a760b0a04bc0970132416c36e48ffa1d6008406847a98c0e1a64389468381d61a0c16142e587965292088c111293d05ae1dc9358813302646bb816b055a2f8a04cc16b0012026466b82ad173902660b5809905c91ca628483b901524baa04cc8ff075a514c04c88ff02d6348472883ad07ae0fdc1a1816f0e9e0ab411a8be115e22eb41d1901b05661ea442287292779348604c82ad012d0266690816b17be0d446ba88ff075a394411a83d70e9e) (ReplayFast.packedGroup 6 0x376c02881e3227e00c440b858d2136398c6e6847d226e395a6edd13f00621f7440c9051219a452a3eed0cd03c654aa230c55922ae410ca95403180a2078c2c6803108c203847414461806244fc63281e312aa167406d91a90fba448c95484611bb64aac8888db89bb7444474044618af61bf437b82ef03363a6c6e084610c291f7689f805100621f746ed51a981c23a1a6edcc650b3e0384735403183c601442c6913f2136319406d8ddb0b3e00c423c8dce806344fc02887dd0061376e2bd84111b7d00c60f180510b1a3194026913f12aa086c89180310b3a4a0474c4031a24601442c6909b18ca15ec37e86f72352167c6ed80310cbe4a9a8d4d17f1d31448e32990c49bb74aa463285a908f212dc6ed5021a04239c42399274a04346a481091231d1d44fe4aa821b236244fc7034fd79fae4a0412e51b58dd63a5289fc367043601646cf80db1b76048c89f8df0a36325541af821b00b2367c1c7838701ae46c46ea91b504fd46c606b91b0a4eb035c6ea51b581c211e473f51b18f2e37528a8c0db1b7544f62bd80db1b7610440708e7e92ab01644aa8228a24711e46ea51179f0a465a874c6d51d2937d682890e492ab16fc4aa4de5837a39ea4aac1870ade16646f286fd0df631942a889550dce39ea4aac3870df20e2c874842b0db20ce44aa89f713421adc4f649559c76078c1c783870b8e37d413f8ea504da2552874c6e71cd137966f280591b3e439e3738da88b331bf437d84050b31438621880530fb940ee2ac8e03886e452a6fbd12122a137d637e86f90c82098c80a4de580b216ac1144de188a6434a6e3c4731bad32ae7188e2d22fe38d2555c051105520fe2cf8c65222d20de2388da28b23014420286fd0df61be40c38c650aa2154c2c8872b0d9646d4707472b824e381a2c8c6fb0df216443658e928b231bec37c84370d96399a20cc431086e395a10cd0d12315083e2aa9274837b39a42158da880b3078c107821900b206f481d8419067e20dc63284b90b22390c8918e028b230cfc41b84b7085a20fc1c5859d2a6a0e1c19b86d50b22205c3e78aab1c56392c395858c955738fc02e88070b1a382a41bd0e70852371a3cec4bb1bd5164637d86f90d961b542ce85910b61106681d81bd00b2086410781e30dfa1bdc8709535083243a441b879d1c8638bc7018e57227a15643cd87cf20a2205c2d886430ca639cc2ba860d08be112c6db803308251e762148e011c5a390489e8305098e1e7409287bf1bd61aec25d867b1cc920de73c84291ccd106601f837f071615ec20c84b709720be40d9816b106e393c70781251bed20de1bf838b05f20e1c19b88371c5637fc7218de90622131c65580f5155520dea9a88371bfa38bc6f28e390612131c16a8caa906f0c1c6fa8e0d1bc2380c2ab82d50cf620dc8094df5a27a1e743df8df5098e448e0928dec9beb0c1c37b81251a0e32ac35d86891be9445e2388e5aa1d343a421684331cad43a673584291cb5439e36a8e7a9b8f1b54734483f8aaa155c8668e8524f63a6a2c8c64d1d4d06f681d821d041e38cc10c8e471c0e0c141c3838f03c600fc8708e7107160cdc403919904fa375413584eb02da2c443cf87e10b26017487440598432083c10e81e3070e0e2c2c887cf1b8e391c71980591c0e06f4738833f1d260ce441f90aa837b371c10e8591041e44dc719405980b2201c182858d1ce206f488b8e8e9b8f164486887cf0432078c81d90e72136161c8918dff1b8e46c47078307202606fc701826d08fa382a8d8c33f1f36380a891c58722c6448c727833f1f36390a873c20f207616448688dfd21c254d4717805b21cd438601f90e0a287168c365472b9c8601747154591902e0864107821d03c61cac7238e330b2239c48a1821d041e078c10c88170e5638cc2c88e71202a087474985911ce2083c71981e30df61be41368e8f0b3a420482cc3010d95319637e86fb030e100c2bd85508be311342064591843a164419f8e928b230874107821918ca397c1fd84051c66391c0f186fd0df60e1c1c581870d5616441838339107e15442a985750af23a34748867b0be24164747511784d611f46ea505980ca422a2f8c26d0b9617c241fce33060e0e3c1c3859f107d31962028e331c8e1bf41c784f30df60e44275838709c60e2c0c3857b08da154474983390b3e0c1c41fc27f1d1e09b4632472b807e1bf427986fb072213ac27181870e56101441f857b08da15442bf859f250620bc298909d0cae3a649408e82907f1bf41c783870df220fc7158e410b0e46148478e4b0c86195c2cf864120de391241fc4050dfa1bec0c3883f0aa215fc2cf9117213a398a751ce99230a398241fc5750af220fc2c38e351c72194c82c483f905e445474d472b871e0e1c751883f2a6a1cac131827d2a6e38bc7168559236211e47185537a22a405473b86df1cf51caea9a872b1c8638ac72085592362391423c90211b9554d62c285871c5d1cae37e86f9105e54d42ce86410c86423c730872b1cd154d688a95352a6e3aa436f8eaeaa6f0c1ca9585592102395aa9ace2f2a5a38b241fc03f0dfa1bec0c384030af615442bf859d107e38ac4178e350a6249ec32b8e30a507393c94185550a62195ca9a483faa6e017441f8e4f096e4aa4726483f905e445425b84191d363aa422d883f0cae3a12a9bd115096e)) (q (ReplayFast.packedGroup 6 0x23d42a8859b04fe439e6e38e3e9f1f07bc71f4de5806215bc2598cab1bca19b47534de5827200c41c783871f2a09fc71b81ef170e0a6c5e44dc784da2e1a655c03121ce4dc4275841b006215bca2c84b38b2a12ca231c03109e6138c2328e6f08c504e632581391b8e32ac3738de49b8f12e4655803109c613c46e391bf2165371e1bf838b0d464a4a655ccab0c9604e48cb8d9f1ce210bc6c2cd851cfd106620c8d970852364a655c1390c961b846558d97085236146c94cab8272192c37084370862361472b46e1a1ba366c2188e6a8c9700c4043420d89d6516209cc1391bb6192a0d5c031071e0dfc0d581b10aea097209cc20d042204e472f8211227904e610684390dc20824018837f0716061c88a91bb0af646fc63287a1048213942bf859f089632ac09c84b9096e0be43758ea6827331942bf8f8f00a21e8422580312376090440c881709d21f3c09c8dc71faf172c32285ea9b8f106c7eb917f1b8d32ae6558e370b961914a6b820ea22b396c88a8f251c5944562c384711cc63e3c40b87cf02724452370c20d0dc2370686686df1cd11b8601891bf0d461b82325c20d042200c46cf8d93237e192c2ab86a31b49192e0c3820d1b2615ec2728d8d18ca167c6d184eb080a138c37e84f3072211b46d382111b3e192c6c28d9a8c9731942bf8031237e0b1432584b71b4a19ec34790f1103207c42d84d8580621f748dd420d830e1bec37e84051b8215442cf857f09ca083421984370ab2376c6cd8d8d1b4611cc6c2864d03e2448484d50e99b4636341c7838704fe07c48744ddb8062446a6e0c20d086610dc0188dc12236366a6e0c5790aea15641fd8387071611cc6e0804f00de01c40328d891b1a36846d28d850b0e11c46d185cb04e6376c6d386db066e01626edc1810cf60c4429a81c5a33607126e0c537213108360188211041a166688d8d9e8423061c2b78598841b10d420580311cfe08341088dc11bb543a61368b829bb7381c36d8e9322de38cc188838f070e11c42398e8f050e3754139807d1705370636d8031071e0e1c1c58341082341bc7b542118db63a4c3728e910cf6158c1fd840b006201bc855846f211615fc2398e331d1e37540c0805104e6084418081c50f361f642e58e8d1cde034c6dd421189c613c484484c2841b01cc018838f070e0e2c7239137222e01bc8558e932116169c91484731d1e38cc1438dd503e60c1c1398b8280b31bec37c9142806300c4792820d082200c410880591b2e39c421c84371cd6376c72b45f18cca39ea106cdc1082208347358031042239c42f886fd0dee036c6db90e90c86194c739857508be1832874c20d082200c42f882111ce243a40f19132841b061c01884e50aea169c8748dc10be208340f190ab225644e48919132a27300c4108820d0be2169c85591378e56391a899cdaf0a6144ae72281271c09448e329864d08e23a62874d0e90be21044018820d1cae39042d381272156380288ac4731b9943a66e084110062061c2bd84e51bb639aa84ece911cbe3a4c6f8867b2a513f9620280e7004e0e3c27991050c26031489d44e58dfa1bec20284e49b8303842f8c4110062084402c81e30dfa1bec0c38d9f1b2e10142d38c650aa2364c2a985751b42194c2988819102e41444148dc11b4611c42f84dc19b3e36843298d930b02172c6e085f18be2366a6e0c47323063612208cfe50062084402c84111b3e16140f18dc10fc2207488a8da50dbe36a26e0c1870df61bf46e08059006210441088d9f1fca42746c490e90aa200948c5805710823612874c1cb039e16846d1901f0f2e361284ecfe50062084402c84111b3e016c8c54dc18062084402c84111b3e42746c98fe503c614dc8748dc0a223175c00187d8a1d31614003509d8062106c37e84f30df613ac201857b21c612046edc031041a0dfc1c58dda9fcb00c410880590822367c20d820d06fe0e2c21490dd1b26376c6cd4e038972507a6edc4b709720be4888479da1d23a4a208c411006208441068e4701b6035c09481271b7637546f88e0702c6471a208c03103c61bf437d858508621044201857b21c6438437e86f7227214c43218657213a3a0c9538e98882300c410681e308220c6c720441180a6078c88f84111cca04a43ce49558df61be42d283350d9510460f184310b0a014c899403180b2078c4aa913f006236342088e2d086e1b9471c86db1c764aa46d7c81920a240ea208c03100b236342bd80e11c62104406d8dae9b8301640f18c65223e364a06fc0df1b0500c6018805912aa1bac6d444978852431a018d13f0062125c21880512255125e01887cf102e44fc2c3895503c61b9424b8c651b82376c1b291109b8315542ab8e9b01b61f546e04ddb9bb610e47f24ddb9cd6167c7c78e82892f255437280310f9e205c3cd9051227e078c8668e03092e10e421b8e5a892f161c2d984970cae396a24bc5870b6601440169297092e39ac41d80d71bb63a0a701c9550dca00c43e788170f36414489f8587219a380c86681e31cae11c47c78e628063014489f895503c600c421c843708620d948914fd7a13616347eb5123a13616347eb91111cae11c473151118fba3e727ebce831cd6376e23e8dd08fbb01341c7837f1fad1b862aa85571d3645fc7424031a27e25540f180310fba1b84734802d08c11f7689f80310fba) (q (ReplayFast.packedGroup 6 0x360a2dad11f1b7516a620d94a48aa700146f7846309c613c426185790dc61b946f88de90dfa1bdc2c285531b5641b432186510c1a37ca2a9c559027200c47378df3089a442c41744c5800e447a002c5a9098a0014246813900621bdc37c85530b6a1b54727820b03ea369c3788e3a8b6b2f2c5e68bc709f6145429287fd0ffe214480892030e4a1c845da83690e1619143a48bc88aa716a42628cab1ca6154c0fa94490de238fa2a9c5a90aa6131473485570b0a1a1c002813900621bdc37c838b0b6a2f2c5e68bc71032205c27d943325a241448688b87079a0f4c51b871f174e2bac0248da920ca02022d4c00519561e722a9c0051956154c74886d11d25154e2a985591b81154e26280310d1a206440b90510f9e43443818e4d1cca154c38f8da50b52383440387011c711c7e2c28f9e8e07434400281390062061c2bc87030e3e399c2d2d0d10dfa1bec47a85510b4a3e6c716471f8272455c000918a8d1b161426281390d1a16d4381c4c5000a1c0c3688e4e8e0700c410581f50e061c760438d8c8e071bc43688da68de300c4380468d827239342da8553841607d46d291d91c71131600286db0dd63aba20fc4e309e2130a002c41f000a13143758e68898b131465586430aa600c42d486e50b1e0ff427184f10d1a20e4261468d8ab204e401885370aea3b8c2068da51d3638e48a59043218910362ac867b0b5e206482890f12076455c206868d22223682262ccab0c86154c01885a90dca163c1fe84e309e23a446cf85630cf61bc43e984c3107214dc2ba8ee31d1a38cc0c0874d0b96131474746f18ac604e48a54553a36a04e42c780310ab216bc40c881720a24344407903b010e362220fccab0aa6001420f84c58cca3a5220fc553195600c400284c50de21c742d48d9f02723a3c74a866b1d1a157c38185cb11e6107c2c783fd0d5a1ef43f08f9e883f157c2c7841f22521f7a38ece470d560e1c1c58e070676131c1848baa8e071be45e646f19956391c018946303da1c047194553898a001465585530ab2190c2c781390e0628fc2d7881721a2203c37894628e07394c2ac81390cca518c725928723b238aa2a9c6430b1e04e4018908f102e434440785531bfe16a47cf8d8e8aa704e401886f9179a04e42c78643211e205c868880f0ab228fc37885531f3e36a22a9c58f0c8604e4847881920a2205c868880f0ab228fc381871d0de212341fe866b0e3e154a378c0310b5233c22a9c139211e20642ac80310de21bdc37c8d7d1b42154c6d28e9f213e361a38fc58f0c864ff4847470380621c0c3328e0b0b5240ec6d1470380623a9c7098e3f0b523d646d480d71bbd13167208e691956397c6bf80050b1e12341fe813900621bc437b86f90cd619947308e630aaa20bc1038819102e43444078e010b52364c20f84c50aa61b7c73245538b9619ec3ec8183030a243447e89070e3e1c0a002c553000a1ae637b86f907ea1d2a002c6b9000a32ac24681390062192c37c86f728c62f245e68bcb178e13ec28a882306d2375e329929499e31c046fe46b98aa600143558cab027200c41c3838b1d1e1bac72386b90b52381c19d8cf08d73391c35583870716367c35c8e331b030ce40f990ce8d731ae46cf4a3f80ba20aa35ccf5924e916a601f911c8aa700142c78cab02723a547538e690ab2154c75086530b5e205c86884792316015c6ef4553806239bc6e280d508f2377a002c5530c9a32ac00285370aa61ae42c786ab027200c42d490cd0dde16bc40c9051107228de7568e69092e37e241cc0491ff916a620d8cab000a14dc2a986b90d5618642d4858f027200c437e86f71d3e1b947348df90ab200dc2d78819102e414486890d3101e112c709860d00da3a842298dc522ce512418d8da88d73154c35586191956106c00285a90dd632ac09c80310d721c0601f85b88d73518c3268bc88aa71aac30c8cab083600142d48537027200c474a86df0dd6391c84e8049035e06c435c871d0aa61b7c74886eb0dee1234018838f06fe3a3412e8649029e1c040bf94628e032f945ef8a6d0e0214948f087fe8d7332ac09c86ab0dbe1bac723909d1cbe3a442b1858f07fa00c441c8e8d0b96192435c4839809200c42a9ce6f1b7603546ea8069010a036c6cf400599561bf437d8187000a1544875855310721b7c74a48398dca00c465588391447004c0424553830e1bec37e855121d632ac2a981390c9a27c241cd4630c9a24122a9c031002606c416281391cbe3a4433d87531be20bb40428d9f0aa63a3473791508aa700c4039864928c62412002c575000a1924655864d1d19001665585790aea154c2c78139000a3a347308e9b0b5e206440b905121a2125c407901f1be638246eb80e7108100162e585790a7a154c2c786ab195612341fe813900621bc437b8187000a3604748867b0d721c7438f8e950dd6391c84e804910721f7c3ec8183030a28dc51187038e021c0c93f852490731aac1c3838b101e407c7038dd500ce039c882811d26e6077419c46b98cf61be451f8be70fb220e474a86b90dd60d3472340058b96163c1fe86f90b5e205c002874d1a8e1ab46a840058b1e16bc40b90d1000a462a655ccab1bca00c42b784b302720e3c1c386f9222a3e5413f8077222f2f345e4861b170d4456018856f096604e437e838f0df60e1c0c3866d00ee) (ReplayFast.packedGroup 6 0x1c47f24003800a39ac1088e7f035a3a1472d813900620154718916f00e20c9c743800321163a0a001c5830cf615641fd85cb103e206482887d90006455a02ac0051cd606b474281ab1cb6118c0d781a9083e084473f8559027200c4262881920a21c0c6dc865300aa449c6e844c5aa5607dc88c8d9a883f084473f85870ab204e46f785af218d06be1088e7f0b0e06042ac83fb080a04e401886fd09e61bec1c884eb09c6061c23688390aa23a1c6f7859f0cf6431c8028e82835b001473582111cfe101409c80310dfa13cc1c884eb09c6061c2bc84e508da1b947438e31070e0e2c722833903ea433a0d5ce5b000a39ac1088e7f0ab2118c09c803106fe1bdc1c58187035e36e424b8e8108a61c0c828881903563a142bc8e9f0bea06b48e284e517a62ddc9a98e310bbe43146cd41ab9cb6156422983fb083e391426282070355131637b8d42892f1bf437b9444883f1bac74541af9cb604e40188045221e06bc16285791d0a107c1768def0ea619ec74386d71d15107e0028e6b042239fc0188045035e15e47428e6f1d02396c2ac83fb08c604e437b85a9179606ae74581ab0daa3a1a0d5d2a90cf6160c40b81ab16ee23742eb874c835717642f388f70e99036636a8e8a800f1564863875320a214cc8c64005827200c40028007098a03642d28e7f0b0a15642ea8e8503563a04323841f1b72443c2d482ed1bde125c2d7d0511032194c2d745a9840e391220fc005000e131406c85a51cfe106c2ea8e850356191c7408559027200c427984eb0e06414440c841f22e60bb472281f51c62207c2da8e82835704e40188e6f0aea082410381f11b363914718803f233a20e40d58e870b5237ba323c241098a001406c85a51cfe156409c8e810c8e3a0c2e586450ca236e422987d70e05194606c80050b4a39fc0038031008a08240f88d9b0b7238c2323c0d9000a3a0400384c50b4a39fc2ac8585027200c4104820703e2194c6cd8e451c6246742d08e871dc638142d79131101d17d62bc8031035e06b401f8e450416366a2eac209040e366c0448e448b4b001420d94a501b200142b78007083600c437e86fb030e16542a880130dfa1bec2ca90eb09e613ac2418f591c6207bc03f8d9a81b31314003800508c6106c01886fd09e61bec27586f9030e16942ea856f0b2a43ac2a8801323a617d406c864109063d6406786471c6a07bc03f8da08c8f0e1c37c844d141e402c46040d9871e0dfc330825d01b2377c7ac8f8f22ce36a22fac6fd0dee196c30645d58b4a001c01885d501b237547ac8e3303de4dc46cf45d58b4a001420d84f309d6120c00380311eb2175410493711b1917560f880068b7b1bf437b85f48b530b149c344c5898a169620d8005294913162d28031098a397c2b786fb0dfa16547ac8e2d21d6001c0f791b31b251696002841b0aa713cca7944c5800a396c00381390b0a13146e685a90fc2207409c82070412195c7208d93011243342d744c58b0a001472d8007027200c4103820903e2195c7208d931c5a00fc02f8089097e433473385af102e4344407911d1c01001e0028463027200c40038e5b0aa637ac74f84c51cbe161486685a51b6a39bc73086510b66205c86885a9224e37322d4c0572315169604a84c50062001c2a98deb0092001409c85a50482092c9118e608b4b396c1c7837f1cbe195c7348bc90b522dd432e825c8aa7001400384630dfa1bdc2a98e610aea18342d4865d1cd1154e0778005000e396c231813900621bf437d86f70df2061c2e984c51cbe16142aa86510b66205c47a8bc90ce616f42d290e31cce154c71645bd89c613c483f45b59eb2120a2a9d0d10f9e0ff40c09013104e1ac435b874d17d2175c5ea44c5800a04e401881870ade106c37e86fb11ea15442ca94a4800f00142318139006213143808553098a157c0038037000a04e401885b522ae1b943e98e4521a204a46cd803f223a1b64702880f1d0d16d6077841e8aa7001c07784e309e241fc262855f000e00dc002846307fa04e401886fd0df61bdc37c81870aa616d473f844d17a623e447b8bd521a62f442ea85510fa6191c2bf87cf1d1e1d34871859d1c663a4c35790128b6b161426280070272194c84f4553800e04e43218553098a0014231813900621c0473f44c5800e001423181390dfa1bdc2628e810aea183432186f11cfe154e2c2909e898b001c077800508c604e401884e309e2130c5e184eb09e6106c24081870df600c409c857911ea2f1c97a90a2800f00142318139006216f4003844f1785001e2de80310aa6001423181390e0200c438f8139098a39bc6dd8585000e16d2262ce8d0b0a131238fc71f0fbe3cd409c803109d60e1c37c838b231e2f348b486d900be0cec5e2816d174e2ccc35b8e0e8fbf00c43468e6f01c2368238fc13900621c062268bc28b7b00c42a98e9f00920014231813907161c0473f8f3529861f7c8808e811786114c6dc864b1b36035c2de8dd08e03154c00284630e023a042c280311d3e3a142b180490272194c2d9881920a2452c381871f1b351c060188e9f1d0a04e43808d9b1b5e453a3efc56f0dfa1bdc378860c8f3b175c803471f9b7201fc00a91528e0700cc6f0470180623a7c74285630dfa1bdc2ba860d0de239fc3808e830cba3a2a380c13900624a1c3808e308de3199c745468d81c2)))) (q (q (ReplayFast.packedGroup 6 0x6be1d487772022114496241ada0724a320d4c3a9035227a44f692b50eee1ffc96b89ee83571a1c26141a9835227bc28989ec835306ac24681a913dd06ae281840313de519429441a9880614b43f987ff0d0e1ddc8088ab7258a4a34077809502ff174c9b64139880e100c92c84650ba60254960404d8b9a173c1414031a77a23ba003c3a70bbe13ec3854005889e412a001c0050062000c8df837f0716380a002c6eb000a3a2c001817f0dfa100c37d857b21c61bac75381390062000c8df82ef009a4a0437587a1089606a48dd82411d5a3a842ab80068353000c632817f0b3600146c2417f800a000c01891bb0fba05fc3768e7e82ff1b6c0028031000646ec3ee8e87237e0bbc742867b1c620b1409c855703e2467ca954005800600c402684f309d6123400292890109037e1d49017251902260f882071c5500160708031000a368473780de8067369c18390e8800b000c1bf84b7006246fc1c584f30ba612343d0943705f246ec9849492800700140708002800b000c2468463000a061c019856f0422395c044817f1ce61134a5286fd0df616542a88a070cc239ea0bfc0050422000c24684630b7a199c73d4089800a00cc1088003091a118c32186550b7a39ca019c005006200cc6cb803f00fe000c24684f309d64a92019c003091a118c0188187006602246ed8da11b2639bc2ba85bd0352360c27286430b0205fc6c641a9880a000c246846300621bf437d81871cde15d42de84e50aa2190c2bf859f1b7e38dc0bfc1f120d90226019840500061234231813900621bf41c786fb070e061c7468e5f1cde15d46dd84e50aa2113c719859f1d1e09fc1368c7e806700c488d803280ab45a426140338006123423181390062367c6c98555089a00cc88591548067367c2c385831b1a369c03884bf28c62f0a003c81f0d2e3f5a001c0050006001c01980551ce2376c6cf4055806215bc1088d970966015473a4033800e00140198e7101121ba473d4089800a390c2b7813900621bf437d81870112154410288f48113390c1c3838b0b2e166c73c8d811c5d00ce1088007000604e4018838f070e00cc20890211c6500ce10881ef035238ca003c0050066001c72b883f1cc5001e0198003000e02246ed8836811300143258d96800f00cc00180050112001c0bf86eb1cf505fe0028e43041639d42f8813900622f22003c653000d02260198003000e04e40bf84710112190c35c8ea681133c9471b8089218905fe0198003000e155423885ab027200c41c3838b1c96082c0bf90ab1e4a0cdc7058e37174e0c242c8417f8b4e168c71b8aab1d49015601f8619006213cc27593af091500ce00180331bb6000c0198581000e19142aa813900620e3c1c380551b2608242d988170f9e05fc2088e2c82ff09b48d54055800600cc2c080070c8a15542e981390062204c02a817f1b063e1c6d2917707f6160409c8031225a10340008da71076413c6c6417f827208248c280899bea206202ac1390b56518c8c288171052000c0198581000e19142e5803100aa1884131826d1ed6363202ac0310272000c0038645230a00cc06b8817105216042e5838f070e1884239906f04da3dac6e44033800e18642aa80050272395c4098db70066461440c881720a201548728d9680ab001c2aa81390062459c02f80632a6500ce00280070272155472b88131b6e00c40f882091c5e05fc6cb4007800a04e401880551cae39cc2ba81ab1ce206b46cb803f03620b140d78e750c9a00cc1038e4301120bb473b80071bd900ce0188e6f1b6e00cc0d58e71035e39d409c91851032414494b844b0b7a19ac73d41af806239bc6db8033035639c42ac81390cbe16f4225929720a2206406a8dcf1eb238bc0f8952a835b00c473780db1b6d06ae0188e6f1b6e15d433481ab01b6365a0d5c13900620e3c1c386f9007e430c2598e2f1cea09fc88b81ed1cf61ba472140558062084402a8e8d1cde36ec06d859880ab11c4018838f070e0154208803103e2082488d8d8c80ab06ac02a8031035a3a647378ff11b7e036c6d141ad827200c48c2881920a206b40d7802d006636849778dbc835f156409c9156835b04e40189223092e00a494c41ab827200c41c78387030e3984731857509ca38b413f8dc680ab04e4018818700aa3a8c8c28e6f0aea36fc272803308c238da02ac8170f9e061c02a8e990aea139471b909b08e6376202ac139006219345e488170f9e01540d4c03101b30e3c1c3841080ab00c41c7837f070e09fc02a866b04ba38d4977826d2356368202ac1390062439a001c005027200c437e838f0df60e1c37b818708c639ac20282111cfe06ac0018e810aea183490284e50b3e38c413f8e8303e2371a001c1ab0482396c0028e6b042239fc2ac83fb080a04e401886fd09e60e4427584e3030e174c0d68e850006391402a8e830b9619142c0881f1032205c27485e90ce6081c481874d0cf61a247438b9f034e11b202ac0051cd6084473f86530356061c37d86fd000a39ac202859f0aa206a40d382111cfe000c7228207035a3a1472d8139006214c440c881720a2431c6f780550b0e160c7188e8700e23e44702812722d2366a02ace851cb641448638def01b2391473f8e851cb615641fd86f71d0e19ec02a916f1c62060441583070e9a41142eb8bb080ab0e1c1c583390676) (q (ReplayFast.packedGroup 6 0x280c0578257000606c41c9941905850a3e51482af13a90a268a2814d8a96151429e854f0e022584147814d26ce0d9c14a8900829b191c0a1802500260414147864713160d744d682b3029907763a386012459053614783430e022584323898b074218842a2801b0026053416c836706ba24040ee89ad036e07ec0428ec8829b0a3c38089610c8e262c29e80130f5e1d7c1b3835d036226b40a683c9045a134a0a6c289075a191c4c583a10c42096412b8601012a28bc281814c85130a3c3808367051110763d182d8851324e44b0828912010a3e2628a2f051e411c2fa8098851f1c044b0854b0a8a14f42a78939083a0a3c9b3441d8e02258411784c5145e0ec4323898b074204d43a3951327e20fdc5018a35077e0f5497886f5083a26b2262c6ff09891c061eb85f50c8e262c1d081430c4214f401280130e020fdc1d883ad145e24e40d993bb0a062adc04d877f109e04143a9cf1b1e320b4c124870c8e0318842a2853d0036004c1b3835d0e0201fc48081b103be1c7e03b8ec903ca3b1a381c601251d1c0601280130209191e16282108c4303bc310850901de100c204821109861c0c4ea834f0e02101400d801308061b944f780810c8d1c0e2018701080a009400d816f119211b44f78a13023201e40858ed708523b52380c013003602040778621027603bc20280250036101c20184090a12130c4f786e50dc601e48cb8ef709ea049476d85210231188644780f50c42262a378c3bd02ad1b5e1aa91a48c431884262444f87561a8c22746b98756113a34bc02f111d198634e8651876e0be2325c2b707c250b2323cef3086210dc7dc4621880610243548507098517d63a284c48be31bdc09d850f204917a696491788bb340a40a4444f856e0d5417c40b9910a226c2a5853d0026100c01080b90c2a21bc90785e7109a3f6479b87c3089e14b22eac39d27e516f61ea8336889b00bc505854b0a7a004c2018021017218544a080a125e23cac79b8777089a06122dac36503360bea2d7c3d129dd080e10192792049158e1e392d08407100c7348563000638a42028e7b0df2006c0098409098616bc2d991ad13ee27b44be905105a6206472992db0dda268474a835f221a080c0428da88b67101473d84030036004c04081bc8b5f000c714837f07160b1417b86ed06ca45a474a8da90406420a2d4c40708123aac75684f48b4b14342d1c0af08d116661f093988b2f12542954595820e048c0b680bd01c51646319882307a2254a2bfc407080648e22bdc02f114115e6507920f128915560018e211d1a3a6474e8dbc8a6727d401788808a632344060896489d313a450385e7127913a62ee85df1259139e2a585450a7a153c49c8749285513961eb90da898b00bc51744bf8492202a22fc01b1445104e8fd884c881b163c21042ed8a3e4eb20d7c9fd1432177450e41a98a2e0f2c2734139893e28f204bc5cb0fad01f63358258805f06a420281af005e10d4213843308da117a017c1af012e01f401780970352101400d8403027245940cb8f0905da10ac3738f0c85db025c20286e71fc5065e21b940c8273025c03e81a90a96151429e84050a9e04e40cb877f109e4a3490785d308a64dac796842b0852096c75d821d1e5d065e04b907b027100be0f184030a5a1ffc3bb9011081a2adc9628f93251a00bc04a85630ba611ac20987db0eae065c13083471306066c987892c835f025c0d48405080606bc7e38fd508da3bf421886e71f9906be0d48405080606bc1768fc9087211b477d44638a0a1192176c405080606bc3738fca835f06a4201842f035e11b478041af835210b421784030dce11b477f407d8036004c0428097035201f42028403035e3bf47868f0308520bb20d7c405035e109c219845f9e0e1b9c78241af880a100c7808efb085a1b9c77f407d812e06a4202840308be01f43ff852d086a10bc21c8fcb0dce3f2203ec1a908061ddc80881af258a4a3404a85d308d601f447c445f835201f448041af8352101420181af081a3f547e3843105db1b9c784409788c611b425f8901012e004c0128021003627fc0d48143080a100c17680b3013a01ec75c8ebf1d6e10a43368ebc812f118c25f8901028614f4009802104220b140d8809708be02c414982a912c2275411a83ad04b1025e28281430a96151429e84070a9e100c26284690d0e4d9436f936b0c06025a25fc46d097d1316203840308121414261846901de174c0d6c1ad156d12fe23184bf04222adc3bf884f1f261a1c0d483a90a06050c2a585450a7a1014012801b0026153c201840900420b1408284c30a0a27fc9109367098a3b3c7b4842b1ecd131639e8749146a27541e394d8897f118c25f86a301ea262a25fc0ef0a96151429e80250036004c2a7840308120084261850513fe03d44c5836505f6066c9b584b3a72a4bc2231c48d0806118c29687ff0eee404455b92c51f264a34077809502ff1a1c0bf4463894612cc83d930f125a140c0a1817302f60f641d6874923c60fdc1b184628967123424bc777030911b600d80130101118e83d8982830b1ffc2964183830606143b24461879e548a228c3ab2a61107e15b835523dd104615993ca881b1ddc80892c508a64a321c8c0bd24a90c9e26a852a8273280c282813886130f1c1f542ed8a96151429e854f24e64d9a108c0091315) (ReplayFast.packedGroup 6 0x3ea42ac830703ea54ac86f81be80b715142a5864107ae0c7c0a687a30a7a18341be88290c321014012801b0026101c2a7827b04ee120c2a984ed0a22149444783ad04b20e4c8e0819b247a0b0a029c1af08063ec47d08fa71f5e19eca948f5b040e447c029805b1dd64bb47b84057880a100c7ea8fe31fda3fcc2ac805703823eca02bc58504f63d4402b8653228107062028fe3035f098c0f8901482430c7c0a6854b0a7a18341be847f043a123c1be8807063e006c00984030daa1b7c0908fd11f9a3f4c33d8557010a10142018fc70b0a152c29e860d1f9e0fe40d7412186fa201c2a5853d063e183420283f902423f847ed8fdd1fbe15642c1867b08be06be0f1865310be281c51e879d0b6104861be88070036004c2148feb010a152c29e831f0c1a0df47f385450c8220a413180250036078c0e08fab038e06bc09084c71ef507062c78025003601740e0879f0fc2108408c8f7a891f10142018fd51fc610a47f6421d86fa15142a5864104c614f420284030b921b6437381e31faa3f8c7fa8ff30856163c7868217043a3ecc130805d097e070223fc499091e281a18fc54b0a8a14cc0a6847f0a2213b426e864106fa20a430c831f0e8a05e20a3c0ef012a051a18fc54b0a7a0c7ca2983bb077a18442fa87110da214ba18fc6f70a96151429e80250036153c1eb83b1245a184411a839307ee09f418f926703bd14be20285290ffa403442885b31486283c29784931fc516cea77922711f914be52189e7141e236c510852f0926131c7fa45338a8a152c320837d0be220a40b9437d88ea16cc299846d09460df4380814d091a101420384090a5a1ff42bd92430c8e04f4842437d880a100c285902506fa365472e8d908a6716cc0a68475091a128c38085330a5a142c3fe9025027a24022d9c14d08ea12342a586190a7a1bdc1bf838f000623043a585b302f62194415860d11b923060a68405080623043738907121b11b44814907829a1bdc25188650a65230637b88c10b6614ca460c48d118216cc43248c18dee152c29e860d1181240e20c91969203101420389f7248622ea47ec3c7116d20ae41586f70f4523d637b88f491ef0e94125814a91eb141c81248f3827205322bdc57b1491237675088c904b213a2464c9e129622922460c7a302de2224447852b0a2a145c46d488f8ffa1ffc428901124d2489c2bc8a489113000c1c7837f04b121962f8848d0e0227c44fa89f706fe0e3c00185152a4224a40578256907f101c201850d015e1192414c405080e14840678482904f182c9ff46838a9614f4203840327761194235850b0c1d134e2fa8515104614ac1b483d30ffe219498e88c088f3127c4134139907e51a441483e70a46009400d883f0e7e1a0c0b78f9728d6134c27b813d0c5e1be420488890272286451e851308f2149c842882688f31ffc3bb907b0a0a281a09cc62f10520f9c26984f7107e1cfca3585231f2e009400d868302de05b44448013005e26dc50e8139054e2504a60807f1216144c3ab899306c611e4a0b4889912e222443b849f021e534c7be483f9052134c284817a90774dbc807926e906f13eca8b482f87563672415c4f70bea04ec81248298a3e1be40b9927925ed209e24a8a06903f21cc0178968903b02ec36a87349027127c6a04807880a100c4038f090852203e2188efc90171b9c36c92ce900f10142018fc7032e3f6a32dc4070806198c32d93d88fbf149c3f488028fbb1d8c9b747db82164dfa3ebd0b707d51f4e92989408f5f4aec8f844d3827a134a323c64710c918be202801b080e008428f862f09164d1c99380d08f4713ec27c8a0a8eaf149c389d04d24bd1c0609d850d20491a5e20184090a0a130a323c02f11ad18861a6819105664ae22fac4fd09f222122d1d3b907ed15fe3a393e689a71be499542898c024842108c5ff2421053614482110e8608449f3814c898b0eec3008712851f142c2bf414d911e05344ea82110512152c2a2853d0026153c0108297054625849b5823525760eec30080b304b908461088a2f0d2e0a2414789d5098a17d451784d3073a100c20485a302aa053c1a783eb0f8e40440d593ec8b47131414789d50b46174c1a789ef051e2754517828909a60e74310807902664e4c3b745f587860f1c1e28961146a42c446445a5869e0faa2d1c4c507720a3c4ea9031052e2582273c4070806180c2d244d3880e100c27b84ff0a06280c44786030b45131614789d5054624e2147c28f127213141b3814d111e0ebc49c828d12c2139ca4d44c5853e2402147c211058a14f400984c503620a3a262c289029a223c108816f119204ec28484c50006409428884d3029a223c0b788c9075e006c010874906ce53443a7896101a226b483480c102120d2479e44d3829a223c28483af0c42100c20484c30dbe47743a789ac898b0a240a6888f075e151420184090a1213140a784c30dca1b7c2e394d10e9e51da262c289029a223c1d7825707061da2147c14d111e0ebc310801b0026240403f807706a21424147814f04ae08d41498960851f100c20484c30dca3b2a144c289051e28bc1d18210851f0a3c4ea874501310a3e144839704210a265148289054e24e2144c09904220b14144888f027628a429e80250026153c1dc828f0e7e1d1451a8a2f02de0fbc464940912c208d480d88452442))) (q (ReplayFast.packedGroup 6 0x10142018fdd1f9e3f9c214820193d224a40098021016a44220d7c5d3000206bc3a48674835f174c000840503824b7ca8a4097a1fe1212029c1af0a2a244201cc0010a9614f433b86730e8e185201bc48d125227d44fb85152a4227c2016c4eb09c600b437386e3040500b602984090dee152c29e802d0942183a016c0530896138c2028407080611a401c890d0896000c201802d1c320924494402d800600042028037005a39d470d86450b02081a01bc55f00063a3c70f86491f86092404b402d803616142af80030ca6081c01691b703c608248b38d8a805b000c01680371b1645b46f140398006000420284031ce63a647108e611d1a19340fe858b0072159c21491b680a71024100854b0dee14f430a845f08c6119423a846d00061bdca31822b00a511d620482010002152c37b853d0c2a11941fa867088cb0dfc1c3866d0dda0fda231c4630cda3a82231c4031cc2101473980011d1a10a42aa445f8026008405a42018a961bdc29e86150006101420181c11ce638847308ea10dce1bac36f8e8d1c923a6c1698200889b1d643854421800609241304409800252aa05cc38f01710df621684391df5080e10185a8843b07ec0f281fd1dd9086693c902506fe0e3c001825682973e0c0f78ee080a723e448585e711c100060a680530002052c27c8421138d052e029821c80af0ef43a1945280a7086402b85150002014c30c814b06fa15fc0b787a308110df60a5821900ae145400086190bea134c411852b089a0f443fe88510a2a0df44b4816f005e21ca226c13d0a4223d210ec21900ae145410e852a8843086402b86190a2a0f1c8548726881347a41bed22729fe1c9a171c8fb130a06444984219800206ae24a849b13d105561b3943880af014c31782e313ce1d24029862f0002283c24a80530c5e0b8c4f38001141e13e402b80130806102401084211e6602cc0a1857f0432292428b837d0a56265c3ff915302aa0e8c80881ab0e111086029862f00ae0b8c4f38001141e006c01080d5013a3d44450816f24e10c7e7ea8fe308563c32171c0530c66014c317831e80af014c317805705c6279c319831f852e25b2177ca0f0af2251452492f12476228210ec0530c321ff4428821c85c7015c00080530cca197c171848d0c3252c42c8405780ae000402986650cbe0b8c331848d0c5e186418f82ef0a2a208c295836907a60f343ff88b3134e1ddc0b792b510ed0bbe177837d11b50bbe18f83ab0a8a006c00983d902de0fdc2bd83612a32244403f81df05de0fe603b93f486fb145c18f89bb262e14aa18fc3ab0dad0b8e3d1923b0be909de28a872080af014c32f866500ae3e2c1f48053091a000431786190f4623241ce94b1132e0d3ca8883eb078618cc4b6421993ce22840b788da80af0864246805703ea00bc4c94057800208643d1805710ea09dc4bb4057800208643d180530cc61994246862f0c3200940098057020a142413b89e113ce0e8c28a85250ffe4044384868708ea080a13bc0530cca1234317861902de0ebc3a7852d0ffa214413b951711b60a3e1e6882284ef26ec91388b280af1e8c2468277114221f402b8823075a0f343a7887684ef123420184090a12130c343827713c2495c1d1905d0e1109de246816f08da53d4147421980a6197c3328f8a83eb125c92f414b8c66014a000c1f50896014c3218405080e100c0a5865b0a1a09dc9ec84650cba3f547f18fed091e16142ac820704c239bc0f1908f236e205c0008218851f14ac3fe885104f622ec91389f684f7101420181c48297014c0a5828f0cca1eba0a5c1f500a618bc30c8407080615ec28a827704f613f4411852b06d21ffc3bb814b012a118a13dc27700a618bc2bd851503ea18642038403113613ec411852b06d21ffc808870b0ba64d2213bc4a100a5071603c8f01038a3c1a103c559007207f48db41f5880e100c246934903ea014c30185d3091a0a3c3178207093627da103c053040e21643c4827711ae36c4319896884ef081c42c878910aa404402984fb0e160e9c4548db10c66245a103c51500a61864913872707a218cc45641f5891a014c14785d30c0607d4103816f04ee086c4a082a313c1086e27d821b0e1509de2468053051e174c30181f5040e05bc317884510a209dc4a289e705164f144b6427780a6186428a821d8e4e0f1c1e8863312a5086e1ce83a7124d081e029862f0c32228444d886f0a2a13ec1d386330e1621cc42283d123f107d6029848d051e00bc24d89f4838b10a478741c189d228f44a085e1141506fe20384032a3d06be47088f9100a242a029c8f300a505d639d92ba80a7152c2a2837d00a62864320882911a2290c1e9861928e6489a029c0530a8a152c320837d105218640a681af02ea20fc1538944835f127c0df950d035d06fe20384030d0614b43fe8851244e209c32341af907e0a9c4544175880e100c34188270af50486a3481748173000c12c4053863e0df42a2854b0c82186402986e7029a152c29e860d105211e47458e890a5a223c0bc82350a7a004c1eb83ad07ee0964171821b0361014e0a6847900a5016e1e994ee80af113405c405382420c7c2a5853d0c1a1514320837d1052098c20280570e961b5436f86eb00b6014c7d58feb1fb63ef42c9805d1f360c1c0e287e280a7098c20284032206014c7e38fe11f76) (q (ReplayFast.packedGroup 6 0x2124753859d20b2070a05ac6ed1d2902861a7883a80fb000412e8259011e41d2017c3a90142485a012c38906f60bd2010c0010aea4a1200dc00f2225004e15b91248003053423b8021004a21f409c82e313c213ec24787fd201a00042848012800300042028407091a00bc24040138042009409c82e313c213ec24787fd201a11dc43e813b016a093c010802508f2276c17189e109f6123c3ff901108ee21f4202840309d6000c009807d040639ec734846d0dc61b946d48e9528960c6a009c4eb09f611dc010887d080a006c00984070806249c10d920f29f6174c4e3868727b2080c33680811206270203ec13b204a0e3c0018001080a101c1dc807d090111e609c802105c6278427d848f0ffa21444f385152a42480449389530042279c00089cf23a226749fd82ad11e10b8e010813908ee21f42f8805713b6127c29687fd201a00be29080b4804b11dc012802f0272228402b82af148500be01281390af6292400082af052e0aa41518a4312da24444a293fb09ce26ec50785d5092a5442012c02505460b8c4a0802f27ad0b8e23b886f0be2015c49e849f05de0f1c806852112624b54454402f878e13ec1ce92e125a20aa440486ab11c21d842ea83eb123e0d0c1a781c707ba424448e4025878e0084157829705520094171813b077200bc3ff880920221d8423c88e512d213ec1ce93ed0e160fac34385d3069e4b1c4a5447990121d843ff9011078e11e448584fb073a1c2c2ea83eb0ba623b41a780b90efa23a223cc00127f61ff442888090ec21ffc80883c708f226dc27d839d27da1c2c1f586870ba60d3c963897288f347442ea8a1c85c711dc000881f29f2226c43492e127f6202443b87610ba9009623b8001004a0b8c3fe885108f2225ca5d886888f30004144890527f626c48e88a1885c714b424d8881091a0a2441f8478805f4b8429682e30f45009623b88730a2a1c6c14485f112ca127c29687fd10a21484012802e891f000420284070a5214b4288848d090111fe27e92e1216e014a23bc021228911d624f852c861345643ff4219872e169205ac02113ce22dc13d89ce80a70e6c184402f91b648044564025a01a25b41e992d512b500860a6813900a600bc0108001004a43f40b9850d015e20fc23b8218804b00bc05a80010a96151429e8405004a006c009854f11fe12142468119010211d44688531143227c408580791d8111d60a6847511b625b42309469149111d60a6829b115a256c232c3d307f3492c96a42ef8ffa14b2029c02f02e600bc05a80010a96151429e84050a9e04ec02988ff0587128c2424053816a00841d680010a96151429e80250036004c2a783d7046a06ac02987450c1a222412c839323824fec96482c2805f053409c80b505de00bc0b78896805f02d4017946914790bbe1fc816f28d20bba1fcc02100025042177c14d093e53e42bd81b1103d0b8e246883e805b0f54016420786aa42420e0c515240106fe24f81b187a254920d5c3d7207d02d600d854500420eb43a4874f00a641ac00980b506ce171c0408228816b006c2a28021075a1d243a7805320d60534000801300fe02d4a1c84e7051205bc3d181ab0cee3e8c24688ed114a06be08481a8835715142a580210e92014c2a7853d016a0eb4a1c816f11fe0fdc1c183810002101400984850dc619a412c9101036102d600d801300fe151401083ad0e921d3c029906b0c5e14f41b181b1016a1bb41fc40b58686244447688e925b623ea029c021075a1d3c000854507ae08d4a688446807314542cb4021a8d2008201bc73b1f2d00860108039091a053401b8053005e21bc44b95210a2a04e44504053947a0a9c4a04037829a18bc01093bb007212342bd8515040e21bc44d84fb0a561ffc80881ab241e174c0df8884805b0d547bf4021806e51a409d802d0a1240940098021016a05bc996814d007207043d18511091a14ac3ff901124d205343d185110072123429587ff20221ddc3fe8851201a18bc009853d0366152c30a8405003606bc040874908c60bbc02983d325d2057c03d8f071dce131c17141c1829a1e8c288848d0382147c29587fd0ffe4034808926908ca1c2c1d183a7123911965248a1d04f70f4c96a4037a8d2119409d802d0a1240942a5853d080e100c3078469029e1a5c01c846d029a147c37180370dbe09ea232c4a10071118e1b3920a88bf0f4487d4409876252d218fc1370dea0f4ca3a420789fa00bc92687d283571ddc80881ab0fa6226a100d05d000d06be49489e9241e27d204bc4fb248d00e601c854b0a7a101c20180970d064f64a34860e83571c2c94683a710dd025e04b8039000210140098403004202c48d340978072101c20193d9012e053424d846d080a100c4038667063d025e0a6862f0072544c2038403125227dc4fa851509f60e9c017888127b2174c226408389f614a201cc14d0356101400d8013080606bc1038fdd1f9e00e4041820080730d9c20181af040e3f3c2028fdd0072025c10b8200812f06bc1038fbf08063f3c20482610ace078c0008fef080a3f747d6805d08be16343cd878f1e22025c798445f880606bc1038fcf080a08047ee4409835e081c2028fdd08063f3c01c8ff904033c2c2158200840f00e42a5853d0c22199c30a83b10002101437192df0e2900e62a5853d040e00e43084207835e) (ReplayFast.packedGroup 6 0xc1c5837f05ee1bdc37c94a5091a033c04b805d097210645e58bcd178e2bac1e992b6812f2e845d18ae7012e2e72069d16d0102010426140b980021bec37e81890396154401585ab009e000c11581c9000a1b7c27184f101a615cc05c40d3805616ac02780030456001436f91750af902e68b684c2816b468419d81d8810b039c8c44071800601c46c781f91b1501c600181fb040a385a037c34b26890176001805d1c2e388c16a8de280bb436416982d71bd100ae01586e7000900ae027800500060dfc1c58e4700560174111806300de01c417a91651be2000c70f81f9071e13cc1bf84eb09c61bdc37c84f11b76095c83b82470326302c6068a750f26049428188331c0e25546038e930a2a14a43ff90111f26159440640718056000c18b805c80df00ac001805d0446018c70f8e4705a245b46f8405d810e00ae0018e1f1c8e07e41bf838b1b3e08ac01586df05ee3a441698fb7172e1e343e7805d00de397c481843501b239fa037c0031c3e01545b78249048e01ba02ecd9f0006387c72381f90dfa1be4719805121da16347498e8f00e21674738805d05fe1994131864080e3391c7c2872a80df36ec3ea8e8c80cf000c2ad85571c4501763708e7f1b3e10bc7384059800601643ea805d04c2362c06e8dac80bb091c3468db880b3016407080031b1609246d0405988423a0201ac00300b200d471040598492091c6de405580060e3c1bf82570faa02e2027c6eb000900d61258dac800b00140338e94800b013c36d80051cf600d46d48431000638a402a855b21c2443201aceaf00aa013c02e8e1d000a39ec71f8061009e01540018e2900b200d473491651b8a472c7fd403580c2000c714855b096e3ab495487991032039c3c780351bf101660028e7b08520164734405d9d5e001473d80031c520e3c1bf83870716384c263805d1c7e0d044088311085210b47348e8b24f609647508249182501760028e7b009e084c0318bc5010a10a40208e6880ab000c0fe8e28800b000c714800500ce3a540f58f251c7d001602780b500aa3abc02780031c52156c2c1805d1bf200d43c78819000a3a2c32b85b0800b013c002805d1bf200d43c788190f22209402a8eaf08e23a9c038845d00de3712038c583000638a42ad86fd0dee16c4107864322b63a82037c0031c52156c225845b1d4209347eb4035800638a401a86e51d59017625c800580aa3abc02780031c52138c2788e690ace01bc0028da900ba1bb474a80711c2611cc6ef80d31b8a12ac37284c280e3048c6fc80031c52159c25d8ead235a410c954405d800a36a40708e8a800b01bc734806500ba3a540388e8b000638a400291651b8901c603280031c5211c48b28ea71d3a3712037ce6900ce3a5421b84331b523a2c03291651b8a03542398dde80cf1bb4027405d809e138c2788065043e45a485940598082432a02ac6db009f01640278e5300aa36a409381291c2642246fc405980b2017473d85a700aa36a472981272156384a02ec00100b2062402a8e53000638a437e838f0df60dfc1c5805d1d2a166c2a8856b0ada15a4a0d8ead037a3a8412c82d30492300202ec0031c52156c02a8da90862394c0ff802b221a04a440c8df90f1e3edc25d8eac80b30c0472980031c5201546d481ff00560e1c1c58e3f06720cdc7c28066809f394c0018e2900aa36a40ff802b070e0e2c027830100b2017471f833700de019e73d90130f361e3c7db8ead0d9e086c0cc8e9480bb013c72980031c5201546d481ff0dfa1bec275838700d20734038806d03ae07446ef816d1cf643ac02e8e9508622e1c0608aea80bb394c0018e2900aa36a40ff837f071615ac2b6941b1d5a06f41698b9680b30e1c1c5833900da0cea027ce5300aa36a4027806d0271013e0278eaf00ba016473d405d9c7e164c0278eaf1ca6000c71480551b5207fc01586fb0df21b447568fb70f1a1f3c17f91631c26019c6ef86cb04e61674753404f9c7e013c72980031c5201546d481ff00560c1c876879b0f1e3edc756814d00de39ec02e9080829b394c02a8da90273049c709405d896e06f202ace53000638a41c78387071607e402a805f00c601940308ddf04fa38fc73d8e13066e09ac18281391d5e131c63440559ca60e1c271838b09e201740e1814d0db21b8c19c8489042e01520e1c0031c520b4c3718eac829b01740018e5306fe138c1c584f10dc60bdc0a6916922fa130a0a6c0010db23abc37e838b09e2085c811896f1c7d01760018e291ca607e437d837f0df20e2c74a81c3067e39ec2c2821b04061b440a682f71d16195c216805d198638fc7a286ca8437000c71482d305a2086c756420380023a540e1833f1cf616140018e291ca607e41bf838b0da2053484182f71d1639a432b842d0082330c4bc867925ca40b20e1ce95000638a472981f9070e0e2c75786ef096e39a40e182030676093c8418e7b0b4e42aa127c0031c520b4410d4203896e39a42c18203043712ec6fc4203800638a42ad81f9071e0e1c1688f9921061e3c73d88191e8e16c483786571d15070e75780031c52394c0fc837f070e0e2c71f822306720c1c8b48df905ea0b445c9414d800638a42ad81f9029a1e3c40c85b12a5a194c734927b1d4105360018e291f3245b46fc413980062e0c36c941480bb000c714855b0df61be419f8e7b00ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ca218c283027209f2000d009034e0114000421b88321df41eb901d046a0eac8138257034a10c410d80c7293110c61d5823504ae0f5c20c91d50aea170c819810d21fa01a40d542e7846a10641d583d705ce4e04216d27907250b9e20c83d7046a0eac0a7842d20120b9c93b8392885b08d41eb842d0c12449c13e85690a6e106493c877d029e10c495681c922d910c618381de885b0f5c20c9279203a0eac819804300011086430900b113910661c583ab00065172185c2830616070a183c015001602ca160c60b2635058611e85d082a7054c0b08ceb135e0a5c15182a918da305c5d783b9058205840bc42c1846a095c0ce8db3019e0f8c141802105820c1a203c7371a41054e0b0815302f10bfe354935f2749059624d852c82a7053c0a98d0b02c233ac09d840702ca058c17f829705460aa46368c17175e08d482f816b04fa186467e81c909f20474a5880eb21ee344a17fc14f1a160584675849519fa05ac17f440782c233ac9718403852e31b20b0c16f1676342c0b08d1307a6100c29687fd201a101a0b0c73f1a1605bc59d8517080614b43fe900d02c231b482d8d1307a6101e96a8d04880b0ebca4d4403893633d202ac0550e610e1e00e8017049d0cfe28b816085d3142c35286f7027a148484284a70886121c30b833f05d212bc38c437f877a143c07f9248867f110c243861705d24d22199c3c70431008611a827d2062008412b431b846a028c0639224862f0e6c2ec805286230f1c187c3970a065362183c02703ae4a7a182d49102bd0bfe1518c1684a718e431a804e84a30944129839280ab167482985cd00a90ba62e6859f009d0b8e95b836925290aeea29950906f20ddc856872f0c5202e2000c001057509860008332849f00049fb42478002540a10dc0012785085e00093828427000434940f1800203c2106c00105d10436000810c840700042bb41ff80024bf20fec00125e907ae000872c83b30004a0541d7800244ba0e5c00126f5070e0009372837b00049f1419980021b1a0c9c00123d5053600092e48273000494240e18002481206ec00125fd0366000862c81a7000497c40b980021a9a04bc0010bdd0226000906280cf00048114059800243ba02ac0010cf9013e0008550804f000401340358756168a019c359212100ae2c185570b61001600286d5012e00d4027802b00aa16ac001822300b2019c04385870112000c370847d006610e472282611d063a1c2ad864d1bed00ce00185ab04460e2c1c383390066363a033ce3108721c7202cc04f0006015401585ab006a025c1118059010e363421884731c5d0166002804f0006015401585ab006a025c111838b070e0ce4043806700b2363c21884731c85019e027800300aa00ac2d58223010e00d46d3843108e639e202cc587000616ac1118089060e1b7c03380590c8619946fb90e8812f00d4027802b00aa02242d5800500060e3c1bf83870dee1be41c586d50dbe0ce417b822304fa02e406980971b9609ac5c88b8f17162e045c18b8509f60e8ca93409780060e2c1bf82f7012e2e4c1a78ba481a70e3c1c3827d00060e2c1bf82f70dee1be47158e151c7237241698b9517422e8c5c08b9d078e09bc27d94ee81730e3c1c3827d000616ac111838b06fe0bdc19c80890e9201640698e2b1c2a38e41698b9f173a126405c40d380060e2c1bf82f70dee1be404b8e4f1b960c3c1358b91171e2e2c5c684fb0c9a53ba04bc003060e38947548ddd05a609ac5c0405980060e2c1bf82f70dee1be45c98bb117662ebc5d683a30ca602d201ac055005616ac02780030446013c015805501122f1c37c804f005601540448bcd0dee2f2c1c3838b09f6145429487fd10a200d43558339174e47445e240358df2013c015805501122f3428a86f7179613ec29487fd10a200d41c7838728661c843428b86806b1be4027802b00aa02242d58003012e089c5e686f717960e3c1bf805904ae2dd401a83a70ba62f1c05ac4fb0a2a113202cc059009e00ac02a80890b56000c04b82270df22f3437b8bcb029e02d45e38a6505ca13ec28a90d6816b010c89a4059805616ac02a804f0006025c1138089000a0dfc1c58058812f013c0158055011216ac002800306fe0e2c02f822322d2016617a80d3172d015601585ab009e000c04b822b016a041c02a94630dee2f2c02c80bd178e13ec0ae816315d5016601585ab009e000c04b822b00b202d49c285a11e4a083205ac02b0b56013c0018097045601640028f250dfa13cc27583870df20e2c05a80690916120c33292dc81a71b7c02e405580aa025e00286df00c6138c27880d280ab0164002804f00563c942d5800306fe0e2ca31822b21ba240c02a86df05ee036404b8b81172a0a2c5b740d980060e2c1bf86df05ee1d2404b80b98dee1be45c08b9f17422e8c5ce83d109f6549204bc4b900b9016600080b91e4a1bf437d809721c63d640438619000a000c1c5837f009e1b7c17b802b0b561bdc37c946300b22e5c5d08ba3173a1b8486e89030a2a13ec294866500aa208c3ff8b9f16de40443fd40598b56518c36f86f70df2017402c8553091a036425c890281b32f2c5e68bc717920e8c28a8dd680b316ac001838f06fe197433282590afa1b8402c8b74812f00ac2d5804f09e2138c0028f250dbe0e3c1c3828300d2034ca3180bd0172) (ReplayFast.packedGroup 6 0x213c471876107d60d0c94d41ed852e05a44b1414b8dee53a2059d279031606340028393077205ea03fc5d3006202c42a6853f002200644a780b301a2277403f89c30c1a0a4c0a541e5892a208c136826f09c619ac7a440b38ba602c40c5818704ae0eec1dc83b313ba21e410f897480ff025405792c110f100c61f680b1030e00c40a1807f0166277417287ff0a622742059c00504bd01fe37b825f016500c606880b10312062c0c3803107ae06ac12f83ad09ca1be444482570a9a14fc0c48633019e1834057842080630fb4058854d0a7e00440c58019030e21e41dc947904ae02bc4e1860d006201fc0a5c8ef010206240c382250cd2199c4de807909223c3203fc189002200640f1807700fe052c0f2821d0dd23bba0a5c189030e3b9c76f866703e100c60f68011003200c40f1807f029507b60c480110032061c1a1803103c607b40fc820500fe3b7a018c0110032020401843ed8162062c0c383ed01a251541dc947904ae174c05783f1087221142a6853f0c1a10641a183530696122448788eb108e113445143f1868611da059c18707761c0c05943ed8a9a14fc0c5818701a251541dc947904ae02bc30683f10a9a14fc0689455077251e40c5818704ae02bc30684190ba606241ee83e3090a0fb41ce8397131e0aa49b18908890b234c45e88b10baa13fca7b87c688f30f941c943ed831249bc1f687c7141a291480884ff03c111360c590668873004400c8023003e078427d84ff13fd0fb626e926e85eb426424241fb856604420a5c189030e052c0f281fb1dd109ce1dd870284bf0f5c25d40d18dee02c41dd80d1206612ec8f340d1887202c41dd854d0a8e062400c8023030e007c12f84b707da0fbc1eb83d523be14d425c80d10c82454c17a8117089a138c1398f81024a3db2226c3d709a622aa12fc17907c6097c0b489d7052e258a12fc0b10776062c0c382890c021d0c23c825e887302c41dd84390a7a0f6c226453d81620eec21c817882d30abc14d894e81a3006400f816901a11136226817288fb143c1de869b0e3102c623e80b128020aa414f892284e706247d28fc51e9e3de4139817d915604244a640b38022007c29e817d097202ca29ec18b030e14d40be83bb04ad14d60c581870762095c05844b7827a1bdc25b45338c364e8a298d2d7139514be34586890a690bd60c6818707660bd2288c4fb0fb513ae3bb87ff25ad0b9e1ab82e689bb1f14806885109b913a61ce93230e11139e28b90bc887304f421c44dda522451c91344bf89fa11b2247c5150e4d11f62448189002200640c386ed08f9116e0c480110032061c2e3847c88731be41f3903288330f941f8c189031649721b9c50f0de105f624789d7054e248a058c17d06c602c41bb845a82fb02c41ec817d07ae22ac14688a682fb05f405883db07ae250c146896a82fb05f405883d706e60fc4146829311bd0fc61b3848886e724541ea83d7129a252437a813702120dcc3c193a886e70f541eb894d06920acc1cf83bf0f560dcc3b2417d81620f5c1ea83db07b20efca34817d127e29144c788d313660fc44b3417d883202c41eb83d507b60efc3798439026e145c0be8995128626e44b583a3045e0acc3b28783217905f621c84bf01620f5c0be84d392920f541eb894d07b20064011811702120d241f68f7882fb106421c8517097e13ec05883d507b20efc0be80190046134c39292270cf6162430e84dd0d16045c273885d0f761f6ca2044e7831209b40848f7489c709bc1368f4a89bb0a3448c44d3887221643c48db0887312fc20c84fb0de651a405883d707aa0f6c1ec83bf0312061c45388af11b222c445583a70a2a0acc117843909a62114907870b117a174c26e872710aa1a041248e2689bb186472c44d390a21ee4393826d1c7910e645588d9114e15342a3853f0c1e190446684390c36177c74b44bf87de02c221cc2b3074e1bcc1df868108be21548e88a14883302c41eb83d507b60f641df8935146223144d5895d130e0fc615981370dea1a043c193f881630014058818b031a0ec421641f183e23b9210fc50329164a32058d27920660ebc1d583950022008c0c3801f0162087c0828439097e106443388e71212237c962850301ea1dfc42783f10ea512fe10f8189030e0fc41104439804600440828189030e0a7c21c871e843f004400c807f043e0fc4a6a421f843e122225dc18b031a0eb421644b98c160eeca3c44b787b20ec4819448786ba121a257c60d04bd12ae1d680110316061c00f92a128f1123e15182af1275121e00c80230232121a23bc2a9055e242423b8a38891306240088019030e4a6a243c189031a16f2241c6b7082111f6040822488f3004400f80b125761d4223bc5c729a911b61d094d888bb213c3b0821888b706340c3945c889b04ec37b83bd206510e648c80f510d5106646f809b10cd02e636086bd01725422010c3dd046a0a0c09d83b907260af415f8021014602a401342e7838e424210dd08d12663b0c06d8f148253027c04e8a82800349e420c83d7046a0eac819901d04360b9c000412789f62b72091c1231db23ddc0948f548247048c76681271ebd048e09281231de90b9e1eb83ab07ee0b9c10d825505f608d42e18571083210c421c9391032602a406781728873095417d85710e1e40cc9c885cd0cba4a7430681c3015e)) (q (ReplayFast.packedGroup 6 0x1d6c400852909f614c42a283fd0802144c264875b100214b429484f909f615442a983bd0dee144c1fe840109921d6c400852909f213dc42b816f138a27941bf81db0aae015c4ec45578382155625c89508aa315142a88553917e22d4a89849f119d15462918d2101661ce424f89d88a63137c1fe84010a2613243ad88010a5213ec13087f10fca0fec298853d0a9f10ec4f9454d8952072a29ec3bd016114c626f851307fa1004264875b100214a427d826110ae1fd43b08531148e0f1c8e88219136a4c144c8453189be144c1fe840109921d6c400852d04c2215c3fa8761093e015c52083c723a208640de93051319098603f83fd0802144c264875b100214c443d80831132098444f92e109f21a6c44184252a1621b4152889484c3144c1fe840109921d6c40080831132218c29484f904c2220a298c3fd0802144c264875b100214c429440b38a0e02ca298c4fb0a791226291803680ff0ff4200851309921fd43c587f10fca04dc298815f261a4ea41b8848909ee13e427d807f113e21ec441889909db147c01b407f82be0f3c9d4807f09da51a4523407f87f60ff403f843b13e6138e28f80b280ff277c4cd8951138a0ef40ed807e89bf22342718a3309be231c2a6873d09be231c0b7854f13a503fe07780ff01f204bc08381d888f711ec8ae81ca8a9f0abc513454da596026226fc5310a36137c4e987f50f164c7ca33895e89c714642a684e3118d153628c840107fa05bc00489d313120f1c10c87c50fd6132408392e3052e257a2a5c74b0131151e1ac84b68a8b23540b789de8a831f7c22b453f82de230a29ed4691131122620083fd091114d635484248a63146c26f90af26dd14061e3846c89eb174c337448989121fb426444eda752057c1e289e489d7177494644e389be1fd43c5827a89bf10041fe810b0991137603b8351026505b60e1816c89a74e94354935683e73f0478781f31f6912ee11a8379057a09648188045004d108e99d8d5e82c3110c1de81db06fe04ec28386f709ea0aec08681610952013c0eb91e528b6108c01344b98276110c29080cf25c613d415d91e50952043410e948728b512de15b8650895711348268270894f08d406c93c727b900e627f803889230eb43b4448987fe10043d2448787ba48ca242c3a9252901ae035909288ef0f549739235038e0e2435594e504fd116e3019048889b13e401c403787b60ec42858036887300246604381870240d2061c49f249d004600880c28173004405c4037802200da059c011016501fe008807e843b004410e42e980220ba2129c01104a50086008802080fb004403e426180220982123c011048d085e00882168427004410940f1802203c20c4c01103110436008810c8407004410141ff802207fa0fec01103f907ae00881ea83b300440ec41d78022075a0e5c0110395070e00881c2822f004408b4199802206620a6c0110299038600880e081bb004406e40d980220362069c01101a5025e00880968113004404440678022019a027c011009d009e0088026870b174c9d841e9870a13b439941e783ce3e947c681e91df1093675f824d1e2510ce28a84188843145c20cc49f2a410fc61d9916a87db0f8c0a540cd83920334140407b8b5a01ec21f438da636174c94a40c38192030c01380f109bd0e1e114803f04450cc6198832b07250b7e35f82bf06750aee253908484bf0ef4a59400f801e002c08e4251974629c45f18bdd043f13ac92f421d81e24b8a05cc73701721a6c15d418986b20622107c00304a102861cb80a0805f140401741978866065a106c3812991081e1a492da840b160410741879eb2061a0fcc3ad293507c6007838683db0f541034085808602120f2c3590c95076e28586a4837b054c55741b9800637ea0d4c0031b1506060c081b8831b0e3440d40dd87ba03720c5c3b50d99054681b815083130f7410641878b42076a0bec39724c905a62b48540822f0d640de410387aa4b62068c3cb05bd01560ac805502f102ce1d883db006d0156a34801e806f1cec02a803681631cdca29407f9f1218fc0b08198806351a40bc401f89f600c457a801f17d20f4c5ed92d5201a1ff4296849b1795007e27d803109fa29bc26881790e7e007a018c4fb09fa29bc018816f177d00c627d8031055e2f92018c4fb09fa29bc0b78bbf09f6527427e8a6f052e0a8c5c78b7d004708d4170401f803e05bc57a401f97b6042c00f93ab1761007e5ed83cb05e61aac17640198fae14a2008c0b10062004406883ad28f2062c0c3825700fe02bc00f801902de121a00cc54d0a7e183493c80b303120064011816f022e040c0be8169137226944d583d1031905a62a6853f0c1a06241e481a902d222f446c818d118906a62a6853f0c1a06245228a091456063627c81e482d3174c08483c9035213ec28b815f0f0640440b4818d130106a60c48a3101824e8c1368f3a831b0e8c385417d92ce255c4a6817d12ba22ac27f8169892a06a200fc3ad0316061c12b807f015e06340c3801f06c63ac2059c18b031a1be41ed839280ff01fc4b384ab053628e203fc18b030e0eb412b809528f2174c960887109560a6c4494011806202c40089479077251544a781690526275c22d88ee802300c4058807f01660efc0f681870ba6062400880190c02180c14b896712ae0e7427f870b0552) (q (ReplayFast.packedGroup 6 0xc6c11a901b201621149108d550e5205ac057931b0112095c0e491f48343002466783a316b60ebc2238c93046a0f5c0118d5509fe406c42287090e161a1c2e983fb09221424824888904b2053c1c991bf0342130a223c009199e0e8c5ad83d30dea0ebc6d88b5b026e0fec681914d06920acca764401803e05cc2008447046a0f5c2b2857720361ff42c04577846a14545ae8581093e1ffc808857707460ff45934577a4420e345a94565846a2d7c6b7901b05df127c17744478aca13ec22385810ffa40342bd858107aa0d742bb458189f61454295857f893e126c6a345778a2a1ff43ff900d224a40446d88389056e325462c849f07460e349108c88888f2c640df8b5c8803145400f8173075e100411a83d7004615dc27d844720361ff401c852b093634f2223c4fb07ae08d45a98039092a1ffc80883fb166e0a3c30c874908a212442238b270b760e8c8f986708aef008c1eb823516be356480d87fd0899100600f8173080215dc27d85150ad615ec80687890ffa216401c852b244e123424d87490c3219d43018d3c8af736c49fc8c688aef05cc00f840109f6145458c83d125d62d4c22684950ffa1ffc41188512022186439286ab0ae60a4c57745738e920d9c2e386710dde174c34390d48ad70ebc1fd440196be325c6d8900d0ffa11349758d58806b066c813814f0069007e00f8c3d08020a9c6b44401987a05cc1d78401053e1d24a688bd6880330f41468c92803f145400f85770ad613ec2b984010a2a106427d857b2a2e34122bdc515083250a414f8bd88803145461f849f0a561ff480693f90802304a2bbcc41054e35ba2b9c5150aca15ac2b98419051a32522b9cbf3281230fa2b5cb0508322d722b2cb5f192e50246b7401f82e6007c2b28343075e05022b2c3af07f6091427d856b2a2e1592122cc41051a325a00fc173075e15cc3a483fb08a2534408d86f50aee04dc1e9857b053e2eac5ed8b9b003e4fe41d382b30f061e241ba9011048a1c2a2bdcc1316f2042403b8579810e3b722bbcb05053e2bba2b9c173075e1d241fd811b0aca15ac0848f7906ce15b62b68bf3053e2e222b6c28d05262de22b5cb05051a2c622b2cc13051a31a22afc02d260e07b22adc0e10975077628781dc8ab340bc38645578a3e1cc435e81ea85d3153417445558c32153e1f190608a8303ac2a0438589f602d41c294ee841b03ac272820d0a8301b408e44bd8c02148437b813d084a110c25084bd27fd14fe83994b089bf2144393861920ad1306287860b084a110c057816b098211a226dc5ff274910061ae8846858308d416043ff82b205ca1fec36300010fee3a4874e81630e6c9f9407f80fe4514058807f09fa10041ff946909be1bcc09a91a309b651a426f83fb00fe050c0b943fb816201fc27e840107fe1bcc09a91a30a260fec1fe91070a81137e05884df0a26286a26fc07f016213f429488030fca0fec1fe854e89b702c42898515143d117610986ef0b8252fc02740b18a7e01fc058850328d228b2058c3ff080202c451986f500fe04d426f84db0eea01fc004845c89bf02c45198519142102c626f8a2d0172289ca3489d301620eec15289368aa7511c07845458c0e1c6229fd14500fd137e26f854514024cc429f895e84a7105420b82530a9a076493087348a8b137c03f853f12be4d8425989368a7f0dbc14b89d289bf0dbc0bc445da3c6262221dc5191e4d0dbe39f93290131098622e81e0814b0294055802680ff01fc130853f06de145427d83fb07fa10ec294436f84c214fc03f8a1b06de230c26f89fb07f60ff422a8541942e127c296843b90061f9421d89ea88ab544c0bc436f80fe286c29f826106de11544fd85410422285a2a0c3bd08aa27ec0ed837f0a1e1bdc28a84750ffa214490084b912b111561de851507f60ffc27c805708aa285a26fc6f509f2137a22ac4930a4a1ffc3f3948508a914fe03f8a108a63073c02744e38a1e138a1b8c3c1003109861b7807f06e214c41308a1b14221bcc27d89cd09be14fa130ca1b142209844618541268e285a2a0c261118611d43ff9011000e0a5c497936112b114c603f8a1e89bf10041ff81370a2e468a1b8d3e70e6e287a1b7c07f110d098628b813707fe100437984fb0f4a1ffc041407f89be144c03f826110f651a444c84fb0a520fec1fe88030fca10ec43f4261a8aa01fe26f807f0a62043c083851306e209841b7854113be13ec1fd83fd0a52200c3f2843b137d15064e283bd03b60dfc37b850900ae276414d855486df041c087826106de13ec08785410aa626d49828991055e28ec1fd83fd0e7a15122a9c10f00ae1bdc09d81070aa60dfc15781bd07be14842a6917a8aa70abc502454d8a9a42122a8c5211b3115069f38541132226d41fd83fd26d2151652383c704321f2c3f2854e86df144c1b74541a60a49ac4da436f87f60ff429488030fca10ec1b79305133d0dbe1b7897a84c3144c27c8261012a4cb42a2836f12e20f7c27c836f012a4cb4284809f0a82246a2a2c0950a12266c1ef809f124a150639483b902ae03e40ec436f872e0d3c1b7437189be01fc298817886df10041ff801906de0dc48d14531821605bc1fd83fd0a6214b440187e5087622e2298c49b117113de19d833d057a0734013426187f60ffc27c84950a8101fe26f826100fe0ff420085130992) (ReplayFast.packedGroup 6 0x322464c8b89078e00e43ff880920221d849ac81e104321a1c2e992c718b106361ef917b031a03c4279838f245509162bf82170546085c0ef801f048a033c1f184fb07160abc61f8d71046a14fa1c5d361064f0abc61f4245855e0a5c64a421783be13ec0c280bb003e091410b93c5280e347c6108495241e179c04f884b109a1fa43e1832708b1085e27d8d2b093e085c6108419000e177c26a925710964cc43f492191a3d085e695849f0a4204f49b09257042e32dc1d1952f252a347c2e98509015e05ac221836f88d200142584217a6c234bc92b831b093e4b8c06783e3027a085c9848d1e842f13ec29587ff202208d41dc85dd2a5e1c141b4868710461864143806d02fe085c1c5800305f9091605d8c75048a0c2e14d8d2a85cb0f242084245803e4d1c05d8c7503be06142bb807f1a5e0f4492b89c909f61bcc61092eb1a3e00e424a87fd0ffe208c42890110c3a187c3928245196e0e8c38587090bc61a243dd87bd0fb21efc3f088190d760d2415987b10c860a4c137826d04d22ee401583130f72171c2068e7d1cda11cc6e942459a5e0f4461092eb1a3e00e427d84951046200c3b5826f048a4f84071424580f23462076c23507720f8c09e92f30b864cd406c8283061603dc9c882b909e203b20f5c0af27b5077e00f80bb1a5a077c1578d6e831b03c40c684492455077e6968297192e501c1518c40830b02ec0bd417fa7221df408e40bb81760dbc05d8d6b003e05fc0c28d6903be0f6409e850307524c0c0048c3d199e0eb411a91e30efe213c38585d32062222412c80450726063c15892b906a20d245eb8d03002243ca0c2c0bb1ada05fc6b5801f030a077e0b78ace830b1bcc28183a9280e00246678c3d030a30f40048ccf03d6340c0ef829f17ad07ae8f1875f026a0f341598349232a4ae20efc37b06f24734a1341858e9253441fd8bd70c42340a0bfc0bb003e324c1ec817f053635a20bfc28d187a12441498bd6817702eca3380bb048a007c0bf816f0afe077c1fe8235075a0f6409e818515aa2a7c28a83a3019e4b8c94a820d0ba622241c94185905a06120efc4c309f60f6461f8a7b1886127c93985150a5a30cc24287ff0ba61ddc808925f258a2adc7c98c05012a03bc34383ab06c6113c9b682f91826105c1c482b9051e1864185417f8176007c3a4816720ce4f14a0392e30c660dec03694d107f6526c0ef8f6f248a19c205dc245003e05fc0b7873f0176148c9d686c128d642ec27d83d926520b94200844724e607ac31a86d90afa0a6c62c8c6919120acc1a4860909be4ae22bed30305362fca26fc213082a063c2be444785362a32172c523275a1aac39f946b0de60f6464a8d0515a20ea44178ad1026a0f242238cd10eea0acc1a487b10f7247b41178bd9298230fa0bfc245003e137c0bf816f05c915b624f84951aad15961d1952e85cb15fc27d82e515aa07d466a42e58a2a14ac3ff8777088e06c4172444799a2497c568417f888e137c1ec8749092205bc2b2817f093632041498bc482ff145427d852b0ffe1ddc0bf82e5951a497c62c417f89f6145429587ff0eee0f44411861902fe41ec1498a6882ff40443bb856d05ca4b1455b925f1f264a348df809501de05fc662456da0ae2b122b2c5651931130e261851515aa4c0c6b8444782de137c22385150b16126c2b692511855162e28a84fb0a561ffc3bb856d261e497c602456d951a0a3453d4447888e326226fc3d909be127c24d85831a8d13d63fe87ff10a24044393870b0c3213d226fc16f06c60eac1ec84df0ada14b43ff85898eee40448f792c5274e4a322b6c3ab09f615b43b4858909864c0c28a8d708b13310c5f981b1187d137e27d83d9151a2b541e895250b062b42122c24528ce007c122816f192e51ac6838523275a1aac9948d6f15a61004669925f06920acc3ba87b123da2f6c15394c11881100639f83d9105d091600f8d73048a35bc26f8c9702de35bc24f8d730a2a100456984fd0a561ffc3bb925f07fa334a26fc49f07a2549427e8588848b007c12284df0b1305bc56944df89be35cc28a84fd08a21d5c66944df892a4f146ac42459ae6007c64b83d10a2a05bc569858519a612ac92f8d590eea1d2426f82448b0f09bc071458587b2160e3a4882e803f007c0bc458186964a2a2bdd00d20364fe41ee8ce68aef0a8c9a144c388324944568440195a635bc0618c40871b20b43ff42e3856e47ba0d0c0af2091007e0d0801f1ada0b8c39f809885c7068400f93291ad9068600f817303421004261857728ce145c27d8d71093e10642958c430ffa403485e8d0905c60ab45ee42e3846a127c28b835b21e6000405e8cd505c60e8c2ee838d1ab515dea338b608987519c6b944018342007c0b98401098615dc1d7918109f61cfc3a7857b093e11840d78c688af732541498bd88aef32642308d7089872c6414d8b5c8803325c14d8d6e834305cc1d7801f03421004994851709862f7403b856b1a12042485e834d0d91130e1eb83af0ed110065b093f10e821b6c95941a1803e05cc0d084010aee145c27d833f201a1ff429584c3092a4ca49758d5a89870ebc2618577a6523262261c4c3265215961498bdc89870854223c28d188510069948b608343007c9948d72803f05cc1d79279003e10046b5800916b6333c1d181a1013235a41f794091926)))) (q (q (ReplayFast.packedGroup 6 0x1ba65b6920f16191b965b4920f16111b8e652920f17f5185628b815909f242f430a856518a113ae275856515091b8628b84f92a2e345465986dd8aca06f236bd1ef14b51b465b68b2f29b62daa367d51718dd07d60fa8c5e8b4316849c246cd96de483c5d046cb8bba178458546c7a8be2be2332cc712a2e2c8230acb1d2a2e31b2092c125061115b61dc86148127016404944d3877215b224ec3b709a501ee24e807a8cc7168c33245a7852e198a074c65501d10bc617885a684a704f41294483879a120a2fac3c50be911be9f2846e8d7b1bfc00f46bb846a43ca173c3dd05cd120e08784828d4f146c3ee46a58776180438c469987860f04633469787860f1c1e28b208d2713ec1ce80188d230e741cd8aca8d1f0f0c1e38c90870b0e741c2468d81ea4522342d2f118511a0e1d9877700a640041a1834b01de162459e86818d4647fa2bbca71150615dc559467f873a1ffc40490110ec2078438482190baa174c3438b23258e2ba22f3cced241e303a26ac805241e179c26a91908cfb33ac0d88cee8cf72fe4637839927e519be2ea81bc8cdb30940d88c288cd7015c0bd457d8afa05ea334cc4d0bba313a333cd65000e359a332c66318f20a9c5f7466385360a34612465d97de027c639463ba9d631f22d1c2af052e0a8c5fb458d8a2a168c393411f823e006215fc223238608a2104c235057d018e36e9498804b066c95680250446018c12780a301ad009601e8025266500d61d680350b1907be10481ef1f6918560b580af0c29184611a82eb046a184431d403586c2546c01a45d987aa12c206ac08701a910b6852948e857f074415f842c804313940e880208ab708d41d685d8857f0afc0e9855a8cb7074427246518d56186413b464b96b2545c680464797ca29b483d8bd08ab32e042ac8ae68c83359c1388ce08bb341242ec825884170eb40aa41f7893e358a0f9c1f304163be40fb8fa480d34a3438583a31545017e034805f045118ee8d982568c5f3e4c3828acd0bba2b7a316c16302e507561c4823703a901361eb8235075a41242ba804d0c1918860748fe70c9a3fba074c6490ca63fa206dc13f01d1035e0cd9375204d035606a8ec501b63c5a06ac0d701aa3afa30bcb8d0ab22bca30ac2570aea20e2308c2eb22cd15d612e857504ad024e0138327012516ce5908b1f161e2c742d98b168c1f2ae469d94052589182e33b86750b7603822ffc5d307664c422fac3c707822cfa2f8ca5b067e2a522f7cae103822a4a2efc5c529bd11ae20b80ad08d50fb611a83ec8bb7110c25084808bb3011487a45d19a4e32fc1388ab88b9b072c2ce454587761a642a2459d8b3a029c01344798df208d423c45c984ba096c024805886833d641a045bd893e125469145b38a2a15922d1d4b10b450d0615b83408b5b18242fb804e8b3b16740134469a3ea11a207bc0f70395082e10581f28b531b7c37582f88b4f000ca1e45a59e12065c4078fc68b470f44a80416d87c605b22cfc34b069e32ca2cec0592171166e11a85928b2f02a40ce825a8b270ee481e4345872e0d12193c0a3064d164615e814a8b1f06dc189458d86c250e22c5c6ab27bd15ee08e81d88a83007c3a2817e89e30af40eb44d782fe1316a34801e894f150413e446f8e860eec30084c50f521a442534203888619fc101417f82f605fc02b801e87cb17fc2878467094202ac1f28178864f02a4013417f82fe0c9a1f2c52105d10c2e8f280f085d30ef409d86f705d1064e2908160830b08ec832824e82ff0614185823509e2007c1dd86f70b1605fc1578d71078e064c568839b09fa11b42378cd12626409c68280950696135a0c9cd71078e08d400f82c107ca355c27c844d2962202430c87610432334434e93350336409c1b281f12972064a0bfc17b1a56162c697849f061608d400f82c11a3e11343fe87b10af62d0c09d823507c6052c1588d1f09f21bdc0bf458b82f24d84185428789fa13e4562417f82fe32dc1438ce706361ca410e457f80ee0a3e1a88130850f0f8c1e6828f0692186406792e30bb60a1a0bfc3e3046a045c673828f0c32033c971828700da05fa2becd2102f115b61ab819b056e15b4989457786be4e222b6c02523fa50d411b80f7004d0f96260856c871718ec31883e50b8e1cf498a872f0d7a0382193c38b064d13c62788bb9055a34aa223c55d057500e683d904d00710e2e15182a71a550c9e1938c2086170c2c2238c7486170a5c18542bb8716457a129c6f90a46421425482bb07ce094a234d1bf08d1082e10593368ab3145c3b1833e8a7f17742ef8c328a5f171c37744f1855e0aa45ec44df8aba130e3478833042d12c637d909488e71bec15d446f855e0aa46b88b5d17b201bca0c8d04889317ac1c5c8250715111e1578c9480ff01fc297418180fe06021c7c07f0ea90e2e03f87a6848f01fc3de424580fe1f6210bc07f0f75072603f874c836b08dc078417d8cf2174c0a6855881cf0eb41fd40bba5221e1c071401f803e02ec073817d1a520614a0382a31879061669482af1ad105f607380bb1a520a5c64940e783be061400f8217048a0a8c1c583e309f6033c97193c5280e18cc08382a902ce419c92d8b79036a07240e3837b023a304c0a8800f01ce0d2c274817d02ae1a1c6029461048e11bc127438ba68e0e2c14b8bf2871713ec97582970552) (q (ReplayFast.packedGroup 6 0x4ac2127c35d056e13e426b84950a26149c3ff8777049e0ab456f427581de113a127d2b120f603bc15686611af501761278251081201743958ae0849f093c56f8aa70aca1cb2127c271055a337a0dbc4f909ae1254289852710021dc43ff8777075a05cc1ec80e70e92160c3b4943904a20d0c03b8131021e2acc1388cb280bb41ec320404d809a51a402e4189857a1ca40eb41558d6e1fba0a7c1b7063101760b7805c80c70314078405d80ba125426b84f90a2a14a43fe885123a220043b887ff20221eec1d7813b0ea60f5403186e503620d740a78155056e09d40c491ff288e0bdc07782f10476093c0e892070672041c069812d034601dc3ac4155892a05540fcc2a716150556402856515f5053e57c8805163d018e27c84d70f76145429487fd10a2474424a805d0ea60f541d7874906ba1da4a4d8759053e0a4c57c405d82de135c27c85150a521ff442891d10f76018c0aa83fd00ba054c59e8565164501761fe823509f2135c3dd83af027617641ca8b2d16d2103c08683af046a15d40a7835d07ae04ec394869f00ba07e2207d3fb055a2bd21cac4f90a2a135c29487ff20221ff442887bb072a48842b283690e4e18649fd82ad15cd0e5611a83d7075e04ec59583a30e521c2c2e9888903f30084278839282ab018c24a84d709f2145429487fd10a247443dd815502a606c4588415589ae018c24a84f90a2a14a43ff90110f760ebc09d83d506ba055458e8b1f0b66177415b8705276a4ecc34380d303e200b40f6806d0231055628a84d70a521ff442887bb07a206fca1987270d564c145b4835d0a52200c3b587ff20220ebc59583a30e160a4c2e9861702aa12ac5a7406389ae13e428a85290ffa21448e888010ee21ffc80887bb075e04ec3a480e7167a0e541eb823507fa53440fc8b2315d218441d184dd00ee1c2438582d71b521ca42e98ee707261bb4a6e8062872b145429487ff20221ff44288b1107a250cc39386ab0c3215cc1498ae882ab14240ab825d01f217240e6840e809b51a4026408587621da2026c495098a13e428a85290ffa21448e887ff2022013405b8173010a1ef40aa85550a4a156c4028a7f0f0e0d7491085650e0a0e5453a868725c636cc15b85528ab71e2c540455589f206fc1468a7e82ab05cc262804d02aa0756a1783fa82ab145427c85290ffa21448e8852502aa0a3453b41558a4a13e43a494330d560d740ea8555075612d40f68155270a1a8c7a24555851a29d2292c5150de2201454941d589f21454a1986ab03aa07d61468a8083ab13e429487ff20220a341d187090d0e0a4c37785c714b9021627c85150a521ff442891d10ffe1ddc39792b10072493c077844f183101a6067820d25c50136a348495098a145427c85250ffa21448e887e302e60134034808515620ff43ef40858a2a13e429287fd10a247443ff8039037a17740ea406989f201a401c8d11036231ba034c1bd03622a1a026c51509f214943fe88510ffe1f8c1d68173027a01a411a83550bb20d740fa81230ba60754552854f019e4b8c086804d09ca02142b8805d06610756808851509f20754385412386aa08d41d683d9027a2224824855b04b20e4c183921f21fa1aec02291b3041a0414a69812283eb1ddc28a92b503ab0da42aa872680d31f8c28a84f90a4a1ff4428817303ea075403485ef15b907561ae83ad07b204f415b93b3276a034c30684b5022a044c444931303aa4cbc02c40698a2a13e429287ff202201a42758a9080d30d7428a852510061dac3ff90110eee1ff442883ad07b20f440df94330e4e01a435585d30526191c3ee8abf0957025403c858683eb145427c85250ffe1ddc9588039095603bc22781f5037e33723f1c495208e13140b983d901ce501c28a84f90a4a1ff442891d10b0612443ef8a870526298a3efc039095632c23eec25d04b60e2411b819d01e20cea249cd132a2e2daa0d7c51509f21f6424981af0f76149459892af0ff906be5a181af19cd1f665a387bb1a551f5e5fb920f19411f5663490bd1631051e0cd80d7028e0bea3e9c3590d3a4ecca2380d301e23dfa38ec7ff0eee478c38e8b2e8f9f2dac3d48ca28f7f483c57e47bd9562201453b47bb87a61f6a3d7cb4b18fa34bc3d4c3cf0fb51e9e1518c108f4b0d4c1a78b988f3b0d3c3ce47a3854630da092c39b09fa145c1e28529003204949bf479fa3c632d2029c7ff10121ddc3b08053069633fc60888f701691e761a58ca88f3701dc1a681308f331d143fc4793a48230da3c8cca924be2aa23c7ca5323c62c92380c70114f11e36a34817a8f170a9c56e47878072177453f47659fe63ccc83c809d0bba2a023b1d34d02611cbe83d872e88ef0d6c23b436186c2526a334d07d0e9d178633488050bc235ea3adc29f177d1d6657a880515c51d5e68a880518351d5659582a515f51d4e57e880516791d464028c250aca2ffa3a6c00304111cee04481568e730d2c1a9867f8cfe2cf2399cb49100a2bfa342c68515711cbe8f192f118151cb6a348ae08e572b7c2b28aa68e3f478c9788c0c8d1b04241e5868c8e3b1ff43ff900d0eee42f48f18cb286ab0d54000471b8a2a47a4390471582de2db2388d2c525e2313a387c16f16d51c3602b8d668e0705bc5ab4413893e104c0034701a3c6300a37ecc5723c62a2a26ac4f909a91bc6539803917f1) (ReplayFast.packedGroup 6 0x2e845738b81016a174c0644035952e2a149fd8a60805700d40bf92570056014469c807f011a04a4049813b09f205fc92b84950a4e20043b8869d00e633bc06b8bc106ca0bfa039c11700e61eba046c03502fe495c01580511a7213e424a852710021dc43ff87770ba202340658093854e30a2046c08d197d01fe69c84f9092a149c40087710ffe40443bb8d3b0c1e201491094db0bba30a41b48cbf0e0a1f6c3438b4b00e633bc06b8bc103360d949804073856e0d6402691791781014601a802b09f2495c24a85270ffe1ddc039868500ae0142039c051006a00ac9f284f924ae125429387ff0eee0a242e8405189f200d40bf92570056125429388010ee21ffc80887771a76183c402813b185201440398cef022e01fc3d74073821e035c5e083650b8e4ab401280730d0e04b438280ef0bfd01fe1dc813b056e0d641ef804d276a4ecc5e084d326c61bec2984051a4ae125469d8805185213e429388010ee21ffc80887fd201a32fc1d1870b0ba6014403f808d99de043c1a4808ba91e347203fc3b92062028c444823507ba03241048b4b072209f2028c4f924ae125429387ff20220e8c38585d70a121c244028c29077220043b887fd0f6220244f18c7d0f5e0314677810f06920acc1e48313026204bc0dd805100ea03bc079807f02ae0e3c02cc095088208c405f808c805700d40bf80590056024c045844d0ffa21448e88129049e33ac1538c0e849f1a7412f83b70dee05e40d7d31306b2173c83893748117022c049c02b00b200d40bf9257012611343fe885123a205ec0d78663049e0a9c675424f82fe1254226829f013e1ffc3f387fd0fd613e40bc824f019e4b8c083847d0ba6116426c84cb0d5648f2127c2a7177906be1de844d0ffa21448e888010ee2125427c87bb181e2bfc5ff866d17de033c97181070afe2dcc91e80eb8daa514a049c4950ea234dc1538c26805704a401593eb0056022e094803502fe016422687fd10a247443ff9011260a179a015c03502fe04a402c925700ae11343fe885123a21ffc808849509f21eec39985e7011600ac8c38093100a1d6a049c49509f21eec399844d0ffa21448e887ff2022179c8c388010ee22dcc03b83510ec500ae01584950cba31ec26a8bee8057024c321828d09f20f44a77861d28661acc356844d0ffe404440187e50ed612544908c27074602d438485e30392307440b80790056093a049c29f05262fba045cbff100a32f202cc4f9006a05fc3dd9257025204ec1dc8093092a11343fe885123a2022c02c81af19d619f4631823507c6033c2e1905f0c32043441183692a5e33b4287854480b30ee409d8359056e045ca1a93b301d60f7c9da80d321223dfc0368113064e0164989814b000612ba075c7d903622c4a045c03502fe13e40948093089a1ff442891d10ffe404424a813b040a06bc6758ca70cfa536c6318ced046a0f8c06792e30636052c00780eb0116009a102c129006a032a049c4f902fe1eec24a844d0ffa200c428876b23a208140498b3101da318c2c6932d0d4602542c38077174a0d942e38024812708141dc813b06b20adca1a93b302f20f7c9da80d3096a04540898059262613cc4208092840b05fc22687fd10a247441448179019633b46539407089a1ffc80884f907461c2434480b50bc6175c4cc88030fca1dac3fe8851092a318c2c682930c3e072440b820519c601e4127c43f08a6161a0a3c0c9096217f407080d92849032e0628178819308d41ef83b9027640c444480a304120e4c13e80c9097503163948509031a058c06580c5039602248fb4129806a05ea02ec69d0a8d01361ef8359056e4ecc1d9813d276a034c7bf810700ee04b40778680806b013402e84d7006a04a40b7946909f2144c24a85270ffe404437485e10fb60da43858c4f054e35ea094c05d02de017426b83af006a125427c85130a4e1ffc80894690a2613e4374951707f61d5a042c10b026100d602e84d709f200d404283fd260a05bc27c849305361992042c16f09f2144c29480850ffe40440a194690dc21b42042c16f02520f5427c81470dee1024042414789f2144c29487ff20221ff480686d1263e495405e81470d761f3c63085651949051e5d18be70aca2fa2094c16f00ee51a427c85130a5220043b887ff20221b443ed810b06d204c41a88cdf2a5e338201ac4d70a2614a4400877101ce1d240b7811b028e160c2288035077e04a43ed80d7167d051e3a480e70a2614a44008771049e051c2488367077e1f6c5978b3f021e0d247bc424f80ee035c59f8cb302160a3a0dbc34d0b1d021628985290ffa403457b80850251051e57b9517176504a65c887a915ed035e087879a810b495405e802080bb0174094808501ae2b7c1538a8281af131496b87ff0eee51a438840858e9205cc1ec882f092a035c56a8a830a26201414f8ae1010a094206bc49509f2125c38f405d892a13e426b85130a4e1ff43ff8801201a1ddc8088771036e093c02e836307fa051c55985f1021e0f643cd8a710812066c570862f0d0e035c17d8307243e010c2bd414787fa41ec13a946906c62fa4351814684eb0ab41498ca280bb1ffc3bb87fd201a13e402e83d707b21c742f8424f836e13e426b84950a26149c3ff90110eee090418083d506ba017415b824f04ea29c42bb917915c21a1c317427584ea))) (q (ReplayFast.packedGroup 6 0x9402c817f0a26149c3fe87eb268e198c067863f25c63e2408386ab099a106c1614059804a00ac0d7852301661cfc0b780b7092a13e400f85130a4e1ffc80893470a720164251876480b31254927920f0f15009601581af034e0094203817a804b069c0d7802b268e4d8403a802b035e069c26b851309f21254293880310021dc49a3823702f601649b0875d0ffe40441f3881d0c3218e431a802502a6035c5de80ff06ca155c35081fe81ff054c06b8bbd0c6a18e437586df03fd009624a84f90bba0a6c32c87050b561a1c1568025170903ce405822680b30ee49b084f909ae1254289852710021dc43ff90110ffa1ec4404852307ce04f437c824f0d561cd4284872908f642fc083805900eb31ec14d8d3680b31424118829b02a632ec1e4834905661ac41d18313026204bc07f87090e1601d407981570d16175c02c8180849f13e424a85130a4e1ff43d8824f18f633b410b8cbc849f13e424a85130a4e1ffc80887fd0f62093c118c23118f1093e127829b1975093e2898565042e054a11bc0c502f508c6a6d8c52804b0d940124217821e0b920d3c02b035e069c01581af26c206bc0b7802b265213e426b84950a26149c400877110061dac3ff90110fce1ddc3fe87eb035e148c1f394c10e7e51ac9d685570d561b6410b882f04622a442758a92846313e424a85130a4e20043b887fd0f6208dc1188ab0846f043c06b83c908222982118c6dd152d085e04e92b120f609c42ca84cb09b2116422b85d3081649f4102cba101ae32c20d7c1790056085c1028495005613e400f85130a4e1ffc80881af0a721cfc11886e50d96128c7f9423189f2125428985270ffe40443fe900d263e1f6c1b494670fae0a9ca978bf8840b00ac102821789c605ca104c1dd02e50816015946700560f6c39f84d702e64ca4a60882f09f21254289852710021dc4015820504122bd406b93ab1679082627c84950a26149c40087710ffe40449d5820929b6156406b8b228413144c29388010ee2054c06b8616840b13e424a85130a4e1ff4806931f2756185436741e981ae2c420ddc2b702024cb4a3f8357093906de35584ca836b0f240db41b1869a3de20d7d3290055069e29180b2834b40443bb93548333066c37c83b3262608dc1f082b7027a4ed40d381a5033203c439a8341217d052e37c86310e824fc4a8781e9064104a6314862308b903b6a358172806b1cfc3a7402b805600d409484950a5a20243b080ed029606bc15782a3183631342ea93eb189d06be2cf81bb283a0a8c60d414b805600d41f4817f09f2125435380ed035e052c15482af05462dfc8c38c4c835f0a8c586414b81da00ac1f4817f092a14b440487610ffe404427c86a7025200d40d8814b036a143c37b83b5035d06d614b86e2829706d4a6240ed80560fa40bf84950a5a20243b082a90a2604a40a18035040a08240a5862701da01fc1dc823502760f8c2e180ed055e2f9c6bd859b03361bdc80493910c0e070c218414b846a125429688090ec21ffc3d584f90d4e04ec2cf82af042e0f8c118814b0562093c2378cde849f143c1cb834502a609cc16d86a4846308c465985d519c108c61a2940702a5085e2fa8219165d08261f4817f09f208241a5829718e10826a7e8513055e006414b839d19460a2465241f18d2e08620ddc399072e30320dac3c30516086460641b1961a0a2c590411f8b36070c35d40c9856e0f7c09e814b046e0ecc9da87d2806b00ac1f484f9006a12540bf86a72a3a0a8c35b82a9025203240d88afd16e20a5c5f681b518324fac08f41b586ca11343ff901109f21254a58861926b21a1c9a881f1023a4b8a0d8c035260a04a20d7d3eb017d032622682a90ffe1ddc9e884f9092a52c430c83e902fe547435b86a7260a0a5c0648289023f0abc0a940c990121d841e3851509f2032403f8c6f0a9e2cf2064c7ff20220324076867e81932e0c63783650b8e4d643438024817f1a740d794f081270ad410b408d8e8649aa03fc39d2a5e19ba039c1b509690146808839d26b21c2c00c86870ba60d0c2f491e114c500d601583e909f21254226817f0d4e547415188090d561adc3b0833300a200d43aa8c0917fa06c41558beb16de033c91e403580a200ac22688090ec20ccc27c8495296218641f4817f2a3a1adc3538035195e2c8c0d8854f18a100d622688090ec20ccc27c84952962186401a93fb055e0aa45cf403589f21254a588619089a20243b0833300e6547435b87ff0eee4f4401a86a7018a2c3a01acaa3055600d2039c44d10121d8419987ff0eee4f4427c84950d4e06fc59580c515450146015844d10121d8419987ff0eee4f44151805100e6015c53a4073889a20243b083330ffe1ddc9e88073051211bc5424073889a20243b083330ffe1ddc9e884f9092a52c430c8291051218045308743278d0146015844d10121d8419987ff202213e424a94b10c320fa40bf951d0d6e1aac15183c70a2a014408f8bfd052e0d0c1a98beb090e1b32028c02b07d205fc028839d089a20243b0833309f21254a8e86b719621ffc3bb93d1154a1a9c0628b2c80a300ac22688090ec20ccc3ff877727a213e424a94b10c320fa40bf951d0d6e1aac35383c70a2a006414b834306a600d40288739280e3142028c3b900a24fec62f8b0f016a0f7c2e987dd0b2e028c07884f680a3) (q (ReplayFast.packedGroup 6 0x9340e08ccb06aa323a08bc025044e1ffc80887fd10a204f428a81470382001c1ae81230756079453c81171515048e8088025028e001c3bb8701075a127c37e8123105a174c54e83a32529051e3bb8ac90f26478c1d6841f1991014e012805100a613ec9ae8d631ab2023613d8057a01a0bba029c02500a2014c26b87bb044e2d545ab87ff2022015c5a0805b878e078432494ee80af1eec01282270ffa21440e08b1716ae1ffc8088007160608d41dc91d1166a0f7409d851506aa2c9424f83a3252a174c444802107260af4156884108ee2bb2029d3cd00a2009402981af0f76089c5aa8b570ffa1ffc4288777202247443c787d1166a2c0c1d981e480a74f340128ac51ab22d4c6ab81251a3e0ea402d80b50c3614fca518c8880a3009402b805100a613ec3864057811a015c028408d804a014c27d8d5909a2133c028808d1a4a051c665930519fe05568e8810f02a9051e01283330f9a1f0c211852c811b014c27d802500a2134438180251ab2042c13d83d3201a0bcc3e286b719fe4c1466583331a4a1d240b7808c81ab4e2c3cd408d804a332c6ac83af16ae042c13d87850ee21ed42bf848317a6532c67f405380a2015c028813b004a014c0468d5b1ace089c1ce87fd0ffe202480690110ec24dbc9ac93f316b21a1c68083df01aa0ed41ac82b700e647fca2382f718760bc41458185192103560128d67073a4fcc6808051199a086434780a9054630ea046c05300a2009404680d509ae089c2b187ff0d5a1acc35b9011028e4c1467f41478ac61aac1e394ef058a1454012839d26b2078400c86870aba172c1a180df1346130a06fc3b502760f7c15b84b500e647fca2382f701e20bc411d829705462fc206ac08d004a03543dd85630d6e4c1459a40d5878e14546ac8b53073a16049828cf8811b0f1c3218025011a135c113856329de1ffc40486ad0d661adc80887610666332c4bf8ca9073a4d640f083eb0aba172c3d281c9230e208462b828b0bd5023626b87bb044e2c9440487610665014e01280531a4e01440b7874900a20ebc0128d5b16b2192c3d4835d29363242029c05100a6009426b82270f761ff43ff885120224744046816f260a3392046cb4116ae2cd422880e7162e2c0ca1994fb0d561a1c01681ed260e1ae2029c02509ae1eec02982270ffa21448e887bb011a33940b78b34811b1eec04680d502de307c0b780df230e0a7c5db40df82de0a3463940d596822c0c1d783d506ba1da43a48aed06a206447c680772371023607380c51681014e65a816f1649014601280d500a213f49e68acd011a2a7419987cd0f865254296405181aa00940288053158a2b3411383c70ac6202435b8761155208643a18a9d27ca051a029c02501aa01441cd8053044e1ffc40487770ec240048f193f301de037c6668d0127ca1aa461d84b706ae0a745ea40df88fe158c355808d06861e9434d87430a5d014e6ad83c708da023466240518d2201445628acd035e2b2c2898227078e158c05a87ff00321adc2e9901106a60d3c554870914ce2a743439187258e2a2c1458a7880a31a4409280df044e1ffc404877720221d84a4091e327e601446b38b59199a34040f08271049630ea028c691044e20243b093f30ffe1ddc8f190110a260f1c23f856329de0d4c35686b3049e09941398cff00a2014a139d011078e53bc127827104e630e45e9828b230e323a139c3c729de02d411887090b9624ac26f42718d4601ca132c12516ae1a0c1188b02849f25fc66580b50e12172c26f40df93f2356c6ac8515078e0c441278cf9069617542748f2701be1f142ae85cb10a2538c35786b50985093e1888cc50d4604945a98073186608c697080b50ffe1ddc47b40d5804a035427e93cd28d22ad206ac231004a089c3ff877701aa1d0c935946904a1035611882270ffe40443bb87fd10a205cc01280d50b0a349c55a8d2523a23e4c672868700e60992049c6f507a250cc3e086ad0d66024a126d2411871035611882270ffe40443bb87fd10a205cc01282510e92093c5668acb153a47441d18aa9016a1c24073835d0ba61a1c05b8701049a1aaca198a8b230e033c06a424d816e1bbc2e38fff1576021c03c824d1dcd093e8f18ccd1996474465480e7049d09969878c1e84bf0bc411d802684a31e7c55a424fa61e1c02118c025098a347a0f2c35905c506be56687bb14a5069e84b85990b4207920ccc0f5257d060628b868c82db04241a482b304c904a6361939f06b204a20a3c3b70d3a4b341ac82b70bf217b4a3e80d30a5d02a61ef83b9027a08d40a34073876604f41ef8359056e47fca2382f7276a4ecc17880d300e501fe06b8af480570d243914025805600947c486d520b50096015802500fe02a42d140b98546312a054d3470e7a0fa427c93a101724c9c9d583bf01521f343e1822702fd02a627c80a9044e1f6c3ff901102da17543df40a981521754609828b18d105b6585828b0d8d02a6620828b192d01fe01284f900fe1f343e18227033101fe0158025034e06bc9a3840702b20fa40bf851300fe0a5c157818080ff050c062807e814702a405180f102d9089e289852883ff05441b941a7a8aa00920ccc3e902fd06065b49361194104be351813d07e20d640cc937481ff1a8c2da40758786086202cc73d0c620e2c9cf93c0804b00ac27c8495035e) (ReplayFast.packedGroup 6 0x60440487610cf602c41548a93171e066c0f5418180a2136c0adc165190904be108817a822f056c37f8181052e317408b801f025e144c5fb9251260a2a420c0c29702b6379c028844b073a13ec08b894718c20f1c26b82270ffe02d496894ef20220a8c35986ad0b96111c9ac415d85462faa08bc051089613ec37f801f044e1ffc3bb9011022e4d64343855d00e605741e38bfb261e4c1454a415d89f6533415192d129de244c35986ad0b960aea0adc15b02ba100a0add34729fa0574028815b06a60a5c6388b830b8e12841c2415ba9fa0e7427d86ff02b60faa0aec34b0dfe13ec1ce941d02b71f343e18227003d055614b8c5c828f04dc08494ed02b609ac133921a82530acc1e4841c824748747ff8670801f003c30940eb8a0e03aa090cb9d05662eb207fc191175903f62e2819f045503de1ee81c706be034ca1f40f38b8217f433c40ed83fa182a075c3bb0e324e949ee40df846a0f742c840bd8e5202248fb802681070d240cc91e280a300ac00c80512826037a028c02b004a032407580511a4a0abc9a38d6280a300ac075801f004a014400c80c9010613ec11387ff101240443b085d501da4d1c05e40ed804a00ac0288019003e032406f808301d613ec11388010ee220243b085d501ae2edc1b283b5033603b485f9037001e4fbc013943100da03ca076cbb701fe03f407b40eb819205e2041c51319fe339427d80830ffe40440f093590552174c3438ba906ca17a43d340df82f60326015801901670f6c39f882e803300ac051853d09ae144c028802b004a02cc06480191952332c65a84fb073a048a00cc4d70a2603ac087834901da0e5c1e0834500321f143e684d10fd61f0c26580df0d561cf496740ed89ae4cf411388010ee2523c68b40eb99fe339427d83a30f3a0abc00c8cfd21621a62064c1790167028c0b784d700a200ac012811b01d6032439f80b306923de436d82ec816733fc59a84fb2586519c63340a380a200ac01280a3024202cc0bf80ed0d561cdc96740b3824200ac05185230165048601280510056007c0bd93cd044e1ffc3bb88010ee2144c0908ca9153a043c3cd9251173253043804121a79a089c4008771043e2aa40878349291e2aea051c121014503b628980ed19522a7465a84fd0736048e3ce837081db087c5548ab5021e0d1493187f681d7043c0858b34819332a459288371995028e0288025279a028c11387ff0eee1e3ca8b87908147356467c8ac516a60604662405180a24c14028802b01d6101c06480eb00a200ac012801f1bce037c3ff880920221d8407680a3022e0abc6b1411789f60782051cde7022e174c05182af0f45028e291813b077211e481882bd0145045e08b8cc90532315a08bc21907860abc64640ed9bce037c3ff90111a4a031405e40eb819205e206fc2270a5a13ec0fb40b3816600aa064d321005502fe994802a817b348c0038c1e80a301440bd405b8e7a04a2028c0ed0057014c012802b1a4e01441578d64805751a401280531ab6016c68080511ace13ec325816f1ace13ec11387ff2022199c61d88010ee21ddc0878acd0c5e2adc962928d00561a1c07780950ba6333497d80d717a9016ea34802500a6356c0288d6709f6089c3ff87772022199c61d805b16b205bc566862f156e478c34380ef0d72333202dc3ad09f6089c3ff90110ffa403408592d50f5205741b48c91017a1c2c2e9882d11120084566405380a2016c029802502fe023467e82af19c9023628a83cd0d6e055426892d080a7014402d80530dee037c28783bd022e023407580c9017d03ae028805300b6009406f811701d60abc66483330f9a1f0c409852c81d7023428a80251a4632d407584d10b7a0a6c2968c730ffa20043f5877125c6482409140eb804a023469182270ffa21440e08c7310021dc465a83bd01d6048e06792e3247a041c2bf8bb6811b009404681bb004a0abc5aa80a1199102365a0808d1a45045e02d817e81bf045c02d80530dee01440128123027a0f7c06f8025028e13f455a82af1591051e11387ff10121ddc3b0825106660abc664412382460174077814709fa294c8c98ab4828f06bc3dd822706122d02091c12309fa294c55a80a11539048e0d787bb16821404592411780b6014c37b8051004a347c1438ac5078e04942368b53198a04f41ef80df876e0adc9898359274a1aa42e782f7041e41c202dd46900a70094028805309f6358c02d82af2679016e02981232799014e029802500a2007c11387fd0ffe214480891d1022e051c06f815319fe016c67240df804a089c40487610ffe40443fe885101be07040c28d25191e158c15583330d562f4c1738cca830b009411387ff202220243b080df000e016c0628c1e81bf14546918d63078e0e742b1801926b20ccc35583430d0e037c6644147822e048e0b78052822f00940288053003e089c3fe885123a21ffc8088777022e051c0918ce500b633f20a3cacb1ac634948f19001054a0aac66580ef187203fc5e94123a0221ddc09e81230382001c02d8ab504a231cc60f82b70efa0ecc00181a48247348c5648691062208c49ac8cc9186e1a1c0394117804a014400f82270ffa21448e887ff20221ddc08b8aa919fe33f496287d1251a070404a8c110ba641246334117804a0144029801f044e1ffc3bb87fd10a2045c5658d6323c6))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec11387ff100240443b8800715f2530457281a703d1014e5fd8ca30832329201bc1790067014c0358033004a315a019c05300d600cc62e849f00c60f6401b8c610a2a01cc62f84fb2a4214ac5f587ff10060eb40b784d70eee1f94542808d090a1fcc55b92c518a2174c34380ef012a0d749b68c55081601e403d843f1702191438d86ab0fb901ce019805300d6317401b8c610a2a127c031816f0e8a2a1495d924f17d500de029806b006631740318523006e317c0b78a8502ea4c0c5f5406b80c600cc0298091005605bc0ae8363075601ac26b80730ffe06642c48ca5011a09c46374199952a02341388a8682ab2a545488a7308662a4a035c06b09fa05543ff877724a62fec5fc81e517da0606046801e82ab14b4294849f0a2a328a035c06b15250246200806280e714b424f8a9125ae3252035ca91082629ca031c03300a602446298063004a31ca031c06318f205ec0bf8513080e31ec20c930917dd018e63e802b18f2145424f817f011a14b463187ff06b2018c544925117de14d49db8c7a80c705fc046930518c5013606b8a5e80674d1c02980330b0a318428a816f150a3164046925118a2039c5f5403380a602446298c7d005604f426d8c7b09f6007c046822718c620041ef82b706b21dc403183b300e64ecc9da804d0d2a013c0698b85039e00ca031c51517de49449828a8880a701ac031805302aa01440c0817589ae05d40dd88010ee21ffc80887770a4653049e790bb275a1b042d6820503ce2adc9628f9301de0254343819883cf298406b8a968377089c96b84fb15490606035806300a605ec0aac019029305ac29186f9027a110c25640a383da2a92035c0630122014c0c081550a46028c0f3851303d6052401b806a8293144c27d82270ffe1ddc80881bb0d0e07b455b92c5251a03bc04a814883db29d420c8aa283d72ffc9288a9883cf007c2448cb683034d1c029415582de0552072c16f197d01ae55292511815014e031809100a601ac0c0816f01ca1d1495d802a81cb135c14d8cdf1546039466e41e183c208a20c0c06300d606020f0c061057d06eea7d8f9314e9060614d828d181101ae0c0813d00d600aa0c0c09100c6014c0c0951300550606048806300a606041b3816f052606ea0c0c0630122014c3a4802b0942148409e81810b8e069433b418784460e1c909418180c60244029874902de00ac0c381810375061e2908f6b030e176a0ddca6116de2e8c5d08093003d060604381e71ffe07ca029ccbf00a6055426b81811976060e0e0849f2151060665f86432a0e32f407292eb153105561468bfe8293174c0cc406380c61004031817b02aa4d1c33141278382474467540e587a213f496894ef0d5a1acc30e814880c70394048812700c601440aec50b0f31049e028806309b60602031c12702ba05ec031801f011a060c02883d109f653bc30c938d027a0014290854d2841018e093815d02f6014400f938d011a018c27d8183a60a33b2031c3d1037e50cca7781bd0d5618641ef8359006612d403181828337072ca10415d80a2049c55c815d25d618ea0aecd391a76495c20c93091851049e0b7815d07b2160c1e8851500a20f6409387fd10a21c94247819b0d561864019802d0c5a060e2908f2528b505760b7858505362b7a0a7c343029d049e296849f024e14a2035c6030a4201aa072c0e50055052628a84fd0a521ffc3bb925120f6145427e85290ffe4044a7786f5026a0ea405a87090306111a072c09101ca05240ae926b0a824b5c3ff877724a61aa421294691851057627e801f25ae1ffc3bb901110021dc40f5829b1a7231346bd83a9258a2adc384870b012a03bc34385d30d724bec68980d717cd05260a483d109fa0574354842529de186ca348c2482bb0f4428a86f509fa04d400f94ef286614a430e861f0c361ab435b87ff202205741d480b50e12060c26f415d989609c468841498a2a4942072c143029213f404881ed003e03940ae83a925ae1ffc3bb9011258a090c385415d8a4204f4627860300d712840d291610bb601ac33941498a4204f425e815c81cb0f4437a8643089613f409a801f01ca0ea496b94ef286602d43ff861d0c3e1ab40f040e58942148409e81a522c20394301846b03ed039625081ba81270f4437a822f074a13f409a92d729de50cc05a87fd0ffe202430e86b70bca1ee43bb8183012603940a441ed827a050c290824102ba07b20fbc0050a9907b600f81eb8a2649420f0d01103061c242ae84488377309c61783d907561d2403c849b0ed2021c78641af804a332a0d2c62b088611cc0fe8097082a4d220cdc1c1037a474456840fb81f616a20ccc25326d90616975805082bb142c1db93d3295e51c4270820300760c8a0aad30900a104be54191d114ed045e35f94be816305ac3b8901881230abc08b80b1025e01440ae81550a16523437b83df06b20adc1db869d0a6a53c498994890c0a17cc11f84450122034c19d909125ba073c855908682bb045c058815d025f0fa4028812f030a0a5c62f418580a2007c14b815b0ffa0f7c1ac8de7194a2144a7186ab21220f1c28987270c32148425084431e4a1202058c1170162061466e8caf07d2066466f87370af90666046817e830b05741f48051030314d4331415d852e3282058c29700a202c462f950702b902c602884db18de) (ReplayFast.packedGroup 6 0x85c0de40c9803e016c291816f00664ca410f8a93012e1cfc9b493ad0a5a2ac435587fd05660d241e4810f2055016e01b932900b6004c39f801f0a2603245968b2b09f6104c2948afb100253043b88ae701ae4eac59140c9867e4b0c80684fb0ffa11d466e405b806e032499481fd003e1cfca60805b09f60e8c11387ff20221c2c2e98173015e1434394873f07b6147c2ab8443275a1b64234945080b7007c10f805b16d2296457a849f02d60d4403b852d01de429a02dc5130216016c3c2900d0ee21ff42bf80550a5107f61ed873f003e144c0fe84fb044e1ff43d882010166080c57c851f27561cc40ff8afc840713ec28980b308c2545c9d58bec8403089c3fe87b1043e1cfc99483db04022c7452b851f27561cc40ff81528403089c9d581f683fb007c39f83db03fa127c29687fd201a1ec402d8b1f0a3e4eac3988b3d03ff1aac10b405b867e139c02d41fda652312c1468ca083ef1ff43ff900d0eee4c340de9253182d07a621681e883e74f140b941ef85260a3457141eda21e45cc0ab41eb89de45920f4c5130936149a0dac0610231035606a81b4836732cc2738b2e82d351dc0c381690366002c8354083821e020a0f3c02516a9079654a8207150d07161a783c30d2503ae30080ea834b12840d241b187ba48c20d1c521036104fe29081a281ef14ec07b405d8762017206fc13f01bd06fe09e83ec8377004c62d4037858a00da0d8c37f05d1069e0b1820c834704f42a64199853e2bd2016c5130059062e5a88413169d05866588cd3288633820aec4a305e905365a384191691047600082af1811001e5b5800716d9040654d9253180103ee5418adf08322b8205fd1d120060d12059c49f0401025e24f8adc81270a7c538407f9a5a001c6954073a0221ddc9298ab1000e06f2031c10d03ae0a0a02ec7472935000602e817900e60b1401b805100ba00041fa800100c602cc0b94073812601cc1628451006d01ce02e817900fe01cc04b80bf01f613eca8b930502a503ee0a19305037a353c273878102c902fe03984d700fe0b1401b80bf09f61eec11395170ffe4044003930528ce306a05fc07300fe025c982849f0a5a1ff480684e7054e306203fc05d02f201cc04b805d058a00dc03f8b6909f62d7411388010ee24c1405f8b3b0316035c579407f80e6025c02e82c5006e01fc27d84d7044e1ff43ff880110a240443b88007260a05d48e880d7161a062c571407f80ba0b1401b849f16be14b44008771260a03ec59e818b00fd03ee0cc8b5e812f01440ae809380ba05e2035caf300d62b8a039c17300bb0144162803700ba0ff4985405d80a2024c028805d003e0b1401b92e3019e4cc428286a307c603ec1da816f02024c149c6874b00e6001425c910105fa14dc20a81a30ade447477190ab038a025c0a640fb888604f429092e3019e141435183e302f60eac1b183f701f60584a43811d00e6122c27782f905ee0014820827881f70ae407d416187560f8c09e82b720ca1ae417b944704bd0176162803728d24b8c290937d02f6058402e81fe83171cfc031414d974e02345e640b3846a15b204bc1ef289d024e16293c5006d01ce1c484a680c70eac1b0403789ae00dc009803300c601cc1ea8097089d01ce08583cf0f52134417986ab25aa40343fe852d09fa13ec028815d05da01cc0dd8ab1011a2b82039c125093e02346bd406380a200dc019801309ae0d8c1d58093056e018c3a494cb036205cc286938d031618dc2af814d08cd018e99082b700a205741b183ab089e4c142af80630d56089c03994330dae1ffa049c051006e00cc00984d702ba0d8c1d5811b016606640d38749036206ec0df8a5115fa024c59f41bf89f6089c3e187ff0de60f24046810f161a296c708822f074e47bc158837483771d241b1947a8363160c1c182e102e5069e0cc84fb044e1ffc80883ab017e06fc0038b0d2612162452d4199967a02345b641759676001c57e4125893e344205fcb3b011a2daa04bc0ef079e144c3d4810b09a20c1417983430d563dfc9839090804b112c01240918826295a03dc6750cee16ec04b407396d206fc5b6406b800e2bd2031c4fb09fa296202dd3ab18dd00b627d80070932417200cd513017d004e00c801300662c3c62c802d18be13ec3dd951718c24c84628402da8d200660198013161e314c1e28019024a2a14016821118be13ec3ed84d6805b004c62982af18b9004e019803700c6016c064802d00261af427d87db077e160a031c033006e4ca4016405b819200b426d83ab163e13ec02d8b210a2a01cc58c808d260a2c4202dc74906c60eac1ed805b0ed22c64588811b15ca043c0d8402d81920574031806b005a01ec27d85170a52545c0488c7102b71eec26b40918ffe1ff41b183ab07aa0adc0f29125152901ee6528a9307a613f43ed8c96805b03240ae801309f6545c984851709f614a43fe900d00a60f4c96893a90d56041c0168c6d08322fb2009c15d06c6329400987fd02b5004e80684e718de0f54009406b80c62c8428a80c902ba2c7c27d83ab00d601ce52685290a2a1ff43ff900d03ca1f540468b1080d714540ae8b1f163a10649848af880c705cc03584fb0192057403186bd044e545c3ff9011264231b4003930917d901ae064815d00c605740ad87fd201a139c9908c6e80c71cfc58e8b1f1632)) (q (ReplayFast.packedGroup 6 0x200480887710e1205bc02d8419000e042c02b8d5080b7089c4008771009a2c340858c3100af01e40f4805385aa04b2023c037009a34e40238cef06921af427d804d0056144c113810f016620040588c28808f00dc35e804d1a7213ec28980b3019630a201bc04d006e011c00c80530936354a029c019009a15ac0294047809a00dc01583e51a7500de0268037008e127ca348d7a808f0134023946900a7345438a924b09cd011e02683291af6004c026802b00060a9c6274037809a34e469d849f006e33bc1a484d7009a33bc087852d10021dc40454037877a013469c802b00260b04614883116960dfc0ed90b50be60a8406980371781000e1ee83b9027608d4258816b015e095c2ba80030092036c031403786be0044185923480670d6c9bb4025846a0f7425880d9046a0f74258903f03a61d340708258802700dc00980570032007a009c037009a00ac2508053002614840128033027a087c07c805700322a4c28281a5074602d48b085d3008d015e0bd8053806e004c290813d009a00ac250850d00b500de26b80130a4200dc28a804d0056014c02b83d9004a00cc09e821f03ca2a4424f80b902aa2a4c1d192950ba6001484284a9055a297c2b081d9022a173205cd46900af014c01b8025002600cc02b821f15220abc544405798ea2a341e384be80a700dc009803302de05fc10380530cc6004c0b7817f004a00cc0628c63019231ba029c013009a00ac0b784c10cc500de0098025009a328c01b80f9193100de026816f055e31f2012c04d005600dc0098033027a148402b816f004a128400c8505034a007c8b0821f008e174c30181f5074602d2012c0250026015c0b780370a2a14a429684fd09f6127ca348adc804b004c02b816f006e009428a80330ffa1ffc42887770382497c4488ad128d22b7427d828d00a5015e0bd80130a420134015813d0a1a015c296848d0172016e0d2805a8173004c026802b00ae05fc296848d0346127c11384fb006e00cc1038143037a34dc03ac0c50171015e026802b0a1a004c290803707a2145401987fd101221443b087270666186402b84a100b74584002813f0156105c2db4047a2e2105c023405782fe049c06285a680a70e8c1e887fd0ffe214480887270e4a1c24385861f0c3a1ab434582ba808f001409f4037806e1bfc00f804d0056110c009852100a600cc01b83a309f604f410f82270ffe404438585d3000a4214254829b15be12840d291cf2692011c0cd4053802605bc0298013006600dc1d184fb0dfe0134015813d0a420694a10801f044e1ffc808870b000a174c09f80ab239d014e01b801300660134015850d074613ec37f813d0a42110c00f8513044e07143ff8d39202210643858c290ba605ac057836e806f004c01b816f009a00cc0298ae1043e35ca029d469006f05fc01b8053009a00ac0098033043e542c570403780a601340098033006e34ec03a87cd0f8605946a9405382f601340298d3b055e35ea029c04d005613042d34037809a00ac2a8801380ae00dc0098053149a087c58c4053806e015c0268b210026014c58a816510121d840f88b13075e135c10383fb162100de0b984d700a6015c02d803702f202341d7814907f62c8a0a4c05700a6016c0c2814900a2128427d8179044e1d241e88515074613d42e381ee8293135c029805700b601440c28179075e544c585808d167a0f543b4819880b7015c026805b051a2c3207cc013009a087c54a405782e6015c02980f909ae05241e98511190a126c23241498026145c0268ca50216028427d852926fe31f440083bf075e1dc43b4857f172103e626b805700b60cfc80687fd02ca1ea427d828d185d016e0c2805280af014422a805380a6015c02d803116d213ec225804d16d62c741e888cb006e2d74595822707461ffc40185af25a202d4808876b0c3e187435687090d162d3c0e4849b00f220842c3824b0bd5016e02981e700af135c028849f00a60134289805b0306004c10f8207149a14b458887ff1002202480887710ec207c458983af07aa052458f84fb074610643858af90ba602bc0b580ef01f21374572931b04b617241c48239033e015a0a4c013009a127c29688090ec207c4a348b1280b7014c026805b00022cba02dc053009a014424f821f14b614b43ff880110121eac80887710ec207c45a583af28d22db400384fb07461c2c58685d3015e05ac07780f909ba2bdc98d825b0b920e241c18239031e067c02b94c7167d015e0e680d329cd014e02b805300b632541e981490a2232820a4c013014251a463c405b89ae127c232805380ae013464c8057009a0144651849f0026145c02d8ca500a613ec29588010ee2087c0858a9502d6321c07794a080b7015c0268ca3093e016ca348c7c80af0cfc02b9409258613ec80687fd02ca00c46a74057867e40343fe804d00ae05946a8405780ae0cfa02dc3c507f10136026805a81730abc05c40c989f6144c1cb8051069e089c0b580af0d261ffc077836d0f56404416c870b031e52b2026c0c9268e013402893310292198a064c04d02f1016e0bd804da8ce01342768050809b007c02d8033019213ec291816f2652087c11387fd10021ec43b8873f26d24eb435581fd082607fc5398a87298201320ffc52302de1cfc9b493ad0d5607f410b8a7729820a5453141fd9522) (q (ReplayFast.packedGroup 6 0x2a8c051849f09ae00ac969808d149e2a5c09e805a80a300dc0168047000e01345538cdf2606018c606402d808e001c009806709fa00dc016851500ae33740d7849f0186302c26b92d3011a0144596402d806e011c026802c80cf011c0038aa528d2001c0238a99055e2a8a02dc06b03561864156871b0b162982028c0cf027a01a427281bf00d632c2023c05b0a2a011c02b801f00ae014402d806709f60e8c28a85290ffe1ff442880b5002600dc003804d23a200ac3dd8a5100fe04bc9e2807280ff04f42e9801307ae08d41d6888900d20e4a033c00703022ac202dc05700a2016c003804d15662b841a4801f09f60134003810f03d22b0a028c05700b60142031c01309ae0eb41c692d680b7087c00f405180ae007c01b805b0746015c03180b500a213ec28a85290f7601fc026802b0ffa1fac42880070026019c0f98007010a0a7c1568a7e810b001c52e841314d9019e1ae851500260f740e393df08ee1aac083832f04ee132c30c84a504fe08f403381e080ff001c525809100ab1d2433440518ba6001c009805500a1016e02b803700c6016c003801302e602148c3809700fe14b2042ca81053e29ba03fc8010ee21ff442880070026033c97181070afe29bc0e393df0ca20a0202dc35d009a001c015801307ba08d41d6805500b649e430485f700d6176406980dd034e0cf203ac06b019e1392035c235075a17640e985ad00a9018e003804d15c20e8c00f8007009a2b8427d802b0026144c11387ff20221c2c2e98055150603ec3a48669230e024a02ac88900a9016e0098235000e296480d87fd02ca2b0202bd469006d01560b98053827a0f7411a83ad20920e4c05680a7057a070c32d8026808f13f43898528806f001c0bd401982e6001e026802b002600649e28037008e001c151811c808f00dc0238019000e000426b808d018a0abc6574047800e00040268cdf055e00de26b801902de00dc04685150032001c000804d0056004c65d8ca7008e2ffc20c81931979011e0628018806f00640038001009a039200cc17909ae001c0008019009a2cbc0468b23006e004c015802315f6015414f8ae68033189c0238057006e001c000804d02f20ebc00c83fb02c1011e0038001009a32fc0038001009a00dc1d7801919c213eca8b83fb196500de01b800700020134015801300a61454023805789f6056a029c03709f6001c000804d0056004c5978cdf0a2e127c210852b181a1ff480680030365011e595841915f6135c0468003164500de3138007000200dc0188cdd165a127c2328cd2806f001c000804d197e00b6a348ce0800f004c026802b008e4f140168007069e135c2898037078e0ccc10386930f9a1f0c2968053024a01d41578b6880a7013401580130326011e3138006806f001c0268037008e35ec06482a31899011e1578006806f001c0168037009a00ac0c98012806f01341578b6a805b464c003c4d700ae014c003802d0026011c026802b00460ebc1eb850d0002081c0b78afd0ed207b401b8ae880af00b42b5804680ab18cc250844302de008c1d783d70a1a0d6c0e3923f019a09fc063838901124b9c0ab801b21424a8a029c02d008e0ebc00384d700260f5c13d87bb02161e143b8857f0ed20152023c4d700a6004c026802b005a011c1d18007016a174c0d0851509f614a43ff90110ffa4034103827b02de05d2029c4d7005a001c0238013009a00ac1d180b50ba6068427d85150a521ffc808870910021dc43fe8851201a1bfc1d7850d000209ec0b780530832062c02b810708ee2bcc0f68037810e00da029c013009a00ac0168047000e145427d85290ffe40441d180b50ba606843fe900d04f605bc1ae870910021dc442886ff075e14340008b0100f2015c083847703da01ac043835109ba0b5c7704047800e011c02d805302a5016e023802d000e004c0b7946916d250a45f2835100ee135c13d90c90109011e016849f008e51a426b802d000e081c232816f1679011e016946900260134015816f093e001c26b800308ca07e2016c047005900de1a88077006d011e009804d008e00aa01bc1911dc21bac773402d809a00dc37f83a3000e13ec28a802b002614a405a87ff0ba64044031805b000e145401b86ff0026013401583a3016a174c27d852900c61ff43f582070f7601fc09d8443000a033c29092e323ca42142398107094a132420d848b021a10549e480ab043a338c675802d181d01fe0a68afe80c70ee411a931880b701fc6104037809a00ac01b8013008f4f140bc4037800e011c01b8ced00a7023426b404789ae001c28a804d0056004c01b8d37093e11942968b490ffa20043f5877107ba143422180cf0a424b8c8f28107022a044c2bf8089014a2efc0ab9077038e0d7c1bc84a5036e0ce201bc04d0056004c0c98178800f00dc00380530d7a0ebc1d184fb044e1ffc40090110ee21c242b5804702de004c1eb804d167e035c3b48af6808f089c4008771009a011ca8b807919ed014e01b86bd009a004c01b800700560e8c27d82270ffe200480887711a3a1c2403c8047278a2d2a023c10b00a60212003c037008e001c35e83a309f6013401580130a26089c3ff90110e121c2c2e981a100b610640fb870e80b7004c026802b034205bc02d4007808e00dc35e83a309f61bfc026802b0026144c11380030ffe) (ReplayFast.packedGroup 6 0xaf4193825d0ba616b438584ff0145011e131809904ce20540239105023205ac15e8339039e0572023c267039a018437382288087005c0c2802901321cfc044803d0082076c00481550746099c1ea828d021a030431e8263075e04ec1348293063e02cc158833b06724ed40368815039e084c8828f4d05963ce2020c3af0052026439f8089007a076c00b8185014e50a4284804102161af2020c0b300ee00240fc8017030a099c423876d02764e8c095861901de06c40ab81d122ce3b4c6c7829f008e0cc4860810c807b005c0c283d30d564ba4a3981a0805302641f486ff042d005e00b946b02ea0054009401d822a167200ac099002e005439b80c8802b05bc00a4017802a05bc0ba801302de05fc1338009011205bc0ba8155072e0d3c1e382190f8a214428c8f27240618643558017038e099200bc3df067a0ce40b18380802b005403c806a802b002c05980970012055407a83a10132068409a8267002a0d3c0ba821707aa1cfc3798347040a4e3c0d68a2501121d7c16485d310aa1dbc28c801708ee029c1e8872506ea45ec355822f067604341f981ca802f041c0964015812e00240aa800b01ea0264133817b07de05cc014801d002e00540404017812e00240aa826701ea002c01480f103b2005c040401d84ce025c004815501ea002c04c817b005205cc1f983ef0166363c7658613020a007400b82bd01b6084497380a7040608e4369822b033e034a014c029007a3b2c025804900863bc477080711d6900f6014803b007a00fc0208f1b1eae3d74038c09d0ace1e548d7400b812e00240aa80f506a201dc0b982670012078c04c945502ea0fcc038800b04ea459c8d9829f052609ca13acecb05260a7c024804304e7029c41a810c80e30f7c09e81e304ce09cc3098105003a005c15e945704220cdc03891a1065a0a7c11a810c84e70f7c0f1826726b63b2a133c26706ba05d2133c35f04cb0aa4059419587120652127c35b25cd06360ba82a7023a4d840bd8175054e047439481750012056c9718163054e0474127850f011a06340d1825f840e06da127c175054e093c08e4205812e02240c281550342140c102425b82a605c406284b302c9094e0c893a30299094606e938f0171093e9b081fe849b02a40bd40578306032415182a9025e015c06e40c9a64a07fa04fc09f01360322121c34b069e070210fc06900a20f3410f423f813a027c06c423d8e8a02620e5c389057a096412e8045039508c614681ba823f047c0f3829f01fd047e146811e844f0784146812e844b13fc130421f8f720eb49cb40f38dea1bcc03f40ed81e603b20cbc21f0b4a065c1be42238186038406e80b90a060c5a10fc5a5043e10d42138f04843f3bfc2178fc8843b0f1c42d421782ea1d140ed421181e21b14013420f86920532106c17100e606ac1038148840b0f4ca37415f8a3a0f4c364815e84070a6c146810c823f0a4c07d40df81be047a100c2b301ea5382074c0e90c42193c32b8ff682430de4a264001800204820ffc0010a9507f6000843883f3000418a41f78002453204cc001013107d60008e5083e7000472a41f18002370a0f7c001267107b6000905483d300044d441e780022fd20f2c001163507860008c9c83b700046ba41d38002357a0e4c00115b107160008c6a8387000455641c1800232b20dfc00119f506f60008cf2836f000467441b3800234320d7c0011a1d06ae0008c3c834f00046a241a580022b3a0d1c0011a5106860008d68833b00046b6419b80022d320ccc00114a9064e0008b3883230004594418b80022d120c2c00116c5060e0008d328303000468d4175800234c20b8c001180d05960008cc682c30004667415b800232e20aac00119ad054e0008cd8829b000466d414980023052097c001188d049e0008b06824b000461a411d8002308a086c001188904060008b9c81ff00045c540fb80022dea07cc00115e103960008bac81c300045dd40dd80022f8206cc00114f9035e0008ada8197000455e40c980022b1a062c0011541030e0008be28173000453540b580022f3a059c00117bd02c60008bc6815f000464540ad80022a3a055c0011925029e0008c9a814b000463b40a38002357204bc00115ad024e0008d0a812300045b2408f8002352a046c0011a69022e0008b66811300046bb40858002358203fc0011af101f60008c9e80e70004624406b80023522034c0011a99019e0008d3e80c70004660405b8002320a028c0011859009601293fb00ae014435d83b900b5009601283dd077208d409d84b127f6071c1af85df0219009635d802500b70eb4067817080af18cc9fd40258d76023c11a8057290617f493c802480af4fec35d81c7046a023c183921f21ea525c03e819d108615a41124051846a50ec818404d86ee46f2023c00105520ab4149829f188a34c487e8c9a807300049a7403780024d2a015c0011ea500660008d1b052e320a009c00126f100260008008800f000407f8c1480030004009804d000e00ac9e28018805b22240294007808e014428a8057006e001c9288c08800f00dc0288057005a00e428a84fb008e001c24f93030a56121460187ff1006174c3bb90110fca2adc9628f9301de0254343936d0816040403c8653087d00de02b802d00c600da02bc0510a2a00dc01684fb0dfe011c0038013009a)))) (q (q (ReplayFast.packedGroup 6 0xe8407a8143009605143bf884f016e0024031835d007a3c840b980930e9200bc2e38717230e073c1098069025e4fa42e98625278d01a614681e1242a02ba017c0fb016a00bc06e406387aa01441d080f50286012c0a287790f5a1dc405b81e300ee0d4409582dd020e0ac41ae8f1b1d6a0cdc19d942303a245a201ec3d500a2050c025835d007a03ec0b9876906f247f48b68018807b014407a83a10286012c0a2877f109e018c90a803d0169018e3a4809301ba19a402ed187044d016614f812e80a7222499f825880a300248a2805100a60eb402e806300d206ec11a814b029a0f4c02c406980124514031805107a24ca40a6406380ba014c0289145001201a41e88063029901a604c800902861d140a981730012050c09e81bb001649cc038405d80a6014400481c107960f341e48191029a4d840dd4053801205c402891450286014c005809926061d140a94053a65205341e983cd07a206440e081bb278a059c971832500ba096a028c00900a2054c049800900a2054c11e914480a3002402981bb00a2019e14d800a80a34514004806902e20eb4033814d00a606ec028819107b2050c0b0806b0eea1ec43a4849101ce50e4080814f038101ae1d48009258a4ad404a830d02c901a600480530461019e8a2932900c7451402dc73f0131014e00480510322451402983ad00b60264416885500c61cfc0a640638a9e058430c823280b7014c004805100b3501c0c84053801205c4981800b0dfe01440c88143278a096a028c14307fd00f60a1800901ea05ec3a480190286014200cc5c70286002407a800500f205ec1b3874904563e7402993c70cf211c400c80b70079014e7ce92ab2426012404b405183d63c8ca53916c8033128400c403d9d6e3ae42148ebc8047056c0d1825f011900660cb8004802f063c00c80f90012040400b82cd05a603ec1d687490e7e1d141a4800b01860374a0480e501fe0f5411a901b04b221149cd401982de002408082d105a61d1412840178202090400b8349000d005e08082d3058e005c00c873f0185006607c813702020e7c28e845f01fe04041cf83430e8a211c38380dc800b00640c08009007a001401180cb00c603d402986f3068e06b43ba87790efe174c3d6884f00a212cc0338059037a0d7401180cb00a6140c03180f50742016c1a880b10b8e01aa02dc2411eca092c41e8f2880b30014031803d00a61bcc01180cb068e1dd407a81ad0ba61de43d680510742092410040518046032c1d0813500a2039c1d681bd056608040c7821f04b2016411691c900b5014e01180cb00c603d4321808f00520ec4a8994cb00ce02c4043809d00ee3afc767921f111500f63a480058016008c065809903fa03d411e808f156e4c0c93981ad0eea014403385d30e7e21440348005037a47440d34005800a008c0b98053034e503c02d4023814e05bc05083af033607f40559505011e1bcc1d180a3014200f405880ab00460a7c028403d8142029c0b781fd075e02aca82808f07461bcc3a4819b007a028e051805a8157029c0b781fd0336002c04c873f00d2502402d80ab285206f410384d681570ab405840a780320602050c0190302029c02d816f03360ebc050800b03fa52dc034874907f6526c0de8343056604440d340a78142002c053828d00a1029e00c818102de066c0fe83af03ba023c37983a3014707f41e7801903020fec16781bc8143002400c818102de066c033864300c602643a2873f011e01a4a6d9409108a016c1eb901b046a0a9c028401983fa02840348019037a02fc0d3401987d20064a2a8627013e02a415180508143028439e809e81430fa404c9193033642c400c409f855e002a04bcf1d1e3e10dc7594093a8d219aa044c08906a60d440ad408981c20d3c080407583ca0284055407180ea0592037c5410052190c04c406d81ae081c0d2406b894205f2030d1d1003d011e05c82930159001e00381c08073049c14681e4805300a4023866b001500ae01c802a809708fc04f81248053011c01481b303060244004815303be002c103807f0e7a4efc14b81e0808f002c02387410e8e01fc0d9800902a6081c0ef40478052002ca3481b301224b2c005800902a60acc0b781c9074203d409a807f01e60f3402381e100960dd43af81452562025404d81d308b604ba025c00b0012054c023817703c1011e03f83cd01e60d24159816f03920e8407a800b008e04bc1d6804b045a01840a287750f62120c0ef4061825e025404e825d03da074a025c3a1056603cc03f83cd008e04bc09a837502521d7c0c78145256202549ed81d2808f04d404d822f28d9010e093816f01b101060c8816f018900a6005883128d200a40d9800902a60d240fd81de807b0d9c202817280534ca403f40178e92002e04c800b0e7e00f2005c00b012602240148016807b00f4053801702ea0e5c0058093078208643e287b10082061403780d127aa0222020c17500820a8c0864041807a029c00b800b012606841039361011100f614b81748053081c0d0401780120552005c01702f2026400b81850012055401481db0e7e022401e809700160d1c0598775285240346d880a6807b00a404c873f011200f4004815503b60e8c1ea8017030a099c1d780411b62030414687830c7a04348088619008607e402382df067a0cec0e681cf0712) (q (ReplayFast.packedGroup 6 0xfd400583af00060a6c10a872900fa09ec3c4885925d21aac8ed833c802f00540b7801b21950056a348001002a05bc1d7806300120264005801f002e0084001802507ea0fbc09d86e701fa08a40e7833506564ed4a5e804e804b042c005809905360854373807d1db619349d140218216046c10a86e71db6193412993a3069206ba00ac00101320fd40058009075e029c00a8019842a0a9c1064015875e071c00a8229044248bc0229340802f0004a34801f021602641fa800900c60ebc0b78ed30236006c00b81c7000648da00bc03500160a6c085815f00f90006a34801f021602641fa83ef0016018c1d7816f02761cfc00080171b1e3b4c156803d0042046a00bc00101321cfca34801f07de002c03183af02de04ec00c8017023500860618533004203fa00bc2ad007a0a6c061801701fe06a4010c2350662402a00cc10b00160024031813b1b120ab401e829b020203fc044806903120082000c0990e7e51a400f810b07de002c0b7813b28ae06d400082ad007a0a6c061801701fe06e48058069007616e2000c16f28ae06d404c873f28d2007c08583f5001600246ff82ad007a0a6c00080ff0056008406380bc8007000c0124015844208a4024922e801b009c006811f001a009c0048063002a056401f802d00fa006407f81bb075a0d441fd81c50212057a01fc20902f100b600a80f3001a009c004829303de040406e83a30096039c072400d82b220c402a815902e6190c0148831004e00240318015091a00fc0168095001900b606086f30176038c0a681af0ece0e8c0b6400d802a018c0048027106200fc1d7800d029a07046d881090f0a1dc418e812c801b005425080630012009c418803f01820ebc32180290de600340ac83a30ed2118c3a483670b8e1e841148f47051a012c0a481af037e01346d884ff0ba61e0c808836b0d0e1bbc0fb811b257a01da006c01500c60024013883102b205cc01f802d075e00343b483fb070601640e0828d021205c4026859304ae197c86591d901450166321883102b205cc1d783fb00520e8c3b48383002a024c07980630012009c01f802d001a012c04e804d0b26095c32f90cb23b207dc051404b85660d2403a403f80fa06ec3a48103007d00b6418815902e60ebc013800900c6005404a802d00fa06ec3a4874f007f0714084834902bd00b60138063002a056424680c101c602ec3b3900d012d009e0ac817310620ebc1fd8831075e050400a81f302b20d0c26b81f725aa1e1400ec77100cd00668c980a4802b4ca441840118022148c9e78011264a01ea008c01528d2006400e801101ce0172008d469003a002c14d82a703c204bc0088024803b037415680590015006600a946902de009c281801901ce002c939815904e2010403681ad0ba600b400e829b00f9007600a801901ce002c26b946902de009c939815904e201041a3877510a2140c03681ad0ba600b401f83df0a32480400e82ad01fd00fe057940f010900b61d6816f004e0f7c09e8235005a014c01283510169006600a8019007e05bc013800903aa002c04c84d700e614640b8835d068e1dd4428803d27be071c23b86d3022a0afa01fc16f004e4c0c0ea800a803300540b7802700964c0c005816f004e0d7408b87490012026c08f803f016e0062025c01500e6012c053835d022e1d24004811f007f128401f404b835614640f3816f004e0ea40928285001602dc0258019023d01ee11b8036807f171c03d86790bf604e40c34015846e00fc01b9187002900fe0ff817b0156002c01f80df002502b61cb83a3030502ae0b7801480db01b402140a18ce603a4005406f821e019a036c0f500a1019e0318130808705ec0b9804300ce002ca0394cf06ce02aa033c0090c86026439f80c5004e01b40e14043804e070c00480c50086035c103806e8087016c02180270386002406283ff03320f6405682b3092202e4037810f01a9010e1ff8042804f009c0b94047838e43cc0eb86d9070d009e01380b9055a011c05594070015009e1ad8067015a033c97181c727be43cc08a811302ce08ec01380990da60e1a033c0a100cd0076290813d11121584842813f095200748bd40a187f60dec073817320ce0282065c2a7024d023e02880c480ef3d0479f808f1d8100461af86bb00ee071c0088561070e16fc2d640598c8600a406e80e700b100be12181b70692056a00cc019005d0326284873a817f040c0b940a982020a7c0b840a182de0564021c0ad051a010a044c34906a20392015c3dd046a0baa00ac1ef01660054154802b049a063200ac08903de02cc01580e101ba08d415780eb002902260f780b30dfe00ac00480e1011204041578015241a02a40508222816707bc0158235295205e2058c6ed1da502ae06c829f017100fe15382af023900ee01d803f0241004e009800b05360292053c00b04060a9c0f340018002030ca4f80e480df1af403740a3814609bc1358f7281473cec1368f42814303d405c404180a2010204ec28d0291025e0ce808b263e01f2002c43d0009023e215800480f30e8410040778a9203da03ac3c9028d01c68c9819280d701d40dd4069846a0eb41eb839280c701e4002403d854e0ab407d401986b60f5402883a101ea05143bc87710e921da42e3866906f247f40028019057e01e48ec916d02660b4c78c402f80a2) (ReplayFast.packedGroup 5 0xf64a688367042a0024005800d0326010404581e506920acc26b81f7023643e41378f3c80170014000874904160eb43b483830b2653442e3836701da19e42a1947704aa086c0408001000a1d242e3867906ce0eb4a6880ed0a8651dc12a821b0cee186410580630ed20f641df821500ca214c0ab80ef09ae07dc096876d201a214496a80970606064a002c005001602ca002c001002a1cf400c800503ea00440f840058032002400080930c860014014801100ae0a5c035400580260064002830f008500160058019002a004c10c87c510a200048c9873d0126001403880610115001600c8015002608643e48771069e000404980ad0e7a171c00f806f04321f243b887cb0fca1f1c80887c510a20d3c0f180010c8607a40d7843b0a32186410e86b30d5a006c00b84ff04c2174c2e580a1091a018c03380050aba1c22002c247048a1f8440c840d0b62001200dc001278a4bac01b4013803200248c981910022004a00cc00902f2005400880010e7a008a009c013038100560bc80110002005401b93c50c66033c1f192e320ce03340bd925b02a20dec06440158002190c0bc80110052002400a839d268e07c4049801f005e171c9ce87c50f9a21443af8019021e07040d783470876010c30c92eb0ce2005c2e9822480330004321802903e24e7400e87c8802f06fc8e88084802b00040498179003e4d1c0468011036e056c24187b70ee600bc037401380024d1c0008643060200a40ad839d012605349f987c510a20182000c0011062000404f818b031a004a007c0150121002e00881788007018c0994001801202642a0800b0002010c036808f00060a9c14d805b0036083400c878d075a003c00b81ad068e174c3bc87ad004201e4103818f251e01f2010c19325c6071200dc001002205ca00cc00100da49e4004808f0006002c153805b008602642a0820d0f1a005c0d683470a06174c32986550c921dd43bd877910a21f943b88019069206bc28c8063000a1c84263812c80330eb41f783f500a63d847b182350472500a00bc07f0122081c00ac0110365000e1ff8001800205bc00180090132150400580410326081c045829b28ce0792001c00102de002c00182ad01f1000e0b7800b019605bca34800b00060a6c0f2400181321cfc1d794690002005c00c801f0216146c005800900c607cc96a878320220054a21801b00fe05343d994db01de05ac0424015a8d2007c00b83af0002006400a810b001606bc29993a3038a186439482352332475a00cc00b0012006200dd443041d005e000809907ea005c00d80a70066093c91a8195057a011a00dc017002a0004a34801f0132))) (q (ReplayFast.packedGroup 3 0x171c1b386770cf218cc315816880270014000800b00120034250800f0dfe004c008816f07b2010c936801f011e1da4041837b013a419c0e2401382e60014000800d00260d9c00584050071004e00087490009003e000864300520c040088031001d002e002800b01ce0002001c0890ef21dc4001400b8002190c01480090026023c02183470ef21dc4005808900da000a009c00500c605bc0008749001607dc08d85788017000400283ad00121d243b483670b8e082ca68838307b2018c2c9800b0f2e017c0fb801301da00340c9804123320d2476940138002171c00283670a8641ac15f400b800200143a483ad0ed2) (q (ReplayFast.packedGroup 2 0x3c0218051068e03d400140018002004c00580070c66047a003c0010026002c003800d024e0a7c07c400780020014009800b00121d2409180150cee018c0fb811b010e3b440588007069202a200ac00100aa0012009c00b001200040028013002e1d2405f8014802f004c00280010016002400880158e92) (ReplayFast.packedGroup 0 0x5002600040ac801102de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37340 : (runProg 6 (evenMask 217) (s37340,get4 s37340 0) p37340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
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
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [12] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h103 h106 h108 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u106 Z2271 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2280 106) 108) 124)
  have u100 := (R u124 (R u108 (R u106 Z2282 106) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1004,(R Z4603 u112 112),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5433 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2775,Z6256,Z2775,Z2775⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4152 u100 100),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1197 u88 88),Z5100,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2024 103),(R (R Z5545 u100 100) u107 107),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2933 113),Z6612,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4296 u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1360,(R Z5212 u100 100),Z1360,Z1360⟩,⟨(R u45 Z2338 45),Z5679,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3175,(R Z6847 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),Z5327,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2576 49),Z5930,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,(R Z7394 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1036 u88 88),(R Z4692 u107 107),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1791 u39 39),(R Z5458 u107 107),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2810 u39 39),Z6384,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z267,Z4188,Z267,Z267⟩,⟨(R u24 Z1214 24),(R Z5122 u112 112),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u103 Z2059 103),Z5582,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u124 Z2987 124),(R Z6688 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z564 u107 107),Z4325,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1390,Z5234,Z1390,Z1390⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5720 u112 112),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3232 u64 64),Z6914,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z923,(R Z4476 u100 100),Z923,Z923⟩,⟨(R u29 Z1506 29),Z5350,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2614 113),Z6012,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3506,Z7580,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z4719,Z1095,Z1095⟩,⟨(R u45 Z1880 45),(R Z5497 u107 107),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2835,Z6496,Z2835,Z2835⟩⟩,⟨⟨(R u8 Z308 8),Z4220,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1299 93),(R Z5155 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2182 106),(R (R Z5612 u100 100) u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u124 Z3030 124),Z6732,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4364,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1412,Z5259,Z1412,Z1412⟩,⟨(R u113 Z2511 113),(R Z5757 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3299,Z7059,Z3299,Z3299⟩⟩,⟨⟨Z959,(R Z4516 u100 100),Z959,Z959⟩,⟨(R u29 Z1554 29),Z5372,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u124 Z2665 124),Z6092,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3596,(R Z7722 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4122,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),Z5075,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,Z5520,Z1969,Z1969⟩,⟨Z2871,Z6552,Z2871,Z2871⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4256,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1332,Z5192,Z1332,Z1332⟩,⟨(R u109 Z2315 109),Z5652,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3091 124),Z6795,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4404 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1450,(R Z5302 u107 107),Z1450,Z1450⟩,⟨(R u49 Z2529 49),(R Z5810 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3339,Z7242,Z3339,Z3339⟩⟩,⟨⟨Z988,Z4548,Z988,Z988⟩,⟨(R u93 Z1592 93),(R Z5410 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2750,Z6172,Z2750,Z2750⟩,⟨Z3649,Z7774,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1008 24),Z4614,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5439,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2779,Z6276,Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4168 u107 107),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1202 24),Z5104,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u103 Z2028 103),(R Z5553 u107 107),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2953,(R Z6626 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z518 12),Z4306,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1370,Z5218,Z1370,Z1370⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z5697 u107 107),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R Z3181 u64 64),Z6857,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4451 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1493 93),(R Z5334 u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2586 49),Z5968,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3465,Z7514,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨(R Z1040 u88 88),(R Z4696 u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1821,Z5463,Z1821,Z1821⟩,⟨Z2818,(R Z6400 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z290,Z4196,Z290,Z290⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5129,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5589,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2991 106),Z6704,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4332 u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1396,(R Z5242 u112 112),Z1396,Z1396⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5738 u107 107) u112 112),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3237,(R Z6991 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z928,(R Z4493 u112 112),Z928,Z928⟩,⟨(R u29 Z1510 29),Z5354,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2626,(R Z6028 u64 64),Z2626,Z2626⟩,⟨Z3563,Z7597,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1108 24),Z4732,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5502 u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u24 Z2844 24),Z6516,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z343,(R Z4236 u112 112),Z343,Z343⟩,⟨Z1311,Z5161,Z1311,Z1311⟩,⟨(R Z2211 u44 44),Z5621,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3043,Z6751,Z3043,Z3043⟩⟩,⟨⟨(R Z694 u16 16),Z4370,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u12 Z1416 12),Z5266,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u113 Z2515 113),(R (R Z5779 u100 100) u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u124 Z3308 124),Z7099,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z968,(R Z4529 u107 107),Z968,Z968⟩,⟨(R u29 Z1564 29),(R Z5378 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2677 u100 100),Z6120,(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3616,Z7735,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1152 24),(R Z5082 u107 107),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1975,(R Z5526 u107 107),Z1975,Z1975⟩,⟨Z2878,(R Z6568 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),Z4264,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,Z5196,Z1342,Z1342⟩,⟨(R u109 Z2319 109),(R Z5658 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3096 124),Z6807,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4416,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1468 29),Z5308,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2549 113),(R (R Z5853 u107 107) u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3393,(R Z7264 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z992,(R Z4556 u100 100),Z992,Z992⟩,⟨Z1606,Z5417,Z1606,Z1606⟩,⟨Z2756,Z6192,Z2756,Z2756⟩,⟨Z3675,Z7804,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R (R Z4675 u107 107) u112 112),Z1019,Z1019⟩,⟨(R Z1736 u42 42),Z5445,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2783,(R Z6289 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z232 65),Z4173,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1206 24),Z5111,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u8 Z2043 8),Z5558,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u124 Z2973 124),Z6664,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z531,Z4312,Z531,Z531⟩,⟨Z1380,Z5223,Z1380,Z1380⟩,⟨Z2382,Z5703,Z2382,Z2382⟩,⟨Z3205,Z6876,Z3205,Z3205⟩⟩,⟨⟨Z894,Z4463,Z894,Z894⟩,⟨(R u93 Z1498 93),Z5339,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2590 49),Z5990,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3491,Z7531,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1056 29),(R Z4706 u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1828,(R Z5472 u100 100),Z1828,Z1828⟩,⟨Z2822,Z6420,Z2822,Z2822⟩⟩,⟨⟨(R Z294 u72 72),Z4206,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1254,Z5136,Z1254,Z1254⟩,⟨(R u106 Z2171 106),Z5596,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3015,Z6713,Z3015,Z3015⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4348 u107 107),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1403,Z5247,Z1403,Z1403⟩,⟨(R u49 Z2490 49),(R Z5743 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,Z7011,Z3260,Z3260⟩⟩,⟨⟨Z933,Z4500,Z933,Z933⟩,⟨(R u93 Z1530 93),Z5361,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2650 u60 60),Z6059,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3572,Z7610,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,Z5061,Z1128,Z1128⟩,⟨Z1940,Z5509,Z1940,Z1940⟩,⟨Z2852,(R Z6529 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R Z347 u72 72),Z4240,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1321,(R Z5179 u107 107),Z1321,Z1321⟩,⟨(R u45 Z2298 45),(R Z5639 u107 107),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6765,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u80 Z710 80),Z4379,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u12 Z1427 12),(R Z5275 u100 100),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u113 Z2521 113),(R Z5785 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3325,(R Z7151 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z979,(R Z4534 u112 112),Z979,Z979⟩,⟨(R u29 Z1568 29),Z5386,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2731,Z6140,Z2731,Z2731⟩,⟨Z3620,Z7745,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z5087,Z1160,Z1160⟩,⟨(R u103 Z2009 103),Z5531,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2888 u88 88),Z6580,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z460 12),Z4272,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1350,(R Z5203 u112 112),Z1350,Z1350⟩,⟨(R u109 Z2323 109),(R (R Z5666 u100 100) u107 107),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z6829,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4423,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1476 29),Z5315,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2553 113),(R Z5859 u107 107),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3434,Z7324,Z3434,Z3434⟩⟩,⟨⟨(R u24 Z996 24),(R Z4576 u100 100),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u80 Z1644 80),Z5422,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2764,Z6212,Z2764,Z2764⟩,⟨Z3721,Z7810,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,(R Z4680 u107 107),Z1029,Z1029⟩,⟨(R Z1761 u100 100),Z5452,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2787,Z6364,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z258 8),Z4183,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u24 Z1210 24),Z5116,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2047,(R Z5576 u107 107),Z2047,Z2047⟩,⟨(R u124 Z2983 124),Z6676,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4318,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨Z1384,(R Z5229 u107 107),Z1384,Z1384⟩,⟨(R u45 Z2394 45),(R (R Z5711 u100 100) u107 107),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3209,Z6903,Z3209,Z3209⟩⟩,⟨⟨Z907,Z4469,Z907,Z907⟩,⟨(R u29 Z1502 29),Z5343,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2604 113),Z5998,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3498,Z7543,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3852,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z4714,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z5479,Z1837,Z1837⟩,⟨(R u103 Z2830 103),Z6440,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z298,(R Z4215 u100 100),Z298,Z298⟩,⟨(R u93 Z1286 93),Z5147,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5603 u112 112),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3021 u60 60),Z6722,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4352 u112 112),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1408,(R Z5253 u112 112),Z1408,Z1408⟩,⟨(R u113 Z2507 113),Z5749,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3292,Z7042,Z3292,Z3292⟩⟩,⟨⟨Z953,Z4510,Z953,Z953⟩,⟨(R u93 Z1534 93),(R Z5367 u107 107),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2654 u60 60),Z6072,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3589,Z7688,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3885,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1143 u88 88),Z5071,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1948,(R Z5515 u107 107),Z1948,Z1948⟩,⟨(R Z2861 u64 64),Z6538,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4250,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1328,(R Z5185 u112 112),Z1328,Z1328⟩,⟨(R u45 Z2306 45),(R Z5645 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6771,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z724,(R Z4399 u107 107),Z724,Z724⟩,⟨(R u124 Z1443 124),Z5284,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2525 49),(R Z5805 u107 107),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3331,Z7207,Z3331,Z3331⟩⟩,⟨⟨Z983,Z4539,Z983,Z983⟩,⟨(R u93 Z1582 93),(R Z5404 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2743,Z6156,Z2743,Z2743⟩,⟨Z3639,(R Z7762 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4146,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1191,Z5093,Z1191,Z1191⟩,⟨(R u103 Z2013 103),Z5538,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2892 u88 88),Z6596,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u106 Z492 106),Z4280,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1356,Z5208,Z1356,Z1356⟩,⟨(R u45 Z2331 45),(R Z5674 u107 107),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6838 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R Z4430 u100 100),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1485 93),(R Z5321 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2557 113),(R Z5868 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,(R Z7352 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4597 u107 107),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1659,Z5429,Z1659,Z1659⟩,⟨Z2771,(R Z6232 u64 64),Z2771,Z2771⟩,⟨Z3735,Z7835,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1005,(R Z4604 u112 112),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2776,Z6260,Z2776,Z2776⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z4155,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1198 u88 88),Z5101,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2025 103),(R (R Z5546 u100 100) u112 112),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2934 113),Z6616,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4297,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1364,Z5213,Z1364,Z1364⟩,⟨(R u45 Z2339 45),(R (R Z5693 u107 107) u112 112),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3176,Z6848,Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4436,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1490 93),Z5328,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2577 49),Z5956,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3462,Z7490,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1037 u88 88),(R Z4693 u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1810 103),(R Z5459 u112 112),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2815,Z6392,Z2815,Z2815⟩⟩,⟨⟨Z281,Z4190,Z281,Z281⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5123,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),Z5583,(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,⟨(R u124 (R u106 Z2988 106) 124),Z6692,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4326,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1393,Z5235,Z1393,Z1393⟩,⟨(R u109 Z2424 109),Z5721,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3233 u64 64),(R Z6916 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z924,Z4477,Z924,Z924⟩,⟨(R u29 Z1507 29),Z5351,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2615 113),Z6016,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3521,Z7582,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1096 24),Z4720,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5498 u107 107),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2840,Z6500,Z2840,Z2840⟩⟩,⟨⟨Z340,(R Z4231 u107 107),Z340,Z340⟩,⟨Z1304,(R Z5156 u100 100),Z1304,Z1304⟩,⟨(R u106 Z2187 106),(R Z5613 u100 100),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u124 Z3032 124),Z6740,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z671,Z4366,Z671,Z671⟩,⟨Z1413,(R Z5262 u107 107),Z1413,Z1413⟩,⟨(R u113 Z2512 113),(R Z5759 u100 100),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3301 124),Z7064,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z960,Z4518,Z960,Z960⟩,⟨(R u29 Z1555 29),(R Z5373 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2667,(R Z6099 u64 64),Z2667,Z2667⟩,⟨Z3613,Z7725,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4123,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z5076,Z1148,Z1148⟩,⟨Z1971,Z5521,Z1971,Z1971⟩,⟨Z2872,Z6556,Z2872,Z2872⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4258,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1335,Z5193,Z1335,Z1335⟩,⟨(R u109 Z2316 109),(R Z5653 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6798,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4406,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u124 Z1452 124),(R Z5303 u112 112),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2530 49),Z5812,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3341,Z7244,Z3341,Z3341⟩⟩,⟨⟨Z989,Z4549,Z989,Z989⟩,⟨(R u93 Z1593 93),(R Z5411 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2751,Z6180,Z2751,Z2751⟩,⟨Z3651,(R Z7775 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,Z4616,Z1009,Z1009⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨Z2780,Z6280,Z2780,Z2780⟩⟩,⟨⟨Z194,(R Z4170 u112 112),Z194,Z194⟩,⟨(R u24 Z1203 24),Z5106,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2029 103),(R Z5554 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2964,(R Z6628 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u12 Z519 12),Z4308,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1375,Z5220,Z1375,Z1375⟩,⟨(R u109 Z2363 109),(R Z5698 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),Z6858,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4452 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),(R Z5335 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2587 49),Z5976,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3467,Z7516,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),(R Z4702 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1822,(R (R Z5467 u100 100) u107 107),Z1822,Z1822⟩,⟨(R u103 Z2819 103),Z6408,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z291,Z4198,Z291,Z291⟩,⟨(R u24 Z1219 24),(R Z5132 u107 107),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5592 u107 107),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2999,(R Z6706 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4333,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1400,Z5243,Z1400,Z1400⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5739 u107 107),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3242,(R Z7000 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z930,(R Z4494 u112 112),Z930,Z930⟩,⟨(R u93 Z1527 93),(R Z5357 u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2628,Z6036,Z2628,Z2628⟩,⟨Z3564,Z7606,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1111 24),Z5058,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1924,Z5504,Z1924,Z1924⟩,⟨Z2846,Z6520,Z2846,Z2846⟩⟩,⟨⟨(R u103 Z344 103),Z4237,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1317,Z5163,Z1317,Z1317⟩,⟨(R Z2212 u44 44),Z5623,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3051 u107 107),Z6753,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R Z695 u16 16),Z4372,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u12 Z1419 12),Z5267,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u113 Z2516 113),(R (R Z5781 u100 100) u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3314 u112 112),(R Z7106 u64 64),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨Z969,(R Z4530 u107 107),Z969,Z969⟩,⟨(R u29 Z1565 29),(R Z5380 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2682 49),Z6128,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3617,(R Z7740 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1154 24),(R Z5083 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1976,(R Z5527 u112 112),Z1976,Z1976⟩,⟨Z2880,Z6572,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),Z4266,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5198 u100 100),Z1343,Z1343⟩,⟨(R u109 Z2320 109),Z5659,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6810,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4418,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1469 29),Z5309,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2550 113),(R (R Z5855 u107 107) u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3395,Z7285,Z3395,Z3395⟩⟩,⟨⟨Z993,(R (R Z4567 u100 100) u107 107),Z993,Z993⟩,⟨(R (R Z1629 u16 16) u64 64),Z5418,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2757,Z6196,Z2757,Z2757⟩,⟨Z3716,Z7806,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z4676 u107 107) u112 112),Z1023,Z1023⟩,⟨(R Z1737 u42 42),(R Z5448 u107 107),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2784,(R Z6292 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z244,Z4174,Z244,Z244⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5113,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2044,(R (R Z5572 u107 107) u112 112),Z2044,Z2044⟩,⟨(R u124 (R u106 Z2975 106) 124),Z6668,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z550,Z4313,Z550,Z550⟩,⟨Z1381,Z5224,Z1381,Z1381⟩,⟨(R u45 Z2383 45),Z5704,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3206,(R Z6877 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z904,Z4464,Z904,Z904⟩,⟨(R u93 Z1499 93),Z5340,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2591 49),Z5992,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3493,Z7540,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,(R Z4707 u112 112),Z1065,Z1065⟩,⟨Z1830,(R Z5475 u107 107),Z1830,Z1830⟩,⟨(R u103 Z2823 103),Z6428,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z295 u72 72),Z4208,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1255 29),Z5137,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5597,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3016,Z6714,Z3016,Z3016⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4349 u112 112),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1404,(R Z5248 u100 100),Z1404,Z1404⟩,⟨(R u49 Z2496 49),(R Z5745 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3261,(R Z7015 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z934,Z4506,Z934,Z934⟩,⟨(R u93 Z1531 93),Z5362,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2651,Z6060,Z2651,Z2651⟩,⟨Z3574,(R Z7611 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1139,Z5064,Z1139,Z1139⟩,⟨Z1943,Z5510,Z1943,Z1943⟩,⟨(R u24 Z2853 24),(R Z6532 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u8 Z354 8),Z4246,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1322,(R Z5181 u107 107),Z1322,Z1322⟩,⟨(R u45 Z2300 45),(R Z5641 u107 107),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3083 124),Z6768,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4380,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u12 Z1430 12),(R Z5279 u107 107),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2522,(R Z5788 u100 100),Z2522,Z2522⟩,⟨Z3326,Z7165,Z3326,Z3326⟩⟩,⟨⟨Z980,(R Z4535 u112 112),Z980,Z980⟩,⟨(R u29 Z1569 29),Z5388,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2734,Z6145,Z2734,Z2734⟩,⟨Z3632,Z7746,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,⟨Z1167,Z5088,Z1167,Z1167⟩,⟨(R u103 Z2010 103),Z5533,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2889 u88 88),Z6584,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4273 u100 100),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1353,Z5204,Z1353,Z1353⟩,⟨(R u109 Z2325 109),(R (R Z5667 u100 100) u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6830,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z4424,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1477 29),Z5316,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2554 113),(R Z5862 u107 107),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3437,Z7328,Z3437,Z3437⟩⟩,⟨⟨Z997,(R Z4583 u100 100),Z997,Z997⟩,⟨(R u80 Z1648 80),(R Z5425 u107 107),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2768,Z6216,Z2768,Z2768⟩,⟨Z3722,(R Z7811 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3795,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,(R Z4687 u107 107),Z1030,Z1030⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨Z2796,Z6368,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z261 8),Z4184,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z5117 u100 100),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u8 Z2048 8),(R Z5577 u112 112),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u124 (R u106 Z2984 106) 124),Z6680,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z4319,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨Z1385,(R Z5230 u112 112),Z1385,Z1385⟩,⟨(R u45 Z2395 45),(R (R Z5712 u100 100) u112 112),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3211,Z6906,Z3211,Z3211⟩⟩,⟨⟨Z920,Z4471,Z920,Z920⟩,⟨(R u29 Z1503 29),(R Z5346 u107 107),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2605 113),Z6000,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,Z7544,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z4715,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1840 u44 44),Z5480,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2831,Z6444,Z2831,Z2831⟩⟩,⟨⟨(R Z299 u72 72),(R Z4216 u100 100),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),(R Z5148 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5604,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3023 u60 60),Z6723,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4354,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1409,Z5254,Z1409,Z1409⟩,⟨(R u113 Z2508 113),Z5752,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3294,Z7055,Z3294,Z3294⟩⟩,⟨⟨Z954,Z4512,Z954,Z954⟩,⟨(R u93 Z1535 93),(R Z5368 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u124 Z2659 124),Z6080,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3591,Z7697,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1144 u88 88),Z5072,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1962,(R Z5516 u112 112),Z1962,Z1962⟩,⟨Z2867,Z6540,Z2867,Z2867⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4252,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1329,(R Z5186 u112 112),Z1329,Z1329⟩,⟨(R u45 Z2312 45),(R Z5646 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6773,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4400 u107 107),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1444,(R (R Z5298 u107 107) u112 112),Z1444,Z1444⟩,⟨(R u49 Z2526 49),(R Z5806 u107 107),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3333,Z7219,Z3333,Z3333⟩⟩,⟨⟨Z984,Z4540,Z984,Z984⟩,⟨(R u93 Z1583 93),(R Z5406 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2745,Z6160,Z2745,Z2745⟩,⟨Z3641,Z7770,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4147,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1193,(R Z5096 u107 107),Z1193,Z1193⟩,⟨(R u103 Z2019 103),Z5540,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2895 49),(R Z6600 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4292 u107 107),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1357,Z5209,Z1357,Z1357⟩,⟨(R u45 Z2332 45),(R Z5675 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6839,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R Z4431 u100 100),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1486 93),(R Z5322 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2558 113),Z5871,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,Z7371,Z3455,Z3455⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4599 u107 107),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5430,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2772,Z6240,Z2772,Z2772⟩,⟨Z3756,Z7844,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 Z1006 24),Z4607,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5437 u107 107),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2777,Z6264,Z2777,Z2777⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4156,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1199 u88 88),Z5102,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2026 103),(R Z5549 u100 100),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2942,Z6620,Z2942,Z2942⟩⟩,⟨⟨(R Z506 u76 76),Z4300,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1368,(R Z5216 u107 107),Z1368,Z1368⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z5694 u107 107),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3179 u64 64),Z6850,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4448 u107 107),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1491 93),Z5329,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2578 49),Z5960,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3463,Z7493,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1038 u88 88),(R Z4694 u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5460,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u103 Z2816 103),Z6396,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z282,Z4192,Z282,Z282⟩,⟨(R u24 Z1216 24),Z5125,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2083,Z5586,Z2083,Z2083⟩,⟨(R u106 Z2989 106),Z6696,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z568 12),Z4327,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1394,Z5238,Z1394,Z1394⟩,⟨(R (R Z2456 u44 44) u64 64),Z5723,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3234 u64 64),Z6951,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z926,Z4478,Z926,Z926⟩,⟨(R u29 Z1508 29),Z5352,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2616 113),Z6020,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3525,(R Z7587 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1099 24),Z4730,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1905 109),(R Z5499 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2841,Z6504,Z2841,Z2841⟩⟩,⟨⟨(R u103 Z341 103),(R Z4234 u112 112),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1307,(R Z5159 u107 107),Z1307,Z1307⟩,⟨Z2206,(R Z5619 u107 107),Z2206,Z2206⟩,⟨(R u124 Z3034 124),(R Z6747 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4368,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1414,(R Z5263 u112 112),Z1414,Z1414⟩,⟨(R u113 Z2513 113),(R (R (R Z5774 u100 100) u107 107) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u124 Z3303 124),(R Z7067 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z962,Z4519,Z962,Z962⟩,⟨(R u29 Z1556 29),(R (R Z5376 u100 100) u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u124 Z2669 124),(R Z6100 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3614,(R Z7729 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4124,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1149 24),(R Z5078 u100 100),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1972,(R Z5522 u100 100),Z1972,Z1972⟩,⟨Z2874,Z6560,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z414 1),Z4260,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1336,Z5194,Z1336,Z1336⟩,⟨(R u109 Z2317 109),Z5654,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6800,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4408,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u124 Z1454 124),(R Z5305 u112 112),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2531 49),Z5813,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3370,(R Z7247 u64 64),Z3370,Z3370⟩⟩,⟨⟨(R u24 Z990 24),Z4551,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u93 Z1594 93),Z5413,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2752,Z6184,Z2752,Z2752⟩,⟨Z3656,Z7789,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,Z4618,Z1017,Z1017⟩,⟨(R Z1733 u42 42),Z5442,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2781,Z6284,Z2781,Z2781⟩⟩,⟨⟨Z218,(R Z4171 u112 112),Z218,Z218⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5109 u107 107),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2030,Z5555,Z2030,Z2030⟩,⟨(R (R Z2967 u42 42) u60 60),Z6656,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R u12 Z520 12),Z4309,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1376,Z5221,Z1376,Z1376⟩,⟨(R u109 Z2364 109),(R Z5700 u112 112),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3183,(R Z6862 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4455,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),Z5336,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2588 49),Z5980,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3488,(R Z7521 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,(R Z4703 u112 112),Z1042,Z1042⟩,⟨Z1824,(R (R Z5468 u100 100) u112 112),Z1824,Z1824⟩,⟨Z2820,Z6412,Z2820,Z2820⟩⟩,⟨⟨Z292,Z4200,Z292,Z292⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5133 u112 112),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5593 u112 112),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3011,(R Z6708 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4336,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1401,Z5245,Z1401,Z1401⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5741 u107 107),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3258,Z7001,Z3258,Z3258⟩⟩,⟨⟨Z931,(R Z4496 u112 112),Z931,Z931⟩,⟨(R u93 Z1528 93),(R Z5358 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2647,Z6048,Z2647,Z2647⟩,⟨Z3566,Z7607,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5059,Z1114,Z1114⟩,⟨Z1936,Z5505,Z1936,Z1936⟩,⟨(R u24 Z2847 24),Z6524,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u103 Z345 103),Z4238,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1318,Z5164,Z1318,Z1318⟩,⟨(R Z2214 u44 44),Z5624,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3079 124),Z6756,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z696,Z4374,Z696,Z696⟩,⟨(R u12 Z1421 12),(R (R Z5272 u100 100) u112 112),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u113 Z2517 113),(R (R Z5782 u100 100) u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,Z7125,Z3318,Z3318⟩⟩,⟨⟨Z970,(R Z4531 u107 107),Z970,Z970⟩,⟨(R u29 Z1566 29),(R Z5381 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2708 113),Z6132,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3618,Z7742,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),Z5084,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2006 103),Z5528,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2883,Z6577,Z2883,Z2883⟩⟩,⟨⟨Z455,Z4268,Z455,Z455⟩,⟨Z1347,Z5199,Z1347,Z1347⟩,⟨(R u109 Z2321 109),Z5661,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6812,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z776,Z4420,Z776,Z776⟩,⟨(R u29 Z1473 29),Z5312,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2551 113),(R (R Z5856 u107 107) u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3432,(R Z7289 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z4568 u100 100) u107 107),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u80 Z1638 80),Z5419,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2762,Z6200,Z2762,Z2762⟩,⟨Z3718,(R Z7807 u64 64),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1024,(R Z4678 u107 107),Z1024,Z1024⟩,⟨(R u106 Z1755 106),(R Z5449 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2785,Z6352,Z2785,Z2785⟩⟩,⟨⟨Z247,Z4175,Z247,Z247⟩,⟨(R u24 Z1208 24),Z5114,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u8 Z2045 8),(R Z5573 u107 107),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u124 Z2976 124),(R Z6672 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z555,Z4314,Z555,Z555⟩,⟨Z1382,(R Z5225 u100 100),Z1382,Z1382⟩,⟨(R u45 Z2385 45),Z5707,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3207,Z6893,Z3207,Z3207⟩⟩,⟨⟨Z905,Z4466,Z905,Z905⟩,⟨Z1500,Z5341,Z1500,Z1500⟩,⟨(R u113 Z2602 113),Z5994,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3495,Z7541,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R Z4708 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,(R Z5476 u112 112),Z1831,Z1831⟩,⟨(R u103 Z2827 103),Z6432,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z296 u72 72),Z4211,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1278,Z5139,Z1278,Z1278⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5599,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3017,Z6720,Z3017,Z3017⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4350 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1406,Z5249,Z1406,Z1406⟩,⟨(R u49 Z2505 49),(R Z5746 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,Z7029,Z3263,Z3263⟩⟩,⟨⟨Z936,Z4507,Z936,Z936⟩,⟨(R u93 Z1532 93),(R Z5363 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2652 u60 60),Z6064,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3575,(R Z7622 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,(R Z5068 u112 112),Z1140,Z1140⟩,⟨Z1945,(R Z5511 u100 100),Z1945,Z1945⟩,⟨(R u24 Z2856 24),Z6534,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4247,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1323,(R Z5182 u107 107),Z1323,Z1323⟩,⟨(R u45 Z2303 45),(R Z5642 u107 107),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6769,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4384 u100 100),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1440,Z5281,Z1440,Z1440⟩,⟨(R u49 Z2523 49),(R (R Z5802 u107 107) u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3327,Z7180,Z3327,Z3327⟩⟩,⟨⟨Z981,(R Z4536 u112 112),Z981,Z981⟩,⟨(R u93 Z1580 93),Z5389,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2736,Z6148,Z2736,Z2736⟩,⟨Z3633,(R Z7747 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4140,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1186,Z5089,Z1186,Z1186⟩,⟨(R u103 Z2011 103),(R Z5536 u107 107),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2890 u88 88),Z6588,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4276 u100 100),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1354,Z5206,Z1354,Z1354⟩,⟨(R u109 Z2328 109),(R Z5668 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6831,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4426,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u29 Z1483 29),(R Z5317 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2555 113),(R Z5864 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,(R Z7331 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z998,(R Z4584 u100 100),Z998,Z998⟩,⟨(R u80 Z1651 80),(R Z5426 u112 112),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2769,Z6224,Z2769,Z2769⟩,⟨Z3724,(R Z7817 u64 64),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1031,(R Z4688 u107 107),Z1031,Z1031⟩,⟨(R Z1788 u39 39),(R Z5454 u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2802,Z6372,Z2802,Z2802⟩⟩,⟨⟨(R u8 Z262 8),Z4186,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u24 Z1212 24),Z5118,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u8 Z2049 8),(R Z5579 u112 112),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u124 Z2985 124),Z6682,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4320,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1386,Z5231,Z1386,Z1386⟩,⟨(R u45 Z2398 45),(R Z5716 u100 100),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3228,Z6907,Z3228,Z3228⟩⟩,⟨⟨Z921,Z4472,Z921,Z921⟩,⟨(R u29 Z1504 29),(R Z5347 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2612 113),Z6006,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3503,(R Z7545 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3855,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z4716,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1843 u44 44),(R (R Z5494 u107 107) u112 112),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u103 Z2832 103),(R Z6445 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z300,Z4218,Z300,Z300⟩,⟨(R u93 Z1292 93),(R (R Z5152 u100 100) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2179 106),Z5606,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u124 Z3026 124),Z6725,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4356,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1410,Z5256,Z1410,Z1410⟩,⟨(R u113 Z2509 113),(R (R Z5755 u100 100) u107 107),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u124 Z3295 124),Z7057,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z957,(R Z4514 u100 100),Z957,Z957⟩,⟨(R u93 Z1536 93),Z5369,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2661,Z6084,Z2661,Z2661⟩,⟨Z3593,Z7706,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3927,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1145 u88 88),Z5073,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1963,Z5517,Z1963,Z1963⟩,⟨Z2868,Z6546,Z2868,Z2868⟩⟩,⟨⟨(R u8 Z366 8),Z4253,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1330,Z5188,Z1330,Z1330⟩,⟨(R u109 Z2313 109),Z5648,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3089 124),(R Z6778 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4402 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u124 Z1446 124),(R Z5299 u107 107),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2527 49),(R Z5807 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3335,Z7238,Z3335,Z3335⟩⟩,⟨⟨Z985,Z4546,Z985,Z985⟩,⟨(R u93 Z1590 93),(R Z5407 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2748,Z6164,Z2748,Z2748⟩,⟨Z3642,Z7771,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4148,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1195 u88 88),(R Z5097 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2022 103),Z5541,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2921 113),Z6605,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z502,(R Z4293 u112 112),Z502,Z502⟩,⟨Z1358,Z5210,Z1358,Z1358⟩,⟨(R u45 Z2333 45),Z5676,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6840,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z830,(R Z4432 u100 100),Z830,Z830⟩,⟨(R u93 Z1487 93),Z5325,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2574,Z5874,Z2574,Z2574⟩,⟨Z3456,(R Z7376 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4600 u107 107),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5431,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2773,Z6244,Z2773,Z2773⟩,⟨Z3758,Z7846,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1007 24),Z4608,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5438 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2778,Z6272,Z2778,Z2778⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4167 u107 107),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1200,Z5103,Z1200,Z1200⟩,⟨(R u103 Z2027 103),(R Z5550 u100 100),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2946,Z6624,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4305,Z512,Z512⟩,⟨Z1369,(R Z5217 u112 112),Z1369,Z1369⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5696 u107 107),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3180 u64 64),(R Z6855 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4450 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1492 93),(R Z5330 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2579 49),Z5964,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3464,(R Z7500 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1039,(R Z4695 u112 112),Z1039,Z1039⟩,⟨Z1819,Z5462,Z1819,Z1819⟩,⟨Z2817,(R Z6397 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z283,Z4194,Z283,Z283⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5126,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5587,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2990,(R Z6700 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z573 12),Z4328,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1395,(R Z5241 u107 107),Z1395,Z1395⟩,⟨(R (R Z2457 u16 16) u44 44),Z5724,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3235 u64 64),Z6960,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z927,Z4480,Z927,Z927⟩,⟨(R u29 Z1509 29),(R Z5353 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2617 113),Z6024,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3559,Z7589,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1107 24),Z4731,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1906 109),(R Z5501 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2843,Z6512,Z2843,Z2843⟩⟩,⟨⟨(R u103 Z342 103),(R Z4235 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1309,(R Z5160 u112 112),Z1309,Z1309⟩,⟨Z2209,(R Z5620 u112 112),Z2209,Z2209⟩,⟨Z3038,Z6750,Z3038,Z3038⟩⟩,⟨⟨(R Z693 u16 16),Z4369,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1415,Z5264,Z1415,Z1415⟩,⟨(R u113 Z2514 113),(R (R Z5775 u100 100) u107 107),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3305,Z7087,Z3305,Z3305⟩⟩,⟨⟨Z967,Z4520,Z967,Z967⟩,⟨(R u29 Z1557 29),(R (R Z5377 u100 100) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u124 Z2672 124),Z6108,(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3615,Z7733,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1151 24),Z5079,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1974,Z5523,Z1974,Z1974⟩,⟨Z2877,Z6564,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),Z4262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5195,Z1341,Z1341⟩,⟨(R u109 Z2318 109),(R Z5657 u107 107),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z6805 u64 64),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4414,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u124 Z1457 124),(R Z5306 u112 112),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2532 49),Z5816,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3392,(R Z7256 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z991,Z4552,Z991,Z991⟩,⟨(R u93 Z1595 93),Z5414,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2754,Z6191,Z2754,Z2754⟩,⟨Z3672,Z7803,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z4620,Z1018,Z1018⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨Z2782,Z6288,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z221 65),(R Z4172 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1205 24),(R Z5110 u112 112),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2041,Z5557,Z2041,Z2041⟩,⟨(R (R Z2970 u42 42) u60 60),Z6660,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4310,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1378,Z5222,Z1378,Z1378⟩,⟨(R u109 Z2365 109),(R Z5701 u112 112),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3195,(R Z6873 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z883,Z4462,Z883,Z883⟩,⟨(R u93 Z1497 93),Z5338,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2589 49),Z5988,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3489,Z7523,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R Z4704 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,(R Z5471 u100 100),Z1825,Z1825⟩,⟨(R u103 Z2821 103),Z6416,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z293,Z4202,Z293,Z293⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5134,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u106 Z2170 106),Z5594,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3012,(R Z6712 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4347 u107 107),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1402,Z5246,Z1402,Z1402⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z5742 u107 107),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3259,Z7010,Z3259,Z3259⟩⟩,⟨⟨Z932,Z4498,Z932,Z932⟩,⟨(R u93 Z1529 93),Z5359,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2649 u60 60),Z6052,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3569,Z7609,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1127,Z5060,Z1127,Z1127⟩,⟨Z1937,Z5508,Z1937,Z1937⟩,⟨(R u24 Z2850 24),Z6528,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u103 Z346 103),Z4239,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1320,(R (R Z5178 u107 107) u112 112),Z1320,Z1320⟩,⟨(R u45 Z2297 45),(R (R Z5638 u107 107) u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3080 124),(R Z6763 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4378,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u12 Z1425 12),(R Z5273 u100 100),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2518 113),(R Z5784 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,(R Z7127 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z971,(R Z4532 u107 107),Z971,Z971⟩,⟨(R u29 Z1567 29),(R Z5385 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2714 113),Z6136,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3619,Z7743,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4132,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1158 24),Z5086,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2007 103),Z5530,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2887,Z6578,Z2887,Z2887⟩⟩,⟨⟨Z459,Z4270,Z459,Z459⟩,⟨Z1348,(R Z5202 u107 107),Z1348,Z1348⟩,⟨(R u109 Z2322 109),Z5662,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3100 124),(R Z6817 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4422,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1475 29),Z5314,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2552 113),(R Z5858 u107 107),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3433,Z7312,Z3433,Z3433⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4572 u100 100) u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u80 Z1642 80),Z5420,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2763,Z6204,Z2763,Z2763⟩,⟨Z3719,Z7808,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R Z4679 u107 107),Z1025,Z1025⟩,⟨(R u106 Z1756 106),Z5450,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2786,Z6360,Z2786,Z2786⟩⟩,⟨⟨(R u8 Z249 8),Z4176,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5115,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u8 Z2046 8),(R Z5575 u107 107),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2979,Z6673,Z2979,Z2979⟩⟩,⟨⟨(R Z559 u76 76),Z4316,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1383,Z5226,Z1383,Z1383⟩,⟨(R u45 Z2386 45),(R Z5708 u100 100),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3208,(R Z6900 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z906,Z4468,Z906,Z906⟩,⟨(R u29 Z1501 29),(R Z5342 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2603 113),Z5996,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3496,Z7542,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z4713,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5477,Z1834,Z1834⟩,⟨(R u103 Z2829 103),Z6436,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z297 u72 72),Z4212,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5143 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5602 u107 107),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3018,Z6721,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4351 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1407,(R Z5252 u107 107),Z1407,Z1407⟩,⟨(R u113 Z2506 113),Z5748,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u124 Z3291 124),(R Z7030 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z941,Z4508,Z941,Z941⟩,⟨(R u93 Z1533 93),Z5364,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2653 u60 60),Z6068,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3578,Z7625,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),Z5069,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1946,Z5512,Z1946,Z1946⟩,⟨(R u24 Z2859 24),Z6536,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4248,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1327,(R Z5183 u112 112),Z1327,Z1327⟩,⟨(R u45 Z2305 45),(R Z5643 u112 112),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3085 124),Z6770,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z722,Z4386,Z722,Z722⟩,⟨Z1441,Z5283,Z1441,Z1441⟩,⟨(R u49 Z2524 49),(R Z5803 u107 107),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z7204,Z3328,Z3328⟩⟩,⟨⟨Z982,Z4538,Z982,Z982⟩,⟨(R u93 Z1581 93),(R (R Z5403 u107 107) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2742,Z6152,Z2742,Z2742⟩,⟨Z3635,Z7761,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4144,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1187,Z5090,Z1187,Z1187⟩,⟨(R u103 Z2012 103),(R Z5537 u112 112),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2891 u88 88),Z6592,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z491,Z4277,Z491,Z491⟩,⟨Z1355,Z5207,Z1355,Z1355⟩,⟨Z2329,(R Z5671 u100 100),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6833,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4428,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u93 Z1484 93),Z5318,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2556 113),(R Z5865 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,Z7345,Z3452,Z3452⟩⟩,⟨⟨Z999,(R Z4588 u100 100),Z999,Z999⟩,⟨(R Z1654 u88 88),Z5427,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2770,Z6228,Z2770,Z2770⟩,⟨Z3733,Z7833,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1035,(R Z4691 u107 107),Z1035,Z1035⟩,⟨Z1789,Z5455,Z1789,Z1789⟩,⟨Z2805,Z6380,Z2805,Z2805⟩⟩,⟨⟨(R u8 Z263 8),Z4187,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5121 u107 107),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2050 8),(R Z5580 u112 112),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z6684,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z4324,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨Z1388,Z5233,Z1388,Z1388⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5719 u107 107),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3229,Z6911,Z3229,Z3229⟩⟩,⟨⟨Z922,(R Z4475 u100 100),Z922,Z922⟩,⟨(R u29 Z1505 29),Z5348,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2613 113),Z6008,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3505,Z7559,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1091,Z4717,Z1091,Z1091⟩,⟨(R Z1844 u44 44),(R Z5495 u107 107),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u103 Z2833 103),(R Z6448 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u8 Z303 8),Z4219,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1293 93),(R Z5153 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2180 106),Z5607,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 Z3029 124),(R Z6730 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4362,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1411,Z5257,Z1411,Z1411⟩,⟨(R u113 Z2510 113),(R (R Z5756 u100 100) u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u124 Z3297 124),Z7058,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z958,(R Z4515 u100 100),Z958,Z958⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨(R u124 Z2663 124),Z6088,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3595,Z7707,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3958,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,Z5074,Z1146,Z1146⟩,⟨Z1966,Z5519,Z1966,Z1966⟩,⟨Z2869,Z6548,Z2869,Z2869⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4254,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1331,Z5189,Z1331,Z1331⟩,⟨(R u109 Z2314 109),Z5649,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6793,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4403 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u124 Z1448 124),(R Z5301 u107 107),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2528 49),(R Z5809 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3337,Z7240,Z3337,Z3337⟩⟩,⟨⟨Z986,Z4547,Z986,Z986⟩,⟨(R u93 Z1591 93),(R Z5408 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2749,(R Z6168 u64 64),Z2749,Z2749⟩,⟨Z3644,Z7773,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4151 u100 100),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1196 u88 88),Z5098,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2023 103),(R Z5542 u100 100),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2927 113),Z6608,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4294 u112 112),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1359,Z5211,Z1359,Z1359⟩,⟨(R u45 Z2337 45),Z5678,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z6842,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4433,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1488 93),Z5326,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2575,Z5914,Z2575,Z2575⟩,⟨Z3458,Z7390,Z3458,Z3458⟩⟩,⟨⟨Z1003,(R Z4602 u112 112),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5432,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2774,Z6252,Z2774,Z2774⟩,⟨Z3759,(R Z7848 u64 64),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37340 ok37340)
