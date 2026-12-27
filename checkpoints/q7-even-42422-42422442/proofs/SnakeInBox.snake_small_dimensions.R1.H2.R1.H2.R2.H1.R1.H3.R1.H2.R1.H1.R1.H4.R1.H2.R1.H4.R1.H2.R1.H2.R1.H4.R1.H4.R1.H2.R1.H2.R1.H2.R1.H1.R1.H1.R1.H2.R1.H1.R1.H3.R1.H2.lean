import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s32951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 990878240020267148) (lf 8855337961075482624028) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499739) (lf 139653010145376) (lf 499739) (lf 499739)) (node (lf 942187) (lf 17181081620) (lf 942187) (lf 942187))) (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 7379481348182792060968) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223028280) (lf 1130537656955863062) (lf 175926223028280) (lf 175926223028280)) (node (lf 132506789388457) (lf 127555697705016) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956871) (lf 86871082516496) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 139649520484396) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 1130533262130511942) (lf 14966907023) (lf 14966907023)) (node (lf 16175194345) (lf 9076897052742051069988) (lf 16175194345) (lf 16175194345))) (node (node (lf 7822230220957683957892) (lf 7084324427007554584600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159665344664) (lf 1098953083654373384) (lf 123159665344664) (lf 123159665344664)) (lf 9445881521099734106334))) (node (node (node (lf 4630585349) (lf 3359023) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 7379454321087469649950) (lf 29140078370853) (lf 29140078370853)) (node (lf 1400987) (lf 1130531058946473992) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 90170020102166) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261243017) (lf 3211631) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160329) (lf 100066832859176) (lf 128105521160329) (lf 128105521160329)) (node (lf 125908377182341) (lf 16846258284) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234301610) (lf 135253218738246) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361882121) (lf 7084369458605781860368) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174817453) (lf 9371765740242601426990) (lf 16174817453) (lf 16174817453)) (node (lf 14430150867) (lf 76974940848136) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 8707746009480191049784) (lf 2007157) (lf 2007157))) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 123157516910646) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056415) (lf 101164465455116) (lf 2056415) (lf 2056415)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682631049348) (lf 7084360459103108497438) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953559213) (lf 1130533258238197772) (lf 12953559213) (lf 12953559213)) (node (lf 7449944167) (lf 9076536757075279380502) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559947) (lf 3219847) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068532865973856059428) (lf 1376296) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430036103) (lf 1130531060825522212) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 135256305746036) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1179664) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 116559910174766) (lf 12148170899) (lf 12148170899)) (node (lf 16443416773) (lf 127552476479496) (lf 16443416773) (lf 16443416773)) (node (lf 69826975260727) (lf 1044942872669454404) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7896026205551489900678) (lf 86871887822876) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 9371909865326282195008) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 8781388846397831544844) (lf 15101304989) (lf 15101304989)) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981128999046) (lf 131951999451166) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8523341855) (lf 137998642053140) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 11006509092) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523466) (lf 6641512492847125954576) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 61026049810471) (lf 100067101294636) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 1130512370469748792) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773485231) (lf 8707745998485074772004) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339626131) (lf 6198817661073102192664) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 105565196386356) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430036119) (lf 9002758780282980319240) (lf 14430036119) (lf 14430036119)) (node (lf 1144050110474928310) (lf 9003056051943247773766) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 101715094446217) (lf 7084360458003596869660) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719529) (lf 1736788) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038111) (lf 7231862345302922264590) (lf 14967038111) (lf 14967038111)) (lf 3277079)))) (node (node (node (node (lf 1161938600137375748) (lf 3309861) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1302559) (lf 131951865233436) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 1130480481410842632) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 8560036929110215540756) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209028) (lf 3195235) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335497) (lf 9371729708147047514152) (lf 101716168335497) (lf 101716168335497)) (node (lf 12953559225) (lf 11141341222) (lf 12953559225) (lf 12953559225)) (node (lf 1080992019110461608) (lf 135252279214136) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 96217938911371) (lf 92368640737296) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745468561) (lf 117659287601196) (lf 11745468561) (lf 11745468561)) (node (lf 130855441318030) (lf 138004279394384) (lf 130855441318030) (lf 130855441318030)) (node (lf 17248952557) (lf 882796791798988838) (lf 17248952557) (lf 17248952557))) (node (node (lf 47830836387863) (lf 7895990173451506008088) (lf 47830836387863) (lf 47830836387863)) (node (lf 65425170161703) (lf 109963377180726) (lf 65425170161703) (lf 65425170161703)) (node (lf 778333) (lf 9003056017858387312648) (lf 778333) (lf 778333)) (lf 9408965512754617893054))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599102173188) (lf 8855193846986918133790) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1548349) (lf 1130538755527983112) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 10066984982) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793297612932) (lf 3408241) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7181033515) (lf 7379562412976084877352) (lf 7181033515) (lf 7181033515)) (node (lf 1026937276696404100) (lf 16846323828) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315742765) (lf 15972810832) (lf 7315742765) (lf 7315742765))) (node (node (lf 1225023080250834952) (lf 100065222246416) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16174620817) (lf 8855301942174068244526) (lf 16174620817) (lf 16174620817)) (node (lf 14430134419) (lf 6124994647185017716744) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 1062950674377605176) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782161559) (lf 7822320290746845429784) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 109964048269376) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728667) (lf 127552744914956) (lf 1728667) (lf 1728667)) (lf 3260675))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (node (lf 10846928735012546469894) (lf 9371756724247253647390) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12684992669) (lf 1130504671069667342) (lf 12684992669) (lf 12684992669)) (node (lf 7986864231) (lf 828744800177422358) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887580933094851559428) (lf 3441021) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11611234469) (lf 117659019165736) (lf 11611234469) (lf 11611234469)) (node (lf 44535120453701) (lf 1130538757407031332) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291503) (lf 7231871364596804927524) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 117657408552976) (lf 1220629) (lf 1220629)) (node (lf 1089971177462849682) (lf 9371954891426951331886) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9003002017000365523092) (lf 135249057988616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798700558169410289718) (lf 140750642348100) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759301653) (lf 7379454319987958022172) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 139650862661696) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338135) (lf 1098955282677628940) (lf 6510338135) (lf 6510338135)) (lf 3293453))) (node (node (node (lf 11208417415) (lf 3211601) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 116558836432926) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114341567) (lf 1130537656821645332) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 134151425392676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17043571204107) (lf 7895891089861657165840) (lf 17043571204107) (lf 17043571204107)) (node (lf 11142328850567594852366) (lf 100067101294636) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15638012101) (lf 1130533261190987832) (lf 15638012101) (lf 15638012101)) (node (lf 9372026984762366017710) (lf 1153029267752779812) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339658901) (lf 6420223625954293252120) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025317) (lf 9371846808334429126708) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 8560117987306438590472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 1099005860212703312) (lf 2056427) (lf 2056427))) (node (node (lf 828746454143238280) (lf 98966515908636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 131956428636256) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 9002893891570336563214) (lf 1843297) (lf 1843297)) (lf 3490073)))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399822) (lf 116558702215196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056381) (lf 10402988040) (lf 2056381) (lf 2056381)) (node (lf 133056612319460) (lf 8560172037099036901396) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 110512261111943) (lf 3211625) (lf 110512261111943) (lf 110512261111943)) (node (lf 11342749833) (lf 98967321215016) (lf 11342749833) (lf 11342749833)) (node (lf 1459221260487163973) (lf 13154607172) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 1080992018976014504) (lf 127556503011396) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10671480967) (lf 94567664025616) (lf 10671480967) (lf 10671480967)) (node (lf 16174669993) (lf 98967723868206) (lf 16174669993) (lf 16174669993)) (node (lf 62128917192777) (lf 1130533264412213352) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986913395) (lf 1044926379995037734) (lf 7986913395) (lf 7986913395))) (node (node (lf 84022336846697872777953286) (lf 6715425574329711493144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12765570287955020955674) (lf 1153055654153191432) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 141303419248833))) (node (node (node (lf 10000343173) (lf 3178809) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 7822194193255813709854) (lf 125906229469349) (lf 125906229469349)) (node (lf 532541) (lf 10403020812) (lf 532541) (lf 532541)) (node (lf 16443613413) (lf 135249997512726) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033287691) (lf 3342709) (lf 5033287691) (lf 5033287691)) (node (lf 15772000427) (lf 105564391079976) (lf 15772000427) (lf 15772000427)) (node (lf 1468220762355195910) (lf 2097307) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 132507057873069) (lf 129757942218856) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731940489) (lf 8855301925681393827856) (lf 9731940489) (lf 9731940489)) (node (lf 1080959579624636560) (lf 109962840309806) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 64327135043605) (lf 9076473698983914684424) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706416615636) (lf 8707908139066776682552) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 100615985488007) (lf 139648178307096) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 117660629778496) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 135249326424076) (lf 1810525) (lf 1810525)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912193109417990) (lf 9371765731446508404766) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4362592303) (lf 1130531059349127182) (lf 4362592303) (lf 4362592303)) (node (lf 7986798631) (lf 1153030366324899862) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049483) (lf 3359103) (lf 95118293049483) (lf 95118293049483)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (node (lf 44535120453641) (lf 137999850012710) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538450182190) (lf 1153012775078117412) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 46731190542357) (lf 139647641436176) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864357) (lf 7896026217641687826484) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672326) (lf 8560027915313891016712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310323415) (lf 8781713136357328388164) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1261038683667218452) (lf 6715389547731715719196) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 31339638497305) (lf 139651399532616) (lf 31339638497305) (lf 31339638497305)) (node (lf 6376054815) (lf 90169483231246) (lf 6376054815) (lf 6376054815)) (lf 3440913))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 9371954882630858309662) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819226783) (lf 1130494776001740822) (lf 12819226783) (lf 12819226783)) (node (lf 13282160193960349040712) (lf 11140726822) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25840603750411) (lf 6346382602065745772560) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819226791) (lf 7896071249239915102252) (lf 12819226791) (lf 12819226791)) (node (lf 1044945627757707400) (lf 1130512371275055172) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129856913489) (lf 9076689887159191650340) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 92369177608216) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 116560312827956) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101255881) (lf 9002893888271801679880) (lf 15101255881) (lf 15101255881)) (node (lf 2089087) (lf 9003074085033454960744) (lf 2089087) (lf 2089087))) (node (node (lf 1302683) (lf 100066027552796) (lf 1302683) (lf 1302683)) (node (lf 864792845495992488) (lf 2080894) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 193520556818512) (lf 90169885884436) (lf 193520556818512) (lf 193520556818512)) (lf 3473693)))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 999886538786652302) (lf 139648446742556) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056383) (lf 1130504670667014152) (lf 2056383) (lf 2056383)) (node (lf 7047258181) (lf 1062930883168305172) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111941) (lf 3178861) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447385737) (lf 98967321215016) (lf 128104447385737) (lf 128104447385737)) (node (lf 1459221260487139332) (lf 2056272) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15906726091) (lf 17181474884) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 95667175669776) (lf 1187857) (lf 1187857)) (node (lf 12953428137) (lf 7379517380278345973806) (lf 12953428137) (lf 12953428137)) (node (lf 1513262256791027728) (lf 1130537662727225452) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16577880275) (lf 1153049059096592422) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301523) (lf 98966247473176) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 139650191573046) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413)) (lf 1157564758318907584))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (node (lf 810742502202318980) (lf 7084333437505344225310) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4094009373) (lf 1130494775330652172) (lf 4094009373) (lf 4094009373)) (node (lf 16443547813) (lf 7231862349700968775702) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3277175) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 1130511269615927332) (lf 14430052551) (lf 14430052551)) (node (lf 1080994218402152620) (lf 135255768875116) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3422724115) (lf 109960827043856) (lf 3422724115) (lf 3422724115)) (node (lf 1466419) (lf 131953073193006) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 101164197019656) (lf 14295916693) (lf 14295916693)) (node (lf 1103514964915290292) (lf 1153055657374416952) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6715326495144419672198) (lf 131951596797976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 7896161332227578953792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761941) (lf 7231862344203410636812) (lf 761941) (lf 761941)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3162439) (lf 4765048839) (lf 4765048839)) (node (lf 127005875364007) (lf 9371810767442782191646) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309023) (lf 1130493676355878932) (lf 4228309023) (lf 4228309023)) (node (lf 15638257863) (lf 91270471270436) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906218125) (lf 98967589650476) (lf 15906218125) (lf 15906218125)) (node (lf 57729259970569) (lf 1130537658029604902) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114734831) (lf 8707691955289546227748) (lf 17114734831) (lf 17114734831))) (node (node (lf 83417800140907063963435012) (lf 7084252369413516525592) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025196665124454420) (lf 7379562419573154644020) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134423) (lf 6789149491433807593480) (lf 14430134423) (lf 14430134423)) (node (lf 1144050111280365782) (lf 1062958370958999622) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10268893333) (lf 9371720694350722990108) (lf 10268893333) (lf 10268893333)) (node (lf 11511056563710483300376) (lf 9372026963314640552008) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 17114603743) (lf 135249460641806) (lf 17114603743) (lf 17114603743)) (lf 3195157))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999369) (lf 94569274638376) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047702584) (lf 137998776270870) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282160193960348811304) (lf 17181229094) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9961448981879765196806) (lf 6198817656675055681552) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 96218744414351) (lf 116559775957036) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663115) (lf 1130534361507938372) (lf 1663115) (lf 1663115)) (node (lf 1657386792527921232) (lf 9076843009546522525732) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 6641530511650192507012) (lf 92369177608216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 131953475846196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239449) (lf 9002902895471056437256) (lf 15101239449) (lf 15101239449)) (lf 1720444884026638398)) (node (node (lf 10478164998020038606868) (lf 105563585773596) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845361676440) (lf 139652204838996) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 140752589668572) (lf 9932767252) (lf 140752589668572) (lf 140752589668572)) (lf 3440927))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 990895282651873428) (lf 109961632350236) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516147) (lf 139654083887216) (lf 516147) (lf 516147)) (node (lf 1594336947366314084) (lf 7231862348601457147924) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416524455) (lf 95668786282536) (lf 12416524455) (lf 12416524455)) (node (lf 175926223011896) (lf 1130538756467507222) (lf 175926223011896) (lf 175926223011896)) (node (lf 128108474212521) (lf 129754720993336) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96217938927759) (lf 9371657637358869921808) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 7896161321232462676012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040648847) (lf 1130534361642156102) (lf 16040648847) (lf 16040648847)) (node (lf 17248952559) (lf 828753596270444582) (lf 17248952559) (lf 17248952559))) (node (node (lf 7822230220957885309060) (lf 94568200896536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508519) (lf 7822284278442500816950) (lf 65424767508519) (lf 65424767508519)) (node (lf 117661972889752) (lf 1107960283043332104) (lf 117661972889752) (lf 117661972889752)) (lf 9445881521099734106302))) (node (node (node (lf 1409392645) (lf 3457327) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 92369580261406) (lf 55528894341157) (lf 55528894341157)) (node (lf 2056363) (lf 1130533257969762312) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 91269531746326) (lf 7852564549) (lf 7852564549))) (node (node (lf 6198790635083801870468) (lf 3244399) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 8264961092519480180776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125358554284229) (lf 15973179502) (lf 125358554284229) (lf 125358554284229)) (node (lf 1941613) (lf 17181491270) (lf 1941613) (lf 1941613))) (node (node (lf 1224988445433233416) (lf 7379517363785671557136) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16174653585) (lf 105564793733166) (lf 16174653585) (lf 16174653585)) (node (lf 16309199059) (lf 78074452492296) (lf 16309199059) (lf 16309199059)) (node (lf 7852679253) (lf 891813886658396216) (lf 7852679253) (lf 7852679253))) (node (node (lf 118208171548823) (lf 105563317338136) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505339063) (lf 9371954895824997842998) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 107761535320076) (lf 1826971) (lf 1826971)) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 98966650126366) (lf 1368103) (lf 1368103)) (node (lf 12953559197) (lf 1130538755796418572) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 1153011674626949142) (lf 7986815079) (lf 7986815079))) (node (node (lf 15944059559941) (lf 3375485) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068532857727317475340) (lf 139649252048936) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15503777927) (lf 1130533259848810532) (lf 15503777927) (lf 15503777927)) (node (lf 62129856929839) (lf 17181868148) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161207443) (lf 139647641436176) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 9371900848231422787630) (lf 16308936883) (lf 16308936883)) (node (lf 14295802005) (lf 129751499767816) (lf 14295802005) (lf 14295802005)) (node (lf 69826975162455) (lf 1062957271447371844) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7896026205551422750854) (lf 86871887822876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 123158187999296) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832803997) (lf 1153011673955860492) (lf 14832803997) (lf 14832803997)) (lf 3178765))) (node (node (node (lf 10134610055) (lf 3244363) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981531652230) (lf 1294366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12953575607) (lf 1130531059751780372) (lf 12953575607) (lf 12953575607)) (node (lf 16577781959) (lf 127554355527716) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907278172292) (lf 6715299469142098378768) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026049777679) (lf 7822239236948668891180) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012103) (lf 101165472284728) (lf 15638012103) (lf 15638012103)) (node (lf 17114718439) (lf 8781532974780047196196) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108525670547) (lf 7084261376612771282968) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 9371810779537410097204) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577650839) (lf 1153012773199069192) (lf 16577650839) (lf 16577650839)) (node (lf 9372058511608756486326) (lf 1153049061244076102) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10268876937) (lf 7379508363183486566428) (lf 10268876937) (lf 10268876937)) (node (lf 106115288719513) (lf 139652204838996) (lf 106115288719513) (lf 106115288719513)) (node (lf 2089183) (lf 8560027918612425900046) (lf 2089183) (lf 2089183)) (lf 3408153)))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 10551816850382935736334) (lf 1277980) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 1130481580922486792) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 828743700665794580) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 3228003) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160359) (lf 6715425583125804515368) (lf 128105521160359) (lf 128105521160359)) (node (lf 17248559293) (lf 16845684774) (lf 17248559293) (lf 17248559293)) (node (lf 8855486620552901755048) (lf 17181376568) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671480971) (lf 92368640737296) (lf 10671480971) (lf 10671480971)) (node (lf 16174669997) (lf 123156845821996) (lf 16174669997) (lf 16174669997)) (node (lf 130856783528078) (lf 138004547862608) (lf 130856783528078) (lf 130856783528078)) (node (lf 17248952553) (lf 9002893904764476096550) (lf 17248952553) (lf 17248952553))) (node (node (lf 47832447000599) (lf 8855220865286147522584) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 109963377180726) (lf 65424633159703) (lf 65424633159703)) (node (lf 761883) (lf 9076842994153359736840) (lf 761883) (lf 761883)) (lf 141304358904033))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927599370608644) (lf 92369580261406) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4362575925) (lf 140754333794312) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 127553416003606) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793767399558) (lf 3457393) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10994736874783114616842) (lf 105564391079976) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 125358554259588) (lf 16509747227) (lf 125358554259588) (lf 125358554259588)) (node (lf 7584194605) (lf 16375513168) (lf 7584194605) (lf 7584194605))) (node (node (lf 79724190736521) (lf 9371765723749927010320) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174817425) (lf 105564793733166) (lf 16174817425) (lf 16174817425)) (node (lf 16309182611) (lf 6789077433839769534472) (lf 16309182611) (lf 16309182611)) (node (lf 13724904574675183108148) (lf 1098979471933440056) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488019) (lf 109961363914776) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 109964048269376) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056395) (lf 129751768203276) (lf 2056395) (lf 2056395)) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912193109426215) (lf 7379517371482252951582) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 864795044384964764) (lf 1130511268139532302) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7449927751) (lf 9002839852772854530070) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611234445) (lf 123156577386536) (lf 11611234445) (lf 11611234445)) (node (lf 57729259987013) (lf 1130504672680280102) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584177088541573222) (lf 7305658340891777351716) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 15944596496403) (lf 123154966773776) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 131953073193006) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 17180983304) (lf 1761367) (lf 1761367)) (node (lf 13798732086115580952630) (lf 9003056050843736145988) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 31337759301641) (lf 92369446043676) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772715033) (lf 116561655005256) (lf 31339772715033) (lf 31339772715033)) (node (lf 8523620447) (lf 140746884251660) (lf 8523620447) (lf 8523620447)) (lf 3211535))) (node (node (node (lf 13355901063) (lf 3244369) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241189) (lf 117658348077086) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292335) (lf 1130538756333289492) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 135250937036836) (lf 1908841) (lf 1908841))) (node (node (lf 17043571204103) (lf 83572547584016) (lf 17043571204103) (lf 17043571204103)) (node (lf 11745452199) (lf 9371765739143089799212) (lf 11745452199) (lf 11745452199)) (node (lf 13490495625) (lf 1130534360702631992) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 8560181053094384680996) (lf 1974385) (lf 1974385))) (node (node (lf 117108525703317) (lf 6641584554839210524696) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025301) (lf 116560312827956) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101255893) (lf 8707691939896383438856) (lf 15101255893) (lf 15101255893)) (node (lf 208914994659388) (lf 1108013059601662032) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 237595) (lf 9371756723147742019612) (lf 237595) (lf 237595)) (node (lf 101716973658265) (lf 1835104) (lf 101716973658265) (lf 101716973658265)) (node (lf 1585320401457348688) (lf 140747018469390) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375389)))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 1204359) (lf 1204359)) (node (lf 86441664369572064459407374) (lf 9371900838335818137628) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 16845438984) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 8560181044298291658772) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432581) (lf 3260777) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637749925) (lf 7822230227550390878248) (lf 15637749925) (lf 15637749925)) (node (lf 1459212463588810756) (lf 16845930564) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 7449976939) (lf 129755526299716) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222791) (lf 7084333429808762830864) (lf 11745222791) (lf 11745222791)) (node (lf 12953444497) (lf 8855247898978539700270) (lf 12953444497) (lf 12953444497)) (node (lf 53331750363153) (lf 1130538761970434152) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896947) (lf 1062940778772955174) (lf 7986896947) (lf 7986896947))) (node (node (lf 84023517546408279848181778) (lf 7084360455804573614104) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 93696104703966975552176150) (lf 123157516910646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 1153056753664835592) (lf 1827037) (lf 1827037)) (lf 141304291786976))) (node (node (node (lf 11074084997) (lf 3211577) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 94568603549726) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074925) (lf 16845471756) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 17181098006) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3162487) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 109962437656616) (lf 11745452171) (lf 11745452171)) (node (lf 1468229558448218118) (lf 2097403) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 132507057823917) (lf 135255500439656) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 79724123619464) (lf 105562780467216) (lf 79724123619464) (lf 79724123619464)) (node (lf 1080969475363537040) (lf 9371846805035894243374) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 12544308438262509879316) (lf 1153003977105915912) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 134706416615604) (lf 9003056044246666379320) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532423) (lf 116558433779736) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 17181016076) (lf 6510321749) (lf 6510321749)) (lf 3449251))) (node (node (node (lf 4764852231) (lf 3227973) (lf 4764852231) (lf 4764852231)) (node (lf 100617059377319) (lf 105563719991326) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592287) (lf 1130485979774369812) (lf 4362592287) (lf 4362592287)) (node (lf 6912794663) (lf 1062931982679932950) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 3383707) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611185293) (lf 95669054717996) (lf 11611185293) (lf 11611185293)) (node (lf 57729259986953) (lf 1130531060959739942) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735787) (lf 7231952429390097743908) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801155093) (lf 6420169582758764707864) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 8855256909476329340980) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617996332616565440534) (lf 8707601867903835865096) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310323383) (lf 9003074065242245660740) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1261038683667218440) (lf 94568469331996) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35737953443865) (lf 117661166649416) (lf 35737953443865) (lf 35737953443865)) (node (lf 8523603999) (lf 101164599672846) (lf 8523603999) (lf 8523603999)) (lf 3457297))) (node (node (node (lf 22541129293831) (lf 3490135) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833158153) (lf 131951999451166) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114325167) (lf 1130504671606538262) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960349040680) (lf 127554489745446) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 25840603750407) (lf 6715317483540607893520) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745419407) (lf 105564659515436) (lf 11745419407) (lf 11745419407)) (node (lf 1663051) (lf 138001863278660) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 8707908128071660404772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525670533) (lf 7895963151853741735960) (lf 117108525670533) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 8855401024664405458996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101255833) (lf 9076680864566774104072) (lf 15101255833) (lf 15101255833)) (node (lf 69826975227967) (lf 1153056760107286632) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1269907) (lf 9371765730346996776988) (lf 1269907) (lf 1269907)) (node (lf 864792845495992472) (lf 9371909876321398472788) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 193520556802128) (lf 101165002326036) (lf 193520556802128) (lf 193520556802128)) (lf 3490077)))) (node (node (node (node (lf 872488965) (lf 3375405) (lf 872488965) (lf 872488965)) (node (lf 999903581552459926) (lf 6346436652957855711262) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 1130511267736879112) (lf 1466539) (lf 1466539)) (node (lf 7047258149) (lf 140747421122580) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001391241) (lf 3244397) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524425) (lf 9371756729744811786280) (lf 12416524425) (lf 12416524425)) (node (lf 125908377215173) (lf 15570526312) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943819) (lf 13288210502) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 7379508356586416799760) (lf 9346855575561) (lf 9346855575561)) (node (lf 11611218065) (lf 100067235512366) (lf 11611218065) (lf 11611218065)) (node (lf 1513271052884049936) (lf 1130537662861443182) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16577880243) (lf 9076897053841562697766) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834835) (lf 7084369463003828371480) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 7896161326730020814902) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810587) (lf 8559955859918876213260) (lf 1810587) (lf 1810587)) (lf 1157564758318907584))) (node (node (node (lf 13221601413) (lf 3473723) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631073957) (lf 95668115193886) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 499757) (lf 1130504670935449612) (lf 499757) (lf 499757)) (node (lf 15369543845) (lf 7305649325995941199894) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3342711) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 9371846801737359360040) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503794375) (lf 891802896575283236) (lf 15503794375) (lf 15503794375)) (node (lf 131957302050988) (lf 17181802604) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 10134659219) (lf 116557896908816) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 1425454) (lf 3691421747) (lf 3691421747)) (node (lf 14832804037) (lf 107761266884616) (lf 14832804037) (lf 14832804037)) (node (lf 134705476960436) (lf 891820483728162884) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7895918115861830975622) (lf 139648178307096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 116561118134336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 7305649320498383061004) (lf 6241820701) (lf 6241820701)) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 819750800968704134) (lf 109961766567966) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8523341879) (lf 1130494775867523092) (lf 8523341879) (lf 8523341879)) (node (lf 15638257831) (lf 101166076067876) (lf 15638257831) (lf 15638257831))) (node (node (lf 6346382602072256233604) (lf 3539327) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 98967589650476) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874249) (lf 1130538757541249062) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735727) (lf 9002839860469435924516) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980840614172431630340) (lf 7379400274593406222360) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 105565196386356) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967038151) (lf 7305658325498614562824) (lf 14967038151) (lf 14967038151)) (node (lf 1144050111280365750) (lf 1098987168514834502) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 101715094462601) (lf 95667980976156) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 139651399532616) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321375) (lf 17181032462) (lf 15101321375) (lf 15101321375)) (lf 3277077))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766245) (lf 94569274638376) (lf 11342766245) (lf 11342766245)) (node (lf 1441187619047702584) (lf 1130531059885998102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282160193960214593576) (lf 107764488110136) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 87420906365067) (lf 6715326490739862650896) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971431) (lf 123156845821996) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040681671) (lf 1130538759554515012) (lf 16040681671) (lf 16040681671)) (node (lf 132507192107241) (lf 1153049058962374692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822122132367603810436) (lf 9371702677753190219800) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 9372026952319524274228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295834777) (lf 1153030365385375752) (lf 14295834777) (lf 14295834777)) (lf 14093884494345342271550)) (node (node (lf 10478164998020038606860) (lf 9371810766343270563868) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516157) (lf 123159664394326) (lf 516157) (lf 516157)) (node (lf 843877) (lf 127553281785876) (lf 843877) (lf 843877)) (lf 3473695))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 990895282651873420) (lf 116558702215196) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 417835) (lf 137997836312584) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 7305649324896429572116) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342766217) (lf 7822203205952626606120) (lf 11342766217) (lf 11342766217)) (node (lf 12953575609) (lf 11007123492) (lf 12953575609) (lf 12953575609)) (node (lf 132506789159081) (lf 130854232637496) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10671497359) (lf 7084306408210998558736) (lf 10671497359) (lf 10671497359)) (node (lf 11745468585) (lf 116559775957036) (lf 11745468585) (lf 11745468585)) (node (lf 130856783528134) (lf 1130537660177088582) (lf 130856783528134) (lf 130856783528134)) (node (lf 141303419347177) (lf 8560118003799113007142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 105565330604086) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159665246360) (lf 140746615816200) (lf 123159665246360) (lf 123159665246360)) (lf 9445881521099733975230))) (node (node (node (lf 2483134469) (lf 3195187) (lf 2483134469) (lf 2483134469)) (node (lf 10773348927599370633253) (lf 7822176178857304195102) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 2056347) (lf 1130534357481406472) (lf 2056347) (lf 2056347)) (node (lf 7852564517) (lf 101165136543766) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154485291) (lf 100066832859176) (lf 3154485291) (lf 3154485291)) (node (lf 116561655931012) (lf 16846274670) (lf 116561655931012) (lf 116561655931012)) (node (lf 7584194667) (lf 15570108496) (lf 7584194667) (lf 7584194667))) (node (node (lf 1225023080250851340) (lf 100065222246416) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12953395345) (lf 7822284274044454305838) (lf 12953395345) (lf 12953395345)) (node (lf 14295916691) (lf 81372987424776) (lf 14295916691) (lf 14295916691)) (node (lf 7852679221) (lf 1153030368606601272) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615582834823) (lf 105563317338136) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 108861046964236) (lf 1728715) (lf 1728715)) (lf 3219847))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 8855247890182446678046) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058221) (lf 16845488142) (lf 12685058221) (lf 12685058221)) (node (lf 7047274567) (lf 7305658333195195957270) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 3391869) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532865973856059404) (lf 8855392010868080934952) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1035945575462789254) (lf 1130534359360454692) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 69826572574767) (lf 17181884534) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161436819) (lf 116557896908816) (lf 14161436819) (lf 14161436819)) (node (lf 12282388627) (lf 117659421818926) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 130851011411976) (lf 16443416725) (lf 16443416725)) (node (lf 69826975031351) (lf 1098986069003206724) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 9371657643955939688476) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 131954281152576) (lf 31339772813337) (lf 31339772813337)) (node (lf 123160135106716) (lf 828739302619283468) (lf 123160135106716) (lf 123160135106716)) (lf 3195149))) (node (node (node (lf 11208351879) (lf 3342667) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 139648580960286) (lf 1384489) (lf 1384489)) (node (lf 12953575599) (lf 1130533258775068692) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 129753378816036) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523460) (lf 7084234350616960499728) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11142112669538808283150) (lf 7896026213243641315372) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13490512009) (lf 138001057972280) (lf 13490512009) (lf 13490512009)) (node (lf 140203773452463) (lf 9002893903664964468772) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283283) (lf 86871619387416) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 7822320306140008218676) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 7231952413996934955016) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089211) (lf 1153055658313941062) (lf 2089211) (lf 2089211))) (node (node (lf 12416393365) (lf 98966515908636) (lf 12416393365) (lf 12416393365)) (node (lf 101717107875993) (lf 1753174) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826975) (lf 9002749776382260445198) (lf 1826975) (lf 1826975)) (lf 3424537)))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 139648446742556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 1130484879457419272) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 8560117993903508357140) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454791) (lf 3260771) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402121) (lf 7084360464600666636328) (lf 128104447402121) (lf 128104447402121)) (node (lf 17248559289) (lf 12349300792) (lf 17248559289) (lf 17248559289)) (node (lf 1049465172316979368) (lf 108864805060676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745222795) (lf 94567664025616) (lf 11745222795) (lf 11745222795)) (node (lf 12953444521) (lf 131952938975276) (lf 12953444521) (lf 12953444521)) (node (lf 130856783495310) (lf 138004682096720) (lf 130856783495310) (lf 130856783495310)) (node (lf 1153054011731837160) (lf 891803991053746214) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 30238650327059) (lf 95667712540696) (lf 30238650327059) (lf 30238650327059)) (node (lf 93694038668630720082395158) (lf 9371846809433940754486) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778323) (lf 1153049057083326472) (lf 778323) (lf 778323)) (lf 141304358904001))) (node (node (node (lf 4630814725) (lf 3424567) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 9371702681051725103134) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575917) (lf 1130481581190922252) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 129752439291926) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793767399556) (lf 3482023) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745468587) (lf 7896071247040891846696) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 16510050422) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 16509747280) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956877) (lf 105562780467216) (lf 9731956877) (lf 9731956877)) (node (lf 864786797510852752) (lf 9371810776238875213870) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 1089988771796639890) (lf 7305586267904576503816) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 134706483601589) (lf 1107986671322398776) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532435) (lf 131951596797976) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418983) (lf 9371846814931498893376) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 130851279847436) (lf 1663131) (lf 1663131)) (lf 3326211))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (node (lf 10847144907794660253702) (lf 100066161770526) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1564735) (lf 1130512367651176462) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 882787995705966614) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720907) (lf 3506557) (lf 86321394720907) (lf 86321394720907)) (node (lf 15906218155) (lf 9371954888128416448552) (lf 15906218155) (lf 15906218155)) (node (lf 40136939708425) (lf 1130511269750145062) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332567834670) (lf 8560036937906308562980) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46731190509587) (lf 9371954874934276915216) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339638579237) (lf 139649654702126) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003799) (lf 6125057697579801018376) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 9076843027138708570180) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31337759285257) (lf 7822176177757792567324) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 131954818023496) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338079) (lf 82472901722126) (lf 6510338079) (lf 6510338079)) (lf 3244303))) (node (node (node (lf 13356032135) (lf 3424597) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 9371909846634584522782) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292319) (lf 10403102742) (lf 12819292319) (lf 12819292319)) (node (lf 62129454227497) (lf 17181212708) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 25839664226311) (lf 9371630615761105649680) (lf 25839664226311) (lf 25839664226311)) (node (lf 11745452175) (lf 105564659515436) (lf 11745452175) (lf 11745452175)) (node (lf 128106595131529) (lf 1130537659237564472) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946281) (lf 8781541981979301953572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190661) (lf 6715371531134182948888) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 131953475846196) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150857) (lf 1153022668803866632) (lf 14430150857) (lf 14430150857)) (node (lf 208914457788476) (lf 1099008059235991632) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 253979) (lf 100066027552796) (lf 253979) (lf 253979)) (node (lf 106115288604825) (lf 1966192) (lf 106115288604825) (lf 106115288604825)) (node (lf 193520556818524) (lf 9076897040647423164430) (lf 193520556818524) (lf 193520556818524)) (lf 3391773)))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 105014031999119) (lf 117658213859356) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564843) (lf 1130493675550572552) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 1153030366190682132) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325701) (lf 3309929) (lf 92919001325701) (lf 92919001325701)) (node (lf 101716168319113) (lf 8264952085320225423400) (lf 101716168319113) (lf 101716168319113)) (node (lf 1459221259681832964) (lf 16845946950) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 7449960491) (lf 130855037943876) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745353871) (lf 95667175669776) (lf 11745353871) (lf 11745353871)) (node (lf 16174817455) (lf 98967723868206) (lf 16174817455) (lf 16174817455)) (node (lf 62127843385361) (lf 140754334580840) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 140748629082150) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546404981246148614) (lf 7379508360984463310872) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 131953610063926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 78074720927756) (lf 1810643) (lf 1810643)) (lf 141304291786944))) (node (node (node (lf 13221568645) (lf 3277113) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 9371720695450234617886) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074909) (lf 738675560435449868) (lf 4094074909) (lf 4094074909)) (node (lf 15906676901) (lf 6125057705276382412822) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3211639) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 7896107275837910876200) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504451858438) (lf 1130494776941264932) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 131957302051044) (lf 17181769832) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1204243) (lf 9371810759746200797200) (lf 1204243) (lf 1204243)) (node (lf 1080969475363504272) (lf 116559910174766) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 14295916741) (lf 90169080578056) (lf 14295916741) (lf 14295916741)) (node (lf 134706416484532) (lf 1153049060304551992) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 118209782210711) (lf 117657945423896) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 1572928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794717) (lf 6125057699778824273932) (lf 794717) (lf 794717)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 3293509) (lf 2617434119) (lf 2617434119)) (node (lf 100616656707719) (lf 8855301933377975222302) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523358271) (lf 10403086356) (lf 8523358271) (lf 8523358271)) (node (lf 16040927463) (lf 140747555340310) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 3408255) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218149) (lf 95669054717996) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874309) (lf 1130533259983028262) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194347) (lf 7305739405685070168100) (lf 16175194347) (lf 16175194347))) (node (node (lf 46731190509573) (lf 6641530511643681980440) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987297813) (lf 100067638165556) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 9002749773083725561864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310192311) (lf 9003083072441500418116) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1261038683667202056) (lf 7822194192156302082076) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 94298575369917379513745432) (lf 123158724870216) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 15101321431) (lf 9530114062) (lf 15101321431) (lf 15101321431)) (lf 3490065))) (node (node (node (lf 40133315338247) (lf 3359067) (lf 40133315338247) (lf 40133315338247)) (node (lf 57728185999397) (lf 9372026940224896368670) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325151) (lf 1130511268676403222) (lf 17114325151) (lf 17114325151)) (node (lf 108807456308923179341512744) (lf 129753513033766) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961376916589078724614) (lf 7379400270195359711248) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040452263) (lf 9371810775139363586092) (lf 16040452263) (lf 16040452263)) (node (lf 181426532737034) (lf 1130531062973005892) (lf 181426532737034) (lf 181426532737034)) (node (lf 1657386792662171752) (lf 8781695104366632828964) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117110136348821) (lf 8264898033328603856920) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 117659824472116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430052505) (lf 1153029265873731592) (lf 14430052505) (lf 14430052505)) (node (lf 1720444884563640382) (lf 9076897093423981297774) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269899) (lf 105563585773596) (lf 1269899) (lf 1269899)) (node (lf 833265998702641304) (lf 123159530176596) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17248821471) (lf 107762072190996) (lf 17248821471) (lf 17248821471)) (lf 3359007)))) (node (node (node (node (lf 1409359877) (lf 3391789) (lf 1409359877) (lf 1409359877)) (node (lf 999903581552459918) (lf 6420223629252828135454) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466523) (lf 1130512367248523272) (lf 1466523) (lf 1466523)) (node (lf 7852630117) (lf 9003056024455457079316) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187435657) (lf 3309933) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637881001) (lf 7084369471799921393704) (lf 15637881001) (lf 15637881001)) (node (lf 117111478853765) (lf 16846225512) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943787) (lf 127556637229126) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 98965710602256) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174653609) (lf 7896026214343152943150) (lf 16174653609) (lf 16174653609)) (node (lf 5839167571) (lf 1130538762373087342) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 882806687403638840) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879251) (lf 7379517368183718068248) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669491) (lf 116560447045686) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827027) (lf 90169349013516) (lf 1827027) (lf 1827027)) (lf 141303352131776))) (node (node (node (lf 11074183301) (lf 3522875) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284316102788) (lf 95668115193886) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 499741) (lf 137998105182220) (lf 499741) (lf 499741)) (node (lf 9003074085041038983332) (lf 8560027923010472411158) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 116559507521576) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512007) (lf 1130512369127571492) (lf 13490512007) (lf 13490512007)) (node (lf 130307833233580) (lf 135255903092846) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12013707411) (lf 117657408552976) (lf 12013707411) (lf 12013707411)) (node (lf 11289920813158069854226) (lf 139649654702126) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16443482325) (lf 108860778528776) (lf 16443482325) (lf 16443482325)) (node (lf 2023543) (lf 9002902928456405270596) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900690) (lf 6346391615862070296604) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 9371900858127027437632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761885) (lf 8560027917512914272268) (lf 761885) (lf 761885)) (lf 3211529))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531660455) (lf 116558836432926) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4228243487) (lf 1130504671472320532) (lf 4228243487) (lf 4228243487)) (node (lf 16577847527) (lf 107763145932836) (lf 16577847527) (lf 16577847527))) (node (node (lf 702640716170477700) (lf 5829855753602429288464) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8707709974640019669132) (lf 9371756731943835041836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512069) (lf 140754334040102) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 1153022670682914852) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321931657363) (lf 7895909108658213191704) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740181) (lf 8265006135112823734324) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967038103) (lf 747672310303211528) (lf 14967038103) (lf 14967038103)) (node (lf 1144050111280234678) (lf 1107994367903793222) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10268893321) (lf 95667980976156) (lf 10268893321) (lf 10268893321)) (node (lf 101717107974313) (lf 117661971955796) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827031) (lf 6125057700878335901710) (lf 1827031) (lf 1827031)) (lf 3162391))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 6641611585233067819048) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047702584) (lf 1130533258909286422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132506789404873) (lf 108863999754296) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956875) (lf 7084261372214724771856) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 131952938975276) (lf 131403384971407) (lf 131403384971407)) (node (lf 13624729743) (lf 138001997496390) (lf 13624729743) (lf 13624729743)) (node (lf 16175194349) (lf 9003074047650059616292) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822230220957885309074) (lf 6420241640352802766872) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101141145) (lf 1044909887320621064) (lf 15101141145) (lf 15101141145)) (lf 141304358953199)) (node (node (lf 121506572181645) (lf 109961632350236) (lf 121506572181645) (lf 121506572181645)) (node (lf 499763) (lf 131955757547606) (lf 499763) (lf 499763)) (node (lf 876645) (lf 134150351650836) (lf 876645) (lf 876645)) (lf 3490079))))) (node (node (node (node (node (lf 155659) (lf 3260709) (lf 155659) (lf 155659)) (node (lf 8117414155484147122316) (lf 117658213859356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11584834534455200006170) (lf 138004682096667) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925349) (lf 8560027921910960783380) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869320014209030) (lf 3162467) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15637749927) (lf 95668786282536) (lf 15637749927) (lf 15637749927)) (node (lf 17248559295) (lf 16845668388) (lf 17248559295) (lf 17248559295)) (node (lf 1080992019110461640) (lf 134152767569976) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745239183) (lf 7379454313390888255504) (lf 11745239183) (lf 11745239183)) (node (lf 12953444525) (lf 9371900847131911159852) (lf 12953444525) (lf 12953444525)) (node (lf 122059348295822) (lf 1130538759688732742) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175177961) (lf 1153022670817132582) (lf 16175177961) (lf 16175177961))) (node (node (lf 30238650343447) (lf 7084333434206809341976) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258023) (lf 9371810780636921724982) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159531028632) (lf 8707908112678497615880) (lf 123159531028632) (lf 123159531028632)) (lf 9445881521099197104318))) (node (node (node (lf 4630618117) (lf 3277107) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923201055662084) (lf 7895963155152276619294) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 9224227824150015983770) (lf 1130537656016338952) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6778560549) (lf 108861718052886) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454313395251101828) (lf 3342703) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7181017131) (lf 9371765736944066543656) (lf 7181017131) (lf 7181017131)) (node (lf 125357748953220) (lf 16375832692) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129722712109) (lf 15838576720) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1225023080250851336) (lf 7822239221555506102288) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16174817449) (lf 7896071250339426730030) (lf 16174817449) (lf 16174817449)) (node (lf 16309215443) (lf 82472499068936) (lf 16309215443) (lf 16309215443)) (node (lf 7852564533) (lf 1044936275599687736) (lf 7852564533) (lf 7852564533))) (node (node (lf 118207768879239) (lf 9371810764144247308312) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669479) (lf 139650191573046) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 9395896332) (lf 2056403) (lf 2056403)) (lf 3227907))) (node (node (node (lf 1006706695) (lf 3473729) (lf 1006706695) (lf 1006706695)) (node (lf 30239724199943) (lf 98966650126366) (lf 30239724199943) (lf 30239724199943)) (node (lf 12685058205) (lf 1130494775464869902) (lf 12685058205) (lf 12685058205)) (node (lf 7047274535) (lf 1153012774138593302) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888517) (lf 3416479) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532865973856010252) (lf 116559507521576) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1646665) (lf 1130537657895387172) (lf 1646665) (lf 1646665)) (node (lf 69826438324271) (lf 6789149506826970382372) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7748434236364146507923) (lf 9371900831738748370960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 123156980039726) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 134149546344456) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086116386258998) (lf 1107993268392165444) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 13745439023113) (lf 6641584557038233780252) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558569) (lf 9372026958916594040896) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 9002839847275296391180) (lf 1826911) (lf 1826911)) (lf 3244301))) (node (node (node (lf 13355835527) (lf 3178833) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174565) (lf 8855392005370522796062) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575583) (lf 1130534358286712852) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 130852890460196) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 83572547584016) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852390) (lf 8264961094718503436332) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595147913) (lf 1130531062167699512) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718383) (lf 9076680879959936892964) (lf 17114718383) (lf 17114718383))) (node (node (lf 86321931657349) (lf 9371657641756916432920) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 109963242962996) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 828737103596027912) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 1153056757825585222) (lf 2056435) (lf 2056435))) (node (node (lf 12416393353) (lf 8855247889082935050268) (lf 12416393353) (lf 12416393353)) (node (lf 106115288703145) (lf 139652339056726) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114587295) (lf 828740402130911246) (lf 17114587295) (lf 17114587295)) (lf 3473689)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 7896161312436369653788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548443) (lf 1130485978969063432) (lf 1548443) (lf 1548443)) (node (lf 1990891) (lf 7305793440084505690132) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 3178857) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416524453) (lf 7379508369780556333096) (lf 12416524453) (lf 12416524453)) (node (lf 1153027620231151800) (lf 16845832248) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1080992019110232232) (lf 13153992772) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 96217938911367) (lf 7822194185559232315408) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745435793) (lf 139649520484396) (lf 11745435793) (lf 11745435793)) (node (lf 1071978770662473870) (lf 138005084799056) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1990771) (lf 1153030367398641702) (lf 1990771) (lf 1990771))) (node (node (lf 47832447049751) (lf 9371729699350954491928) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 116560447045686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778267) (lf 9003074032256896827400) (lf 778267) (lf 778267)) (lf 141304358772929))) (node (node (node (lf 9463472261) (lf 3506487) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 94568603549726) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575901) (lf 1130484879725854732) (lf 4362575901) (lf 4362575901)) (node (lf 15638241445) (lf 134150485868566) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 8265006128515753967656) (lf 11611234443) (lf 11611234443)) (node (lf 1468229559387750471) (lf 16846340214) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 13429734148749317144620) (lf 2097232) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956873) (lf 7896071233846752313360) (lf 9731956873) (lf 9731956873)) (node (lf 1080969475363537064) (lf 109962840309806) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 1744981) (lf 675614716265152520) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 140749837041720) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782145171) (lf 1245208) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 116561118134336) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956932425629850) (lf 134149814779916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935))) (node (node (node (lf 1543626759) (lf 3178821) (lf 1543626759) (lf 1543626759)) (node (lf 10847144912192706764806) (lf 100066161770526) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4362592311) (lf 137998239399950) (lf 4362592311) (lf 4362592311)) (node (lf 7986798663) (lf 1153029266813255702) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743115) (lf 3539325) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 131952670539816) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 1130512369261789222) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503521126143666995246) (lf 9002758795676143108132) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 29139004497941) (lf 131951059927056) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 7084369478396991160372) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 6789140484234552836104) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310421687) (lf 1153049061109858372) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261021641035644936) (lf 92369446043676) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35737953542169) (lf 1638472) (lf 35737953542169) (lf 35737953542169)) (node (lf 8523604055) (lf 6051207674188580175886) (lf 8523604055) (lf 8523604055)) (lf 3408145))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 123155906297886) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114325175) (lf 16845553686) (lf 17114325175) (lf 17114325175)) (node (lf 62129453998121) (lf 101166210285606) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603766799) (lf 6198808649475800924176) (lf 25840603766799) (lf 25840603766799)) (node (lf 16040452267) (lf 7822284272944942678060) (lf 16040452267) (lf 16040452267)) (node (lf 15638012041) (lf 1130538758749208632) (lf 15638012041) (lf 15638012041)) (node (lf 62129856946257) (lf 9002902910864219226148) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136316053) (lf 7084306412609045069848) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460757) (lf 1474612) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150809) (lf 882780299124572168) (lf 14430150809) (lf 14430150809)) (node (lf 1711431637323710524) (lf 140753998102608) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1286299) (lf 7822239228152575868956) (lf 1286299) (lf 1286299)) (node (lf 7084382990303170461848) (lf 139654083887216) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1585320401457348688) (lf 8559964871516177481748) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925)))) (node (node (node (node (lf 80273610948740) (lf 3326247) (lf 80273610948740) (lf 80273610948740)) (node (lf 855771350710796430) (lf 131951865233436) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 1130494775062216712) (lf 1564827) (lf 1564827)) (node (lf 7852597349) (lf 1044916484390387732) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370117) (lf 3342697) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160357) (lf 8855247895680004816936) (lf 128105521160357) (lf 128105521160357)) (node (lf 11953940565910847266820) (lf 1269840) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16040960235) (lf 135253084520516) (lf 16040960235) (lf 16040960235))) (node (node (lf 6420178585566483398790) (lf 7822203192758487072784) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174669969) (lf 7084369475098456277038) (lf 16174669969) (lf 16174669969)) (node (lf 62128917192721) (lf 1130534364192292972) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 9003056034351061729318) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546408279848181766) (lf 98966247473176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730988573316399126) (lf 1490998) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 81373255860236) (lf 1810635) (lf 1810635)) (lf 141304291655872))) (node (node (node (lf 10000375941) (lf 3359035) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 6715398556030482104350) (lf 125906229436549) (lf 125906229436549)) (node (lf 499765) (lf 1130493675819008012) (lf 499765) (lf 499765)) (node (lf 16443547845) (lf 6789140491931134230550) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981860438154) (lf 8855337967672552390696) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1468229559387742214) (lf 1130504672546062372) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1080994218402152620) (lf 134156257230956) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1543675923) (lf 109960827043856) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475229286544) (lf 117659421818926) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 16443416787) (lf 91268592222216) (lf 16443416787) (lf 16443416787)) (node (lf 1103514964915290292) (lf 9003083065844430651448) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145159) (lf 123155503644696) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 139650862661696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 6789140486433576091660) (lf 6510321693) (lf 6510321693)) (lf 3514795))) (node (node (node (lf 4764917767) (lf 3342661) (lf 4764917767) (lf 4764917767)) (node (lf 100617059360903) (lf 105563719991326) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 16845537300) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 1153049058022850582) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 3441023) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992653) (lf 7379508371979579588652) (lf 12684992653) (lf 12684992653)) (node (lf 44535120437257) (lf 1130534359494672422) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194343) (lf 8560118002699601379364) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 6715317487938654404632) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 9371765743541136310324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134471) (lf 1153011673687425032) (lf 14430134471) (lf 14430134471)) (node (lf 135805189939383) (lf 1044943972181082182) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84122774184073) (lf 94568469331996) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511025036863824265240) (lf 131954818023496) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843423) (lf 127552879132686) (lf 1843423) (lf 1843423)) (lf 3522833))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 139648580960286) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 1130512368188047382) (lf 1581121) (lf 1581121)) (node (lf 13282128667113555558440) (lf 135251071254566) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9961448974183116652550) (lf 85771570872336) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16040452239) (lf 9371846803936382615596) (lf 16040452239) (lf 16040452239)) (node (lf 1925323) (lf 1130533261996294212) (lf 1925323) (lf 1925323)) (node (lf 1657386792662171728) (lf 9003056033251550101540) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 117110136283269) (lf 8855193843688383250456) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 123157382692916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239497) (lf 891787498379329544) (lf 15101239497) (lf 15101239497)) (lf 1720444884563509310)) (node (node (lf 1286173) (lf 7822284264148849655836) (lf 1286173) (lf 1286173)) (node (lf 864792845495894168) (lf 131955623329876) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 17248821469) (lf 108861583835156) (lf 17248821469) (lf 17248821469)) (lf 3408159)))) (node (node (node (node (lf 2483101701) (lf 3457325) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 7084306415907579953182) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 137997836746760) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 1153049057888632852) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261177481) (lf 3162479) (lf 110512261177481) (lf 110512261177481)) (node (lf 15637749897) (lf 7379517376979811090472) (lf 15637749897) (lf 15637749897)) (node (lf 125907571875973) (lf 15838961772) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772246187) (lf 134153707094086) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898505) (lf 9371756716550672252944) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953428113) (lf 100067235512366) (lf 12953428113) (lf 12953428113)) (node (lf 7718232147) (lf 1130538762775740532) (lf 7718232147) (lf 7718232147)) (node (lf 9224480056519836713138) (lf 8560172056890246201400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301511) (lf 8264961083723387158552) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 117659958689846) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827019) (lf 91268860657676) (lf 1827019) (lf 1827019)) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682362613892) (lf 9371729702649489375262) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12953559221) (lf 1130531059214909452) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 8781388851895389683734) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 11068316684945203691532) (lf 131952670539816) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503909063) (lf 1044925283906158628) (lf 15503909063) (lf 15503909063)) (node (lf 131957302001836) (lf 17181818990) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 14161191059) (lf 131951059927056) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 7896161322331974303790) (lf 12282405043) (lf 12282405043)) (node (lf 14832803989) (lf 9127460872) (lf 14832803989) (lf 14832803989)) (node (lf 69826975260759) (lf 1153030369411907652) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7896026202252887867526) (lf 6715326497336932417564) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 8707601870102859120652) (lf 15101305045) (lf 15101305045)) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 1035923583082487942) (lf 117658348077086) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8523341871) (lf 1130512368053829652) (lf 8523341871) (lf 8523341871)) (node (lf 16040911047) (lf 108862657576996) (lf 16040911047) (lf 16040911047))) (node (node (lf 774698310208405636) (lf 6420151563962208682000) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 7379517379178834346028) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 1130511270958104632) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718443) (lf 7305793448880598712356) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516071190675) (lf 85772107743256) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025331) (lf 8855301945472603127860) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577650887) (lf 8560036922513145774088) (lf 16577650887) (lf 16577650887)) (node (lf 1112522164304265398) (lf 140750776565830) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416393367) (lf 9371729701549977747484) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974297) (lf 131955623329876) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114587351) (lf 6789140487533087719438) (lf 17114587351) (lf 17114587351)) (lf 3211543))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 7084333443002902364200) (lf 92919941079177) (lf 92919941079177)) (node (lf 175926223028284) (lf 1130534358420930582) (lf 175926223028284) (lf 175926223028284)) (node (lf 132506789388489) (lf 12348686392) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365063) (lf 86871082516496) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458746023) (lf 1409068) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681615) (lf 1130531063107223622) (lf 16040681615) (lf 16040681615)) (node (lf 141303419363561) (lf 1153051257985663012) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822230218758660702340) (lf 6641602569237720039448) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 7379562420672666271798) (lf 1499191) (lf 1499191)) (node (lf 123159665344712) (lf 1062924286098538504) (lf 123159665344712) (lf 123159665344712)) (lf 141304358953151)) (node (node (lf 846763051944411276) (lf 7822320292945868685340) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499755) (lf 139652339056726) (lf 499755) (lf 499755)) (node (lf 942183) (lf 135249863294996) (lf 942183) (lf 942183)) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p32951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efa862c1dd00ba02a2861c6630777018426243b98772104c1dd50c1805e04ac83650bf8c561a3285ec73106861afa85dc38304de093c82286788f9b22dc3e650b98c1a42de2b084c4a16b003c00581b8a167002c0dd50b18c1a0bcc032825ea15f191c02a824ea15b04dc0e48381049e065440987e1914a1f82855c2a106fb13bc055437986fa102c1bc4fcf80da3f3a854c5d70bf1429e2f186d90f013f662398fd8838300bc051801101bd06f60e08013037942961e69098a147428c8528e6304e63a02852c27704f2396a851cd411a7209d469a50a19d8639b41aa8e00a13f00e411c509d88a6173480b509b87a20f0c1e6899aa13326641e98b608e7704ec0bc47358e52284235fc73b0c121cd235dc6bf0c0e1aea84bc8cb103f22b440f50958a1a141405d8116a127191433b50918c760902847c6970dd1423605980daa1171c54399421d881e10242ed821ca113042c00b508787460e74213508588da11c4131508388d60eca840c13b037541fe302907d8c0e1ba283dc5a10a0d41e641f8896a0ef1e844475075804a0af41135073827605fa838c0b3022d41be2ee85aea0db02cc06f50658eca1e5a3b0c71b06911d763ae860d0ec13ef60f88fbd0b5d058e0b19064a0d7199413150698b26165c282421b8bca086a41ec407109a20f21c8c39111ae20b645e882ca0cf19743be875aa0cb170c2404fdb88e23f6a102c1ef0409418e05980dca0c3148c38f505f855e005a82ec77d0dd141060269040a0b70e0c12748598f761e863d088590965416632984b2a0af016425a48af914a22ba82ac33f084d414e1bd83f8a0a30774809504f86f607940bd504d849e3e743dd504b8286156429650498512198402f825e9007200c823c8c10f7941167ce888ea08740ac43350418966020c81fc859117e1eea81ec4db099e307281dcced069e31a2436c8bd10d940e62759037806a12a281ac6110ece1c642d750338bd21e72818c6550d1140be0048801117e1e7a7e4cfc9045540b62bb879c918b114423d47b1918a1ec443e85eca05722fc42c48e980ba029246ec8e911c6063c46e50278ece409a814c61909aa1252813c7170b5d20c61a7861b005208a2406c3d7101a22fc4185025855a02e408b5023827605ea072c5e708ea1e1a070c0e1001a03927d1c46d1f45405e80b85eca0431d942ef87550f09407e0f68459030e083a80ec4511ffd406e21885b50b9240662f7901788fe4056440888310910a560f8821a830711a43c3417d82fa003c0c140ad806618e41b48295047d02ae056800b0155404e02e80aa8f4b00fc25247a380121e943d150118bde403e3bc900d91a221ea3f2c8bd0fc93f7e23987889f8f18b4251428b874a0a2c1304073809a04840398e9a80eb186c1134073824201247148121009a011c0398dd51fbe3aa2039c12100e601d40258047008a00046ea8e7105e6199c8038fd704be3a941d2827b0c8239fc730861b1f8e19dc74788910f4a200c114834b069e0d446fc8eab0a8e18dc39d500b8abe1312804c65b04c1401e32d828704bd0be605c82f9022d40161a38426a0070cfc1da5001807e05fa7ffc43108fd20ce7f888329ffb3df450547898eca1e2241ac8a510693fee02080169ff318cc2514ff79fea19da3ecc8c10fb1227e45f889e9feb3fc44484ff38c760104253485590f221527f8c8c110053fbe38a875e9fdb0d2c1f94feb878225aa405c13d084d1ebe3d7880a817b07d405e4fe985e20bac21347ff9f16125a3dcc7ff0bde1ee44424fe3802a070a3facfe30fe93f9e3b282630cc219943c44fe58cca09827c2c5c11f093f8e469887a9fc305cc0b180168407170c1014fdf8a063a6a7eec8730bdd3f6e2f281f1022a08727ecc7650bc61b9c3c34fd78cce098a7eac78d17d91f1e45b87c69f8f19047e34fcb83de3f2a3edc8a50fb5226e45b889a9fa71c543984fd1918221427e7c66704c121be469886e9f9b1fb443e481d918e2072439cf9310f921c644188728f671ecc438482f90e6220c4174fcb888608127e4c85510f220223c1c7650f053f1e0008619092a19dc7c5c8511182224244cc6031f1622627e2c829117a2322348c6570d0d1a3e34786050d211fce3f988cc915719743ad47b58f6a22aa7dbc4391f6d3f0e46888c29f83106c1814fa7889e3e9a7dfc8430fdb231c3f647d59f5e11ea3dbc7b70fa93ef60a1821a9f7714742aa4fb98d560b127dbc5bd0d561db27dac33f1f670ab422284269f6307ac2de81f89f5f3e4c4214fad888e3eae0b484809f530814100844702fd2c66228844f16313e9e19d83909f4b16f43b54fa383e2068410d4fa18c6e12a27cfc8011f3b22fc4064f9b91b611ec425c7b91095221e3d088870c05208e45688229043234c4104f998276005a7cbc1f104393e5611782a28def1bdc3b688a91f27231c4624f9183da114c23f82111f1f21047c6c8d30fe91ff646c88830ff9234646988d09f1722fc4434f8988fe3e1e46888d310813e1622482049f0711447c0c42f03d611fc062884903f61fce3db87f29eff07ac06281fb024a1f3e3f688c70f9d3df657f80c51281080e0f7816b0405120e307860b03e2086c0d181a10ebd12060f7820287f7120c1fd84809ef707ac2db842f03f117ce0f685cd08a6083a2f8c5f30b1217c27bcc3c9089e12027bbc4f70a09) (ReplayFast.packedGroup 6 0xefc02e829f050a0ca41878dd11cc6396483384cf09aa04ec72f8e5d1be2131481c865f06f239a473383530de20b8c589518b8e060cba8c4c0cd002d45ee23691618bb63e5a8adc5c1088e0812895c5c10401446e284911185ea4426330825ea1e716fc85450c98bca11d47cb50bb8fb60022852c0510de2231a833c1bb037e11b4826c5e51f2d411e33384c4a05b19642624fb981e21e8a7d4c65d20cd3e9e2db85ec9eff18c481648d38506456a368c0510da1231e32390ba9183134c86448bf84da413245ec1ef1f5122e621c8f7e916f191c8b048ad8c9643ca406c04b1019229621d8fb8911b01948c5488b805e4622441c05b22f5220632a90468a1b012c286487980aa446a43bc629221121d602c911090d70164895486588ee42920fcc1eb03f1082e0f6820a842307b410841fb83d607ea426c3c11f4d084e0f68212841f07b4107420d83da08323ebc84d0fad20fe44188808fd3220c3f447ad907e1eb23e0c83f0f811eae43c87aa90bf21e442f47c990f21f223e9c8ad0fa520a645e8828904f231c4134819918e20622c8c8d30b2120ae469882a8f5322943d44863914a22e2412c8b7104920ee45b886a867b230419e47c591821f123cfc8bf0f3d180e44686029073222c301459190ea1642413c8770b2113d643284f4904b218c27a44079076101a40cc839080d0cf6412833c8f53209c19e42ab90320aaa004c7a900111e9e3d380088f3f1e7c00447ab8f5600223d6c7ad00111ade31886b6a23b07bc88e510d80a6443285cc06b217142ae0f390aaa1ef016487b50618ece418283ac62120e9429e3b290a6a0b3016482c483184ea20c20c1c76503050be603282f89f0b07bc7c2414783e6051a38fc7670e3d1e063b287808f0b1d943c247878eca1e1a0ffc1ef03fd08060f78200840f07bc10346a18ed21a8210cc1f10431087e0f8821e842f07c410b4fa5887a3e921d8c069076144fe2f1913e9143198c450428b80d20a2a889c06522254086237902081cb1d940724fd780da3f5a8c8c41b082a0ed28c7c3f5087e0fda809c285025e404a8c6c199002d462e142812f014d462614d91878262028a8c2c0fb002d460e0ed829b202546063238fe5049d45fe02f828505e6097a8bec5970a1545ee14d812f014545e60978116a2ef04bc87651758c863f94866517389ca157c861516f8b26165c28350498c660d927dac3351f660cda17fc46b1f690bee144805f2092198417d82ff22dd45c61a5817e902f20fc40b514f84de453a8b7c26122db0e64213516b822e0cb48388335017245a638482dca29b19748a65167a08a19d28b2c03509d643128b1c64520ed42be13790aea2c309bc0448fe5a08a19da1d8c3b11fc9435e86b8674a2bf16942b4515d8cca09728adc26104be0e647f451438506450a8accfbf08f1455e81385af028614b28aac13f0b5d454e171824ca2a3185c33b514f8c8e4462879d10d05c643ca42cc64510b145363be8758a297046c041514980d20ec483551478c8a12ca2fec5fd0ce945160868016a2870e947e75141816e16ba87ec66521f941e63e090790ce944fe3738fdea273078489c50b780d642da29cc5390b5d44f628085ae914301ac2b384c491131b3c30188a111822222856c0552159411e14f913c914f0a7c82346d18c9a0b8c349824f114e1b42808c5cb202122d632486930e92441445a513d8e021a2a286c1cd06a62032284c5090b3e1432406c26d0706203404448a3916e228a89dc1e3227300c405451378d9e229e40b883f114d43d631690f4a26b022438888b1902e1cac41f88b0a2671e2c898c5d90bf143d62a190f4906f234c41b8406a1ff196487f512f85ae04ca88fd11f221944b62fd84b2a2570e0487b512983c6449e01880a4a1df016487790f6a24b075c05451238062028a890c059011243be8778816a23f03dc3e6885ca23b170c10051018c56195c344485190a2230402c91008fbb22fc3ee511b8bf644661c0824e86cb00ec253435d86ca0d7421350f1809a43c404243a38d261aba1cec39d07460b5a88bc54b0eb9086e10d9070a22b04dc0ca50b78cb2138c85b511385e6401a888c38b219643dc870d0e110bd43fe31690fea21f195c271900aa21b192c259510b81720ada884c2870e0e1a221d7c3ad075e109a883c39b0742109a882c8c11112180a816d02d0e6122ce45f88b2a20718b4346510190b6416282dc04b0113194482d4087810e000404450ff89be1a1a87ec3a704c143ee0108496a1ab435435a50478e021a3a3a5c7ed0fed1d1e82388508bff1d2c2ff8746a1f319441c5824ea1eb00fc87a50f78ca6093a145c65b051543d627484a8a09b072c1c0904d010d419e3be865320ce1d74307854b0dd212d416f90f390be438412650f18f8243be41f886120b143b60f3829b015543ae23a85e7052943a644a8676912f225c40b50af87020d4c40690aea1cf002c31b8541095143962a1817a85af0b5c1658426a1c73f4442d50e190f220523d0c7a1109d437e32e877d20ce437630786e8a1b70b6406f455d8c2a19da2acc55d0ab216ba86cc67721af40ac44746b78d6e43563078730a1a71c54868c6370c21433e2c384b90b0140e631b85412071000e024819500060212866c38b215d225e41f88970ce5432e327854f09694326849804d112a431e04287bf90f2)) (q (ReplayFast.packedGroup 6 0xb3488341359fa2014410481bb037a420409a837f04a203c43d18db51b7200ac6cc4db59626008c70147a18f42398c82c8861102e464c72d80511bca453c71c47a1a0b221743e6886100a201740ee8ddd23521e846de826f1c8236d271bc48d0e060cd26f2c61904de19dc448888f1fa23794589805d03ba37746da4dbd80ba37746de80af01ea08240dd9081026a381c01187ac9c6b1fb47bd4e058c2a1bcc3384de580a23e74815914f20b238ea1cdc39b037d378602a914e9bbf12347364ddd805e461a6dbc61922e917f614f85fc997f06244a445fd9cc617f414d826501ee131c65f8ddd1bbe01541c091810c2e18646f290391bc132fe2fe80f7197e3962660c4b30de2435a65fc4eb197e0a6c76986190c8e09942638677111e40ac82c84e51da932fe0278265098e453c1c0881510be41642728e051dbd17f62fe8dd0915b223c3e5d02b20b117f614d826501ee131c73087cb1c7a38d471b864709ca17f42638e3b20b240ac44790ef23560dfc0288e3d0cf21bac7d48e428f970a6c07b80910142027c04c8265098e36dc71f91bf0f96330465f8eeb1d9a3b5c0299059115a464c87788611dea0dfc1c18817037e06f477c824d002a05040a1865d22991f2e13287cb1d963b240298ee78c8a12cc30c90d88f97099473091930f963b54769905921de40ac1bf888f037e468400a86f321b63b623e5c05104ca1f2c0df837f238e093a3e5c05104ca00540f981410286471c127824d01120dfc3e581bc9dcb179c7cb47cb85c6099477690592056223c33b86170c323b947738ee30f963ba2776c2df197a3bc4776865d2235471e40a8f9d10be223c82c8edf2387186433b51bf89d603da8a6c2df223745bc2f285af01be1a6c18e82d708ea1ba26ddc6150de619d26dbc0f70122028413284c71cc238fc88d84eb1b6a36dc76591c31d9136d66dd8db51b72416430c902b111e424a6dbc0af00a2464c7208edf004e36da88dceeb1d9a36f4720c051015e047482c90ef10ba0dfc3e681bd041203d271fc4e501ed381630c91809b6f2c4c4278f9d0f3e093c09a837f037d03de07b805f1c0a38fa3d0ced71b6e1e847694e3fa08e446a702c28501ed373e0b281469627009c81447cb8e2a4532367c623092d03de07b91b7238d03de07b8dd08cf7150c25440f79cb219ec6e780f70d9e02ac08c8b130262397c4d5804f20b221743e687cb1b9e06245e947cb8f9603d2589cb131c411b3e07b8dcf16260a6c1328e211cbe39647208e5a81ef19ec5898061233e1b3c05580a9023200bc01880f71c411f2e0578d9c81ef013c72c8d9d1cce46fc05782e30f9603da367cdcf00c2467c861829b1c0a39822fece3d1c6a38fc02882e30de209344088f9d1146223c2fe86cea33710241de47a78f4e03da6e7c67b2336373c2c285830b7e47268dc90a8a3370a7c6e751998b3e17e28c9c6470ca63baa6e7ce612326018481684c50c0a39848cc8035094d2f2e32b868c8cf7373c5e5867b1626466c8e3c8a70a11466e017919b026246ee02f8285014d466e0f3919aa32f110c24050a588ce085a734c46d042d39061c090ee9c0b429472d4df1816e03726f1c341028d373e5898bcb00c2467c823902d218619ec73091970262018482390c3005e46ea5e5ce611c0a471a491c6ff0d0d19ee7308b130cf6079c8e391a91246373c73081e31cba46a4284916f0b3a195449b809b217e37c42a48e690a622f2a6e7ce610cf646a458981e7238e248c73091a90a1224dc04d808b1cb6398c559911104de3962491c061218640b482383b91c82373c6ef8de312463772720c3b91c82396c73189231cb1471e8e38e5f099239728e3c061205a46623d3c7cd0f4d1e8601390290c8a1e828e2c28500be44428e1c64500a6009c3d09028a35b20ec4294923870209bc54f809b1245390671e8e371c72390471a861900a222da8cbd1971cb519ee33d862d236e220233dce05162646b40f181e7207214247108e612352071433d809b011644447318df11cb639a48578e588cf70de448d8e5b1be20d4c73446798cf617ec33c51c18bb608628dfc0511be236747108137004602bc3d1519b9cb2396c8df919b21de397a8dfc3811c4146f62a38fa0a35b00d403091aca377029c72c83e51c4239ac1c58b8aa3731c2c34751b780c240b28dac6550a11381670291b3806a46c631684a6a35f179c10f488191021422702ce611c0a01848c94e059cc238148c94cbb997632f42d74e059c0a2c4c861904703ce0ee472d8e5923562a948cdc26f1cc538167308e05095a464a777c5e5043138165898e6105360a148d781c51c763bac8cd8ecb03c640e470290af1ddd46be01a91ad898a181425351ab87020e0c720512da25a12528d4cdd1023a3672589cb13001e01740ee9066a34f3e2c8d047ffa342186401587fea34b3e3410751a389f2142a8d0c6190ce9467e32f84c4a3373b5c2678ed4a333398c26a8e5c96272c4c02e8e5b03b60a6c05450e1a1c243da589d0c5053e2c4c02e8e6103ba02948cc919aa33b18cc253519b80ba0a140988dd120ce397c72c8d9d00a604d409d9059015e37c442d80230f4524e628b8938a333017426288a1208e197c8cbcdd1214b398c72c8e6b214a399a2cec59d0b4a141a589ce6100ba077458980a4a32b13e400b51939cc6133c72f4b1383ba) (ReplayFast.packedGroup 6 0x10b4162528f80ce15a2946c63904810d66202835882d705ac88e526b888e49aa945c06709894a263c592878db64a12938c75524e14a162398786a50717047d652819f0e1dda93fc82105c949f62948146a4f7119419852638ba611843a29262a4f310fc1f4848ea4ef019412d52759142411c1da45338a662322939c6c524dd49c60d483b6a4df11842e98778a4db13e405e526b82d207fa934c635047949662de86ab24b21db2917c149245d437630690dca4cf1c6429652658b8244c2931c18f0ef61ff410951318f1e44c20c1c5e303054986034825aa4bf0914172525d8b8242a292dc443091d496615288c31196208440f87b505ce0b0413586f4a4af228428442c5854a0b1292ac6dd020e142a436c5d50bf114ce4368532a49313e4924425784ae420a359c6b30d621842929c4550eed494621b87290ed515564388554a437112406b81ff02ba059c90d85970116005c82f924f825e02f2925c0d5249549363628778a497033c00b524981fa02f2923c73d030a0ee212ac2550765491623d92439f5e1db2920c5c11f0a120401b80d102ba005a1abc43706ae1daa91fc82d0ff148f612e8fd70dc6142291dc66104b948de2249236a47314940a352378b82486a91ac16906ed48ce1168374a46312fc308522f8e420dda1c7c245071d48b60b78376a42b182490a522b8b821e4485452298bb63e8a90ec47124392ff63a28bfc9f8b053c0fc43579f8a0d5a85ad0b52189489e0ba8480a44b14dc2d752238b82465a910c7450eed487e19d8836a43b040c8b048d98cb60972438c87111b1486e06b8204a4331fb43f152178c621ccc90ac60f0d69484e2a286bea42300f411c520f830a1cf41db520d8b823f2a722c5c10409356e23183e3091d34b63e987fa9a533914696805900ae34a2696ce451ab601546964e458092012c0268e44a41718bc904c033047946de27391b69067474c1a88832a40f07348968803010d07f601b818103de07f42d74f9980c63e62902c6530499098e0328262a407186c00f87bd0f763fc47ce807504520c0421982a5080d01ce0428073010d101e323804b0602093c19d845705d2208c20346cf8a621b3a900c119208138860328e20a3ff18bc2fe51fd8f7e22548fdc6470ced47e60e5838107a9206e41b881b05893ee601c823c83231eec3ee8f9d0f7a0e0409b82491f7206428fbc8510929477e31d91dea3b300f48ec44978c4e125a8fac5e11f2d47ce005823e9dd318ec0208ee8a3e300f431c8371047d47be01d84a48cf7137433d51ed8c2e47ae00e81cd118147a631d80410955479e15b84268d3b1a7415b51e5804202128a5c01b008e452a8f1c56109ba411a8f0c28f06d208fa8efc041095141e600d864102421bc483c80828ab7156c2ab85ae8fb71f6c11450e98f7e43a28eec2e30601476e0e38084a37b150c3d24cc18c823302775c03f23790a061408eeaa27b13f489e51d9852e18bc8ebc367047d474e1a891d2a3ab18ac34351d38c4a08a28e8c6270929473e325801b024241028e6c6590d15472e19f83b6906720cc1eb47db8fb6056a8e3c62d09d21a328dfc3b907022a7a8d5c06d11a546a632c84e30d19469e8c988d30c0a08fc11e835b05923fa4213839f04b5464e16883630471461e333825ea2eb0b24213503f808e443481f808085b70d8c16d517180be02a28a7c79f0f86032a474c1dd11d1453624a8f8b0ce944b6015834f0451446e27780330532431288cc0552231442631c823e9deb00b42658ef504513b267648890a20f0cfc23583b6a1df181411e50d98c5e139c86bc6590d1941be0ce8146a08701740ed80a89f530a64019805f1dd53be6317823c9deb3fc444890929de314848374eed915a19d216dc2db0471248e32a89229dd7196c3178ee984c2097c11f82ff04793b8e31d823c9dc347142844edf85a608f276ac03304713b4e418861b1fed3b2e02f828501453b267f882289cbf179414a47db8fb6201a72ec03509da029a720c02d0c3619d44488ff1044e0ae48604e3f8c3619da71ec85f112a38ee32391c2892f00b424b82290a5e45c2180c64704e20932131c3010cc2098a71cc13b230a4202710c3012211380e00b81ab022d37968d38b128a7f14ac38d81468a7314fc29c4191826e07240c84867804e219a6efc5ed104e21f2433c51b10d2219c7e8902b2259377619f83729b87199412f4dc1856a18426dcc5a30b5a141a2a3d0e3221903e62a384aa81ef03dc6dc80f900be44446dfc4ad0a1136f630586b49b730a1407c4db58d3a366605a82b6997f066c00b40f781ee139472f4c379f1619c261ac46720991bee32a86290df61a223d0d1ad0a35070682c90430a3103e60e080f88bfb1c0481841c189de03da07cc0f91ba104d6237842681f338fc2fe80f71cc213ac72c84c72326397c82c902b111e1e8407c81192352398c72e8e050c32399433882d90dd6377c19b40f9898e464c82c885b10c221743e6902b111e04d473181e7098e4164815888f10ba1f3402891931c0a30d40988c3701f20b7c1718cbf0c3219c437581c1066a0b642468efe997f3b8477182d90dfa0cc261bc13103ce23ac65f8e20986b416442d8fd11cba2c4c6ce413583ce205c028805d1bba46a46de8e05026a03e407a82df05c602bc61b8c351b7e370437e8dc3091a0fe4197844507ee))) (q (q (ReplayFast.packedGroup 6 0x4e9e07782108417063c10553a589361cbc31e53a38c1218143af489ba6de0dea402c89b10094e8621382b10c214e7e971901ea73b1b643865175888a0d6c8ba539b807612aa9ccc015037d4e5e38c8610a72b016c8d7539380be096a9c8c35b084d4e3e2f384750f114e3639588af0c054e2e0ba8206a7131b94308538786b60b729c2c74f0c214d6e2e1935aa707113c3ea538187520a529bfc5d104214df6425847ea6f711b42134edf80723b7a9bcc447244d4dde0c785d1041d4dd62de929aa6e73edc2de87f325354dc61e983faa6df106c16e47238e4644129b6c2dd055a0cd236ac6d50dae18429b5c44709014da62ee850a832301540c851f78a2a47da8d3c4c922c541e626d907890cf1324433427d84fa469a989c4cf26254d9e3849304a5db191c97652b588624ad28fcc26d23f146ae33391aaa23f014c88f4cc1899e330277ac6271de9379626a8de49dcf132c77348bf809622fa9b2c6370945493622f924ca62b17247dd52cd8c2e4b3297dc62526294ade02692faa4e311bc93852358ba24ada919c44724693f1621a8fc480e7006c03951dd888a48ca8e8c04b23b90e6e01291d0828305041cd50db8076436a857c1c9215d4d562e99354a443116c9105321887a4c829b1c02d23a1329e1438ca6a40b016490252cf80d64b3a928c5b924a11b3e01586cea44f170c913467b807e19ea16dc03905b5464e1479192a3c701ac8f150cb80ae432a9b0c46722c14d7e2218202a68f17949a340f98c6e03e2771c0411dc5482e14c920aa36713b48d9504780da411a848c0412121149e2938610a6bb119c952535b890208140598fe0a6b305cc1035357909640729aac4610eed48be21e85bd0fda3e4c0fc922f1f494d4e2dc8151087a07e29a8c253210548862e79220a69f17642378784a69b10b423c534b8b764a6a9a4c5d31f1a234410783850eed4d1e2388115043d4d162e585eca4831124920534390f617b292bc5e308ea04143c49257235d4d063ce8fd8a67f061c2f9533d8b923e9a734c1b51cd14cee46887790eea163c1c38836a6730f1c1fd5337842234b40935335888e080a85dc0af004642ea999c5d10312083a998c10502654cbe2f2932d820a3e5a995c5ed265340343bb53278bce11d43c25325834211b41d953238db20392990c5bd03f541ae032906aa63f142c83880670a094c762348baaa35f11d48d7439580660a449344393872a100c1c948c1803e186c460430180960c0224bcfd11fe2125a07cc03f01f14c6e27391b2a633017409d81d7037d4c5e0c4818b149d435631890d4882f01ac4508416a62b0d54114531380b23302988c28f06ed105e2b08416a2cf459c126530f87024602986c0630385431e89681cd218e2022903c627240d44b6313912ca61720043ee81949fdb07147f653098c321252983cfdd0ed94c162468794a5d3010493452d78c1a1cc290bc68b04ca16b42d192e9242e18a496b52e985aa4ba296bd1a925ad439601f90e4a607041c96dc0370265485e90b8c10991b323413c8c9aa42f321413b8c9a994f1c1c32d92da90ef075c051468b994e1a2c64486b18cb621da345c68b191a099413386b0994f1a2c1328c8d193609d4358468b83ce1a2a42ac097002d1ac6642803324d11a2e1329305003200d4019802f00624c0c303860b25d20ae43588c31190a32443138c97194e08ac404885523a22c4c263868b1935329e62a834b06aa485c6535303a6064ba697486baa39b1c1c31491cca6074c14005803304ca4c249859307060e097c13280ab190a13bc9815307806200cc9749306a6174ba430286b4a6130c7c1919305006200cc1329307881e107435a863120a54c1695d8061110636e2981cc8904d6326a934c2d524d1478631c91e08fb718941aa87daa603072c1c08832a5ff200c41852fd9f3e089a97dc4cd09651cde2a08736a5f316b42d181f503e2045c17b8504a5ef039c28352f584d2020a978d2f112114bce1d2825aa5e329e406289caa5df174c108517983ea07c402d9178a5db18541388674a5d719c47c58b12a5d31c2465852e7885e16dc84e52e58b7a10f43b652e39f1e11f28c3c06d230d4b864218478a5bf136c30d827720f14b7640f8846a1cb07cc0f790e4a39f13448e750bba176056a96dc6290d154b6632990aca5af1bec28252d58cb61a22969cfd10f46053424946b98c521ae4968c60b0d0d4a3601e928ca59f07cc0f8856103754b363218676a597182c35e52c9a1ee205442f84b6882f07cc20b841d03e206ec0e181df07694b1e3768672a58b136424a52c38b9a0ffa88ac54b06fe01240e39114a583196c12f52bf8abe0eda95ec45308f94aee0f981f5002d4ae63229040a56f06241064ee98cce01b477452b58b6a491234dc7690d3616ba959c5b71f894ac60d681b3002d4abe2b485210b0d4a361b8928ca55b11b42f081b505294aae2db929aa55311b40d08216a54f17840d18218a54b17840d18294a54711b40d88216a54316dc94d8fcd0bd94a7e2db929b1f9a17ba092c5f1024a1f5e3eb888487ff0844163c7f50bd90b0e16383ff05854a764688f8d08c249bc10886c101ce143a8afc5dd22be143a94dc439018a07ea7abc5cb0b9a29627a0cf411afa13347ab52998202130428452978ab6141a94ad0bd06e54a4e0b48378a4ab164c2cb9254a523) (ReplayFast.packedGroup 6 0x4bbe23092ee8cfb19f425d84f0aa13111ca84550ba9de00cc1b9550982d23ee493555079f7e4d32a1cc47d1f1e50e2a4fd49f0605541618a8792aa0709bc6b15501889e11e2a7fc62f0c560de2a7ec16124f953ee307860b0ebd53e6332875ea9ef3e6c3bc54f5856649b2a79c5df0f1153c6223938b02ea3ee291fd23f071953be1b994d504791dee3a2877a836306c40d58016a9db4ee428753a98ece4ea2a75c03700720de2a74c3dd0659539e6a08d3704d634d2a72cd9f1b5234841388d9ca9c3538483454e38b2e13e49da54e18ace06fa6cecd9f1b5234846ce8da71b56007c30d822909b63fc444892ec8d3b02e434e51ada35a0e6aa6fc3eb06594a4694894dca72b4e540525419888e05c4a0c54dd885a11faa6dc243076553663fc87e503a1535e1bb94d5204e1cc2918c50b0a1213dc9184fb9a9aa3ee41b9520f8ba611847c688d1241d53561b9863906ed534e39e8568a84b1794a1254d1888e05c41bc803903fd533e03581bea99b13e406f54cba12e1dba12ac46d04a94dee19f937aa9933e3491a54c78c2a4c4aa62d233082649e2696cd2d02454cee22f88212675505e0b69416a987115423f41b980c606e2a60c1652111528e23494a2a97f0a9415f54bd852a042c95854bb80b6028aa5cd07100164232a5bcfaf1f4952d622f86c505d152ce2338f968fdf1fbc3f281cea963461c28454af8cc61d6aa56c755239552ae2f28fa2a9532344a1e54a7818a1f3aa52c45d08be29c28f3d10b084d357e2d580bb09ee479a6acc6310c561c326a6cd591a9a09d46af53efa8ae3a049f782711a71528e3c69414a943515c69c8e6f04e23a02a37c65528dd486690c81d4a93316eca4c5063a0e2002c831543fa8ea00bca1f549f9f9e143a4dbc19f1ddd25d64ba89b7155d52769898e7ca93716ec217949982a207e2a4bc26b1cdd095e0d28256a92b119c24749b7936e2e82a49c11b1b41524633086e8a8171cf40c2940aa91f03bc5a3548d8b3e522e06880bca8ff51fc3fc5489a1123bbaa43c43d1f61521625d85088d671acc9e18610a81311842e9940924dd520e2cc936a9aef132c6bb5481867e0ecaa3fc7e503a54e5602e9394a77b10f49de547d852a018c7cb547b888a05c406c81fea8f3028ca3a803103fd51de4689220a8eb00bc0515473a112085aa38d0310d1251be32b8788a8db12e42ee8504a8d700bc05254698e620dea646cc8d1821519e46a9220a8cb016ca2f80a2a8c7195c3ad546180b6029ca2fc00d022d517629685ae8f9f4c843e78122a8b717442309221031e50223fec45d0ff95166a2c827304da3962a2ccd3704ce34d2a2bd45704de09b46a054579ce609e469b545586c2109aa29d0890682109a4dbc3cb136d513619f93258342513499251958bca422410f850b033e4652a28cf071ac609cc768541d8bca0a54a0e8f96a89f09d472c544d876e199412f8065042d512e222823302e20dcaa24c06500d23732a23c05d037d5116234848e8f0748ec8ae8782a887003c0df544180be0982a1fc01101b91ff636293a70ffa49ba12ac1b104a94df69be88cea5a318a496886b4a87b173c926538b8b864e2aa1dc5dd08de1d54a135435a47650d2a1cc5d3203d50de034915ea86b3f5c93b8508a77b3ec47d2814927790e4e0c58745072550ce0d98218a8630c741fb499fa85a06fa4bac97507a60f245514975933e0f1c4ba542f8bce11d4772542d868204ec1b9542b88621daaa14c7550f110ea623685e7052a0ea4a13c6d90f1141968328cb2a84b104c1a090891f2d508e3cd8e8aa8433b8c1bc541f8cba1d8a9b7c44526de0dcaa0ec19921110ad615a93c28d4313dc36f86a0a5234b74948541b8ba23e42a0cc22f06e5505e1178378a82b1b649fa541382da0dcaa08c5e30db24c7aa07c1df0529503625c8508a8174d54a04c7fd041d483e9aa920f041d48e60b7834124714f1637393c4a80f16c47d654058ed20ac421353a78ba64e9a99dd33b05cd46360cf918ca8071c841bc540180b6029a9ffc6ab054a0b029fec15f02da005a9fdd3d91f61477639091dca7f3057c0b69088a473066491c5089822242229fbcf8f041d0e3e4158821048a0f1c1c753f58bc61e1a9e6c45d042145160899144872f0b942028396821f043c9e653f3846605b41bc453f888e0d040b0814706ee14fc2928730a7e303bc22e937ea7a74c940d093d304bd48f693b923ca7df374c93b8e6ea7db0914737438f871e101417253eba0e2002c83653e99eee142408582b6a7cf036400b53e580d2097a9f1c5e71f4549fe228901d054a49fc42053e183ea16b4282850b097a045a9efc73106ed4f760b08171002d4f6e9dc8504a7b33efc23f534783424d1a9ebcf8f08fd4f567c78210a7a701948d74ee59fce019477253d19d7e3ad43768ebaa79f106c2068374a79b042400b53cb86861c7a9e4c37506ee4f1e01e823c8fd31fa44244afb8d562bea9e2c473271e0ab408a9347060a0ec418153c389ee1a829e0c341002d4efe21d85bd26ea1fcc3b653bd8e420dea9c2c75327091ede3db8848a777198c3af53b98eca3f7c2d786630e3215943af4dc188e61d943a9874f1b814ede7528e6104d639c29dac481275e08126e0cdc1084d4ece01c8ef8a763019413053af806e037a9d6c205090200dc83653ab9f7e0fea9d4c343084d)) (q (ReplayFast.packedGroup 6 0x44f42b287191f7a14b2ac8c92d122a11449be558f8db2178ca1d846f098a1d4c3c4558d898a1834296558b82be05b48a255898682561a2b2c5652279561e0af8146ab0b13f481a522780c60194a404175888e489c0ba5583a9fa56061d495710b6a55faa08c413277505d636c85e302ea142c2cb85091f5a55ea9ddc78927524eea50fd411143e17b2abfc3fb108655f67c9942aaaf717a48675579888e07bcab7d3c1084d538e0f485610afd5046442884b077e0fea7d5cfaf07f528e6abb8a38873b1834302873082eb538c1ce81750f1a1b642f1870b06460c2c18e956f088e49ac7d58597282155be07385b52aee0fdc52b92770bd2288cab78e6f1d02433c138909500b634e29bec43126fa50aaabbd577258528de1d483fb203a28daabbc3a908ba116458b54e3a9c6040407e8447025a53a69ee81fea9c755dc2398175088e1b642f185e929c64fac93590cf0a093ffe7c688411ffd28e65c094e9147155de1ce844703de1b642f187892aee55e49d482ed2ae555e622386d90bc6538c8d185050cc6019c8055577888e041c08080fd2ae64f749b581ff0b2a165c06991a30a0a005c4508de2aaeb17bc3fa8210aae7111c0f7860f22164ea2ab8ca232adf0f1c52754fd94a64b0c22c8b80946f28741e38a36a9e3117496154e988ae4b0c52954698c9a42b29cac513165d468ea3693bb0a09287e2e6853f8b9229aa1ffca9d155a287c2e8845907fd0e7622392270db2178c23781ef088e1d9419f8427073a14fc285859709ee468c16b8204a3470adc18b93b48a7f13e48d1439d8db2178c237878928d214fc3a784470eca07bc19f842701720bb49ca8161002e018c03380651eee14141d9910b0b2e0e7445e5395867e111c0f782cf07ba4e541ce81fea72b0adc3039394a8d30cfc223816907be0b3a9cac23d28d114fe0b8853f2346165c9b551a38db2178c285453f82e211bc223876503de0cfc213817500160034176811701a607fa1d4c5cd08a60ffa0bac17521910b3e1bb8715271505d629f939502ea0ea423a86d9271e1d948d19089088e07bc1a08161285a109c16781fea34753f49d19570875311d4a0e878d286105d69ca853f088e1d940f784750db24e3c19f874f0ea6468c2139405022205d41d4938b27bf058482f538ba9aa4f7a0bac44702ea4e2c167837b0e5e1842a70c83f0be14e56a3d853f9fb6111c3b281ef08ea1b649c7878d0bc64e5419f842729c2468c9c0853ea3471b642f191a28a7f042c8858607211206c429f54e1867e1b649c7874f2ac653a4a785473935e4fa61e48b96a72b178c23a8f970bc611d477286d9271e1d94ab1878d02165384836926b28e655bc9f49395065a1c2c1518231256255c629f9088aadf111c0f794fb2216514aa39d26b021611d43b286d9271e51cc95894fda1120d04a7e53e9888e1d940f784750db2178c25c93e928a551ce088844703de53ec885842706820504a3954e18bc611d4a708294aad7144c5e754e1801e044408586d9271e558c22393b52ad653828d1d1af234606c2a78c44702e25064a6a837729e21cc2ab6c78d17694e660089398aad7558c22384752192042c9da85e3052a1b649c78fdb03de068c24182b727521d7c3319068aad304149535567820a4aa2ab2c46d265d558e08290c8aac30fd424752598d8a10e492c507d9d6a3afc818d0310caa41f2a6cc18929b24cca996c5e508ce4cb2aafc33b2a69557684f921103fd556e1d68fe8a8ff0624a3f4f9188623e42aacc6390e65431e01090c6aaaf170c102545f80b6517c052530daa964c320dcd54b0371555606c955382ce07faaa8c3f31d15553ea8b9446aa9b00cc051554b802a004c08b5397a72e16baaa4c2671cc1524e6e994931a71551e22094448a4b066c2924f9b9f364882aa2c431078249447d788c4a6b3170c22480d926b1550e3948bf4aa83119c72f4d7d84d635f20c9c45b03254cde0779336a74f117c9d3553f87864fb293dd27b091d01be0d984c100dd54f6218876caa7700ec83655398b863bc2a9bd50f28d526de84489b7002d40d63319034aa6b0a9421988188edf10dc3b7553381ce1422585c2a5161554c6006801502fd502e235825308c2174c9a8940b07694ffe23183e1091d162e2c5876c869b0a9421d881d10320d349ff4be99fb60cca57dcafb17d154be0ee8294aa5b016477354db8db24e3a202c6350d690b96202833929b60b9290fc457243d53de2f18611270a1b8c3c4543988c250e2a76c347076945f62c9917c97431154a7b439188b6064c3a2818b07211dee2de952a86af53b45d041978e5216e40a983568327173c3bd4005832e00140c947f3aa3a1fcc928552b879e45647e25521880a0ce4a905529805e0372a93c6050dd154961a283b6a85311bca1455238cb218427d8c45329b91a7621e8fb08a4b0d149a845238a4a148c1a442fd85fa1a72a90c3b504860b9aa8fc62f047d464617591909f631fb47c98fb106a63e92a8ec4350b76055c0fc551b806205e29bbc45926ed54663158732aa2f003c00980a2a21300e48845497a92e3a02a8ac039006e0dcaa89cba1180253b63a28bfaa7b71b9ca7653898dce178c9ed5311a6220dea370c6e12711510ea87944301bd5446005817aaa1f004400580dea82708bca09550d8ba61184107534988c24d228ddc02f2375) (q (ReplayFast.packedGroup 6 0x55dc0778527164e063c58b50fd826a1dfc2af93ba8e2b1114864878d0dd60d2c8b484150f12198c2af91731fde4e449e790a311f21c84482845326f918f62f486d90bc6142428584f70b5a0cb4239913f0cc6433c2af91730afe12f426e871505d63f3c1d890fd026a4e140f4836f0c791c56181841b081a3fbc9e782cf0e2a0764841875e9fdf103420d81e507be3fbc1bd5391a9ca348c08e900b823634fa2b2c78d02ea08dc2f486d90bc61424385850b09f213dc2d68565227e0c2c33180e1219e157c8b9857f097a402c1758fcf076243f409a836d03d1402e23990c90606353c20d840d27461d7c38a93c9077e402c9c88940a7733b9447e53918b6a4aec2e685ed110a212c1fd93891d4a39c469f827115614e2608e811f1a414aee2da8ee514a5434e0308033014d15962f486d90f1a08dc2f185090e16142c27c85a50b6a0cb48c382d3059208d411990cf0aca1b642f1850b0b5a111409a878d219213e42d28509290a12e425e84e50d664eec00b8343089a1dfc0af8147279606140ef87210a4e434c9be88fca1a7524c6cad45714451fd63fa820e9a4737546ca81211a4516c6a1d90468acb15fc26092310ac2005c1a195868a4f1734163820e846f05d43c686d90bc61bac1a580e70e121c2c2b2823704ca0c7418894b90a4e16c484a805b00ca16d46ce82a307ba55dc51988ff209f03144e045b18db20c741888067022e07d400684fd0a4e552c2f487650b8a156c2d85027a70a1e222d8c4fd0bc61d9489e852d0686409c38c878908124c441ba83eb02f5149e2f485e3052208c429385051eee42542d2806323d213c42bf85690a7f1d443a686108a4f08c4aa587650bd2019c08b81f501724f0c29f85c50a4d14fe033811701724f0c11884fd28da019c08b81f501ce178c2f485b50b8a56143c4844d08de4b0c51c8a2f085a103e29f9016846f1e340ba85650bd21c2c38480e7046e16d420785b1209e0c2c17990d3015650040b6857f03ce50ec1bc94fd0e425602869c0e10b6a17a407386eb069653942bf943b29fa0ea451194e7276e048447f504f881e1b642f185050b6a13e42f480e7022e0cb4831805b088a0b7420d95970afe413ca1d90a32aee288a827c3bf07be0794abb837b14a61c84abf45b18f1a05d4384870b0aca08dc20786d90bc614142d685e90eca16c4239913f05da3544acb958b209e43460199400a09f07a42b1857e9aa30d8c9c845b18bc614142da84f90b5a169407387650bd2045c196806300b6019422282c9026a15fcabb856914461dfc8ba93ee826b1d9419f8134881f1b642f1850509f23ddc073840f0b6211cc89f811305e6354482781e703ba15d40f1948106f24e8c7e9504f8b6a13c42ba900b0ea653f41d495711e091d4e3a9874f29020764868500b8b6a0efc1ef8f0529f935462da85e91aa2028c0188581287653f41fb83a92ae2500cabf4d518b6a17a42c0943b29fa0fdc1d490a3144516c6aa58117065a418c005805b088a0b74278841b095618dc82793ce881f141427c85a523d213c402d954d012e077484a958b1bc6005a11bc78d02ea15942f4870900ce103c11b8ed7227e198c805423780ce563c27e85e30db21d942d8913f056a198c262874d0c2208dc95d90d28b63019caa58117065a07d405c82350b8a4f0c293d13d2b1a12fc293440f80ce13f43c681750aca17a438585e30db251b4abd8d511dae44fc17985b123460d0c38a958b06f6103c869c5c527713c161d48ee587f6212441f8a6b10ab17242f645b1821a11cc03385e30eca0cfc1ef83b30336215427e80e7214607641b983790852103c39091570b623ef451383a915593b5e8b58ecd888a0cb26a8d57b09761b6427e946d00ce1e340ba85650e161c2407385e31aa211141859025046a4f849e18611275211bc27291870b6a55dc5298a1f1d8f4fbc5114d5189fa51b403385e901ce0cb4239913f021a0bcc15a8d4f274608f401985b50b8a53f49c483a91936322460882711445353e19f83df270a0ecc11b8cbe8acb1c2c38485e30db205d43c685e908ea04542b285050b4a434c6a7831d1aa23b1c772959707d60a8c04a8ecd03ae0a52766c10b211246346f14ec78bd250ec2bf4d518b4a045423a81f10bd208bc84483411abe0db40a381990b0d353e3b285e30db211d408a832d28a611142f490d3271e4f4cacb940f27f20de416790bd254a4e8a6a6cd511d8e353c13582771a993b1e6a8827904de35326a7cd4f04e23b1a6a8cd511d9a099c1398d4c9d9b3c141348d689aa33b5c766826d1aa124262898908ab2f17a42c3545383e21114164823328a54f4e2f493d2a1a71b642f18f770222042c08a938f08ea434cacc959b1dca565c25594bd2745565e04c8f9507d6565aacdd1e908ea178c3a793810ea6566c868d0d106f1566e088810b022a00fc7018294ab3313c405095978b0254a62b18294a1a71b642f18f77271e0cb4222952923d2434cacb87150c6e1cc2acbd1e9088a565406e84ab05ba4e8c9e7857507ed5656222803b007e226a869c475067e4e043a990d306e954a623a84f12a524f4caca941d014556561198031012e0fdc9b753d38db24e3c23a85e328760cfc9c0875327a616022b2c6d9271e11d40ba85e30eca1592ac9c27b1c0652027dec5c90bda21f47c9876a8acb13f40f885e90b8a) (ReplayFast.packedGroup 6 0x52142bd84dd097a1c2447c918704c244fcaad93850e5e4e941b6854891f3142425e84b90bc6142c27c84f70b5a165c2d288f9065a0384239913f060618f420d840d11de52841fb8dc10e5e4e941b3854891f311144e094a1191223bc31e80dd05965044a8a48ef91f22414477842f213932262228765067e11bc09a948105ae0b24840936e93831d941fb846f0f1245d49d29384856b1e341c782370db2178c07387090e162704239913f02260ad41798c891ff645cc28285a50b2e16d47de917721a202ac1bc81dd0e425204ac14fbd9ff615ec275954d0a924e9439093852b0532264e082f305da0c2c36c8709056a0434089913f08e61c2c073878d02ea0e3c11b8c8925f241847de94a11566242474d8ea509a634fa7dec0e10b6a17a43b286eb069648946a894fd29ca0ea47de88fea0c31d94278857b0a823b8c2a1849b093a0de4ab79385231d322627e86630abe13142bd85e30eca16d40708c310a7a43f4214906129423222830c363231e4e9476b49c18e161c24073878d02ea0e3c11b86d90bc63c148d189c1212a16d48319061081e48e4763d5771d8d48e62379226881f16d42f492252aee0fdc529856f081e114451d50618bc63ddc278857b0a82126c76b957707ee348c9f78e7f1cfa34e474291cf1b413b5e19f846f270a4184a7b49c1865a11142f191a31e0a039c3b284fd00ce4c7c76b9025186208d49e190fd0a7a04d43c48413089a418430884bf081f16d4abb89c114a610bc2075225a8760f7c2c251a380b616c484a84e52801465669f84d91d1d3c160328f04a2d3525c72d50798e5a18427fdc16f02ee028a7ded2f1276e0484a734ee58e5a4f222d8c00d0016045a29ec53d24490e3e23a85e31f2e178c23a838f0b6254bc0554af18a2656422d8c5e90db21e3411b838f15e2044408a8f05271e11d42f18ee5052a16c47f985430a82158c1bc940f0b0916c614a85050b2e169408a80e70bd2158c2c2816f03be1524390832d283a08cc6a685b1017e3ef258ccb1926f93ef62da8ab3121217c4092887d2afa2412772c6d91d9b178c200d38f08ea1002578c5e3271e11d4a37868d0e5e18b420085050b4a165c2a48177298110064508294871f1b6408881150bc64e3c23a82370f1a0e3c578856d08012bc691c80972329100614a954d0146553c0bb833f27023b341b9438f88ea178c11b82950222042c36c938f0f1a1c2c1c784f10a82126c24e857b0ada150c3a783f7037e0de41a084008e9f4e040d58ffb06f10e3e11b857b097213f438584750bc608dc14a81110db24e3c3c6838f23464e8c1fb81bf06861cb4007816506f210061bb844504790e3e36c938f0cc6045423a81f10f1a1d9419f874f0e120cb4a2993a5088a4e8211bc23706521b6411b84010bc60e3c284878d06462bc4030958f0bd23b942c3857f0abe078c3c484130812542a772c1e707ed2bc636c85e3046e0e3c28584f906461004284925702ea1e342f49597026602fc071816d29c60efc2da8bb5155b10c41fd909d108627043f681fa944710c484e8a22946f11bcac783df00d65202513c0170826051a200c23706521b6411b838f0a1212e425685e30a1613cc2da878d144e1e249c7844d08de0c8c2008aad14ae15462e685ed10f63e347724401880210c452b85cd0a4e17b443d8f8d10de16442a8843b15e115462a68550944f08dc51b809d0db20e3c28484b9097a12b42f1850b09f213dc2d685b50f1a1cf43bf870b062e0c8c78282b721fa10a45138f970b6a2ab452b85cd0bda21ec7c6886f176215462a893770a3a2e0a772cb8526ee2efa556d09d1a463b92513c3df2ace52046a78d4d03b20de43908fbd155a42745134ee5a13a3b92644ca2b213a2ac251bc6d9071e17a486785088e33563c7eb438f846e0ca436c8237020e04047828719025e04b43858709020a039c2f481750b8a16d42f1878d191214142d285870afe50ecabb838f0ad2077c763438f8b6a55dc39e8a57146e21045118a3b149a11441c74f058bc648f46e1846f0f11322636c87650bd2159461891688ea703e41ba4719846e04bc09683230e161c24083810501ce16d43c686d90bc61bac1a587191eee13c48f487530f12113423792c3247a348ca7290790aea32223a9c2370202041c08280e70f1a1bac1a5877f1b86539483c85751e0a28e41ef87529e0b0ea478283bf0ea6348a83cc5e90b0250ec1fb95771a4628cc651ce5b057a3a0a38cc237025e04b43858709020e041407385e902ea17142da878d0db2178c3b284fd230e12e4618913d2af61c643c4844d08de4b0c6918c899e0a295a618cc9f1946325c64d8c89182230c430a804b04e241e28b4c4fd0ab615fa805c6332735348eab88a56943f11bc1ef8a1e94ff11bc50fc74f29d91c6636c85e30efe1c648d1852d07be066ca4045b182da010a2b2c5b11f9d08de0ba86d90bc608dc28490c90aca0c740708a1f0c7a0a4414d806109ca45cc8948789082610241b94a1f8b6a55b4490c431213a23fa31ecd232712402c6d345658f1a05d411b85e90db2178c284870b21921c2428584f90b5a16d42b2863d088a0c2c8c390cf0e2a03741658037026a43f43c48413089a54541bd8721124212e4ac8844d0b6a4df498e8a530a2655dc07793b714fd24861df85b5143e45a49dc892f1242063c293516994a6))))) (q (q (q (ReplayFast.packedGroup 6 0x49dc302833f0e624f2238acfd306e91b4696b93c88b5b18ac31783748a7b010c2f4848d0f2d14063a28bbe894311549be409981320c9c15a449f8082565204cc099046f0c8415a40998bd2010c11b80990e1613c43cb843f1dc6123425586050c6e0dd419f93b10941026611b870b09e2127c01f8041056a10fc2468098846f14f438584b900ce140427e85e9056a123418a8321087e121c8c385ad211a433c2e2941d022e552c9f080b9046e109ca5092f1186516b621f84b90a0213f42f485b103e20a5486781d90b8a1274a6b458580861e5a2a8c5cb265514f638580430bd21e5c24683150642461cabd926b20da00e4250cd4d158105de11e8176893b0d0411b42b5808617a43cb4237883e0d0ca2e4177a9de42f41bc4099a52a0de2021c2b50652178c36c8099056a08dc2f480430a161424030853d02ee025425041778a1201840528177093914f636c80990a12139402144a18b4a13e40ee86d0893b00d428585a50b2e15242c2872f0e5a48c224dc431257905d60c28526808705d42f186d9013216d415a82370f1a142c28484f92192010c1f5816f03d206142b0857b216e411c4508f950f120374226863d0a4e248452940438f1a05d404c86d9046e14242f1850b0b4a13e415a849b063a010c2f485850ac2130436840438bc61b64070850b0b4a14242f48043094216142a0855f279648c224dc6d90a1243242da84b9063a0c44070863d1242268c5298913125e10060c483ff88ba149a04cc2b506220ca411b86d90bc61d942f480990802016c8bc82910536126c0b7809506f20ffc08b80bb0a79126e2f1890528bd100604c82b5065205d418e80e10bc61b64188870b0e1208dc3c6840109360fac0b781e900c61c541ff9094893717a42f186d901c2141427c85a51eee16d407382650dd60d2c24d811700c601942c2943b0ad255dc51c87510e9a2484a39861111de1cbc11885f11b3a0484511449b8bc617a423a8551271d100604c85e30db20ad41888329046e019cac7840109360fac0b781e90ade4c3224dc5e90db205d411b82b50652178c04c831100ce1c6427e831d01c21c2c38487651862161429c853d0abe1e2420984092621026615a83290bc61b64188870b0e12099411b857b0936016c04c8ecb05361274282909509f211d414a85ad2ada380ca3945ad9d023a0c7428e6f1cfe531c73e449d89ca126e3c68175056a0ca411b857b098e0c7407085b50bc61b64188870b0e12039c13286eb093a1ffc7bb84f1221615042a1849b0ada23e42d68a5325763b5ca3945ad8bc6141427c85ad0eca11d49c78111052a55bc8a4874f085224f469f8ea51ce23a9c74d87cb111e4bb249eca23127a36b46d48d9f1b4a287c6d74a239a8a34dc6a08d3d1a8e287e30b93128fff12e427e84c7056a0ca40ba831d01c216d4188870b01ce099411b852f0f1a1b642f187650dd61ffc9f084dd0a7223e45118a53145e413c49047ff8f1a05d415a83290972019c27e8237063a038424e84c70b6a178c36c83110e16099429787650dd607c423a938f052a452426e85390a7a287c51187ff146e0a8c1ee8141144d28de085828f2b265094513c93d08524c423ffcea91d4a3a3c3ff8df8944736b46d48d971b461ffe32087fe927b048449e8925125a17242279016943f351469b8d251a8234ec32687fe893b1274021490588ea4e3ca9785508e2b0fac0218541282d1546a948584841b17343dc820c87ff11d4a0e404382ee08bc02142b5846e05d43c686d90bc617a415a83ff0a1614242d284f90e121c2c18b8323230e241492b8a1f02de15bc51b855100c245cc0ee80930e29154609980bf01c6003c00581c303d20efc2da8aad0aa24aea50fc6d90bc6142c27c85090b0a50ec94c855f07ee1e242098409138204cc89d950a9383545407149058db2178c28584f909ee165c2d28509290a139426e813301c605dc01c8549274a41e21ffc2b5046e1e3436c80e7020a041c08080fd1e0a1c2c096812f120a27042b7816f0b6a289c0f494a1143e288c1ff4a1f82de178c36c833f08de563c50f83b503363ddc00b8d4f29ee12840214a278b6a17a41df92252aee4aea4e0c5b50bd21614a1d83f71d8d24162bd856d0b6a23e46ca92ba91f3173496183a908ba17b45938987299221ea477c88510960fec529477f867e11bc1d94715944e1e22368c0170682373a2b2c34120dd103e30292ca858f1734163820c871f10c4229847e856b0ad411b86d90bc614241c780611ff645cc27287890156434c209840903ce0dca1c7c6d9056a14242f4823711f215941c78473227e0c2c18186630abe106c20684c50b0a002c0b78a3729de4e8c11e8fee871f1e340ba8237071e0ad438588f90db214242b285e30a1613e42da832d088a24140b7856f146e103c0f494a100d6070c477800f01ba18f2207c5e30db205d411b878d071e0ad42da85090a1616942cb84f90e1623e42b28709065a11144828715146e16b4368840e8e2b05bc2a48ff30e2a565406e46d183be1e3419687090eca1dc4390836906be1c5416b877f13823aa47538e711d5a4edc714838b0da127065788b192639241636c85090aca178c28584f90bd21614a1d855f07ee1e24a50841311de18f4a8a80dc91f305d43c6838f056a1c2c36c85e30a1613dc2d685970b4a14242da82370eca) (ReplayFast.packedGroup 6 0xa449c08c1b1b6e135460f40038526107c20c83b3052209943b38765000619a4a578c288cd31d9c3b28669295e336a334c04b0cd218fc3318d13190637840e588151f3a1efc44787e119f6310c26391df0a8615045a847e189b24792334c04b0ed21d9c3b293810c22184c3f088130cd24c3c64148138ece1d9440947e18ece1d943f088138cd2344a3f0c7670eca136467d86698abe1d8a001c293083e10641d9829104ca1d9c3b286692702000c9dd93b926de1d8c9bd854b0fc2134c26c8cf08fc30a449e68c1c800734a43b3876500061d6c61440038fc2000c63147e18ece1d943ad8c8280070e040e5800310d6378467f40038ece1d9440988150fc21efc00180850a9600843b18cfa98c71d9c3b293908cd30a446948293083e10641d982650eca18fc3348cd3182e31c46678cdb09a6197466b8c630f7640ac88b84b498c7072c2698073010a30e400e82d318b64a3466c861719823342334c63f052234a414982650cd219746898c291906341c2698de1039620547ce87bf111e310e039808522a2310c00e8d1f05a64a346354669852234a4149841f08320ecc13287650cd2318c1c08c0f18f631d43ae4c53839a150c6294c7598ee134c302863f0ece152c25a885b10be3f4444a915119021cc42a0852f18ea186487d4c638c7e0a4c1488265049e204c40a87e10f7e217c9cd854b18c633fc63b8c1d215a072c62f8003098e13649e18cf098c70a4413284b5098e4f342698c7b26de42b48ef854318c54f36263829104ca308460784cb215a306c60693c38a86477a963c615258d4eee6148d07099a33ea9dccc17199e133466653b1999631cc670887519dd4e963b3876528c531a62a2873096a331ac8578d1e91634dec4588c71199e316c66c83850a9e0d4c5a848b1870631a46408c5318ee185c1a98711116243da634cde11026218c634854f1a0a42bc62f4c69870642b45a887490e4a31a233dc63b0cf54e869d084cf09aa33c29d0ccfd099633ca9cdc7650eb94e463ad8cdaa70f198c2b38762a7031da43b3863b0c214dee3228647199d4dbe67f8cf5099a3082995c6ab127d4ca630c84cb21254c7e22181fe8967132430f84b300021252357c6ef0d260af4357518b891a462a8b3c64722cd3966a73827704e2396296dc03125b54c769a290152a014c363629010a5f7145c07792faa60f114c2e690189fdf10ec3558feea5f717342da9574a04f11ac8134fa7909220fc7d352f982a2521c97acfcd26794b5e2ed846705293f263138fc8a59700a4312822aa2130da4884512580ba00c489248039006474a6abd45104da099c6ab52bb80b6029294ec29325394ace00f92f4a53b0b4c9d950578ca6415a94cc37f28814a5e1aa8e0aa52b396c73782691a714a06016822aa4eb4f647bd525788aa173c94088f8a47b102420588a1208e0eca91cc5cd0bde40349aa5231927e144c5e64a1f8b96287a7e4cfc9093124e62888938a45b004ca885227830e1164293489b888a08b444d522586f6111420d9386a407521c3a5820ea3770cfc1ef922ca34710c4355924329b9465637185e30a0914ce92887290a65463e22f8550a2f3212c1fd514987d25312460c2771181082e22c820a8a4b0f9429250fd826246ea868c3eb282d42c62219494a11b00a497d5079886a4aca837c10d29e9418600f8e60880f09c4203504f84e2480a807c5dd252d3fee2e9929c9c73018c71c4e0380c6380a7f7c5b5260d3ef603592749e2307bc1b394831aa12c5e22d8b1694db10bc5364ee58b9629da76bc5cb201e17b2763c56115e102662f48099065616126e7c45508a2113c5904dc188761daa6d6c50b09f2038a6d2c43903f5368e2e585cd14593676008800b01c529b68ac81fa8acb057c2b249cb8b6e272a15ac5cb0b9a17245364099856a0264381917d0a121c2c2f48321091a0c541938da3219e4de46ce4da39f5a36760709187294218f44854d958c6e12aa6afc54106ed353e07794f09a6f172c2e689029913114c9994c3380d24202618c5cd08c24caa593c0ef27992c662d085ab0a152bc603584c481b7004400580da8feb1fd42f74ab384ee09a47884aad8b662af224fc49f09491ace30882b10d6528e62e59018946f18142624a27887207e2511cfdb0659287e99485ee9347104c7cb493d882610241ba453d89b22ae225dc5f1068340541fd4237802a003c06f40998e0608dc04c41658b4216ac2824099808617a404c83150f2d0266385809902ca14f402185e90f2e121c193843f26f252e4073893d09760d0249ecc8f18263274619827925e112ee19f9227022e07d405c842682cb026408a85e50a7a039c02182b5087e119c14a870b064e0c840b2893d068349dc9f78ac082cb0594088857b0ada12ec0df4165801e0d040b294ee897704542f281f1067e357c282918709760ed43ac86091dc924f62f28295022204540f8833f255a357c93a850492771184544492f83e24dea04cc237013124869ee8480921355ac4a04905885e07ea47cc431298523bea75906c8fff013477345658a52159204cc5e900861e5c19380988e3316cc49d409991de026402185e90f2e10fc1f4870b062a1c641f4874f29421ffc55991951d4905dea7f81768e3342c438c48ef8132565a3ffc909156514ae295938a8e9f3fcc25187a50c6e0de238cc06504be)) (q (ReplayFast.packedGroup 6 0x33ec33d85670cc622843098763098e0dfc8c0407384ca186426c80731fa2224433c91fb0dd6090466a86f319a101ce1328003191e01cc1b884d90c3210943df889523f61012212c2650006323c039837109b21094406873919b21b3c62d473989b218643b38765009646043f0837f039a4e1c62f44258c3213641328003191e01cc1b8813b080a012c8c087e106fe071464a8561299d10163b38765199e101466d437189b2186420c841f0e7a190c1da86771122223c7e88f9d20b6333c66c806b0d9e316c2b08087827607640df407389b2186401082650ed21d9c31c84250c8619dc448888f112a3f447ce87bf21f6416c2978739045e08b41b886bd18b633540e68073010a021c61c8047023241b462344258c72136430c87690b561d9c21285a10b3221d430890350c7e19dc44888951fa21efc87d880d0a5e0dc439c487589b218643b38ccf23f622447e890fb0a5e1cc2406ccdb18d6012c0e687e08cf71da42d584250b42166467d903519e119a6334867b09a6013431d82650ece203443a83d719b121d69c0863f20ee4542406c67b0cd24e0431d8c8f0ece203432e83d7270218fc1328411083e21d4988909105a622ac45688b1039a224c8e78c2e9163134c87848ad8036007461748ab9a3647b4633489389a6224c68748758c7601042a184aa901b19a433d84d3270218fc6478265101a21d468f8893915a454243ac63b0ece0f5a406c4d304ca448233dc6690c760a4464780030ece305c1eb805927020a441328411083e309c30b867b23be14bc2a18c0d26220d4c848831d0632203489a8c28901b1d9439e865d0ac630944098b5f16f6495c5b9467b80b2131c45b8c1f18524c4c32e8c248cd34e0431d8291191e1da42d584250b4210642cc841f0cd2305c60e90350cbe0ed46148c250706204c1488411083e19ec26e8c0d23be1504613931106a6424418e8b528cd34e0440686691a020b542074669901a323c2d0863b0b321da42d58425206a104420f867b09ba477c2a0931121220b5466a86691d712036647880d0c761da42d584250822168420c8599083e21d481a83b50cf613748ef85412622424418e831916f22f141e08ba490eb18541328c8f101a4e0431f8003199e012c43a8d071126223c7ce824f06fe1d942b1875c91274e0431f861510ea341c32e92c71a0521d644b905a901b4e043758241101a333c680804b0c2a1bb4681865d1a0e22dc26391df0a86150462f850d1a0920369c0863b0ed216ac21285a10b3240d432f880d1a3a1bb475c480da702197c4068d1719ae185402588b7098e477c33d854118ce143468d480d8dda1bc4685466998ca143468c44b58036048404144058ace0e16331875880070a44132876708321d9420f83b30526000c60c8ccb19ce31cc323840519de19a44068cdf070a12d4a578ce0870b1d9c3b291a10dd60904455838519d112d6323804b111e22547ce902b0f7e43dc25a818b0fc120369c0865d19d616842cc87690b56109431d903519c20a4c67382650ece21d4676880d045a556243ac61726263392406d0910822107c9468541059d19a626c84d319be33843319380880b0a440018c191996012c639829319ce0994208841f219a20547ce87bf111e101433484c709b2134c66f8ce10cf642446af91de8cd34b34676928d18ba00748ed44058526000c6738ccb04ca31cc8668f9d111e191c1488c1905aa101467484db1b751016149800319ce332c1328c73219a3e74447880f1fa2191c1488c1905aa0b4c6748c3b00e610142698ce111624b1c67544058c2a332c63990cd1f3a223c39e8647276219d445883858dda33aa039c01b0c2a4b12001c29304ca000c334807319a631ec025905b039620543df838519ea008404284d71a110e16132829319a6416c40a87bf03960e14848834b10190f5e2a08730870b0a4c669804b04ca0b4c61f801b00fe048468440738006107c20c83b300e60f5c120840518e233541c286ed174910161eb86430cd2099482d8f9d111e4b1c1208ca087af19a413286eb063a0f5c33c84c709b613646688cf323be42441a5880d0396314a1ebc88f112622547ce88350f7e416c6388049070a072c1eb87e1069642446664073800619a420f841907660994039831d080a335c3818cdc880b1014321804b20b6231c7ce84c709b61364269888f0ce6184c43a834b101a072c63c48758ed21d9c43a90910c22197c67c4073880a0904620861518fa01cc66a4c418c8619cc4478f9d1882136c82d8c4319ad3106620804b116d310663883851749101632186eb0482101466a8c7119ae185437980490396310c33b888f112a40ac3df90cb0fc23102621c4d909a631064588cce880b1bac1208643009602247ce888f00e631fc63e855d0de6136426988b118ed09063b4840480e7012c0448f9d111e20543df8643039620341a58c43116e0214039855d0c26006412082d505a63102621c1cb101a0d2c0258089102a1efc3f084c709b6134c43a88b119f2477c33d854118ce42bc68d48b18cbe4e0467948758e7a16842d3856919e2477c29785430a8222c2334c293052209946108c17181e191c3348c431026309432f8c1d10ea153c9e64c4384ca43347ce888f00aa191c14888c70ce6131c30c86171836309c5a8c54123bd204e3b486eb0dda1014611466984ca) (ReplayFast.packedGroup 6 0x320a66ec4752549336e2668d4099b310fc1f4832524f2104c18f94ee8fab10dc3ea925099ab3ebc9284ccb9f7e07e2641c33f07b60dda640c33f07b6118c1d94c7f88be3b5a63dcd4b04d239e263cd459252931de43e8c739f264942638c5cb24a5319e80685ea98cb119c8fa4c638b2612021ecc07907b131460168fc88feb173422c87f4989711c47cb4c4989b235da623c45d25f530fe19f83db245d30e60a494869627115423e44998a621262549cb1309aa30da4e6c39f22d9271e0a9814f139925ae54989c702a225aa617c11b00fd30b6023811f09b6020a41dc04910752c663798ab690a3186c33a483b803e072c1398084902702bc08d911e8ed310ec35585b50ed9180630f8c6689231244515451b826e40ba248c66f14e50906264885126c501ce34b95270d69000e0018c98802b10f43ea92e48007000c00a92e9194200547f9807309d6304a039c0152702000c3b2807309d20904330849123d215dc3c9851b157e34541388cdc8a371bcc68a4491802a090431d87670da9090600a807309ba0592039cff3002b000c61c8015230e01b43b440158c0230e40398241193200542488cf519a6008430f804b092a214c42b883b0f82204c041826d19ce1d9428c851b0bd21bac68a848d0f31204e61c80730482326408f812118a2157461f449184821244666827118c5124664c86010de630e412080150e723f4444892ed1c0a190c3348cda84830904317807318f60592120c241192a1244300cc71194112462488c9d192601840018601230e1da6888872385e62c6231cc1e70151180664c86f30c2a322c3238c99002a180461b90288c0300ac01380610006139489d90d3026230ba248c8131932005400187690ece30846128c1b0c2a197c3088639184e312c6048c491c0a22444478fd10d9e124460687230c02311c60b82d3213e0d9c60c826f185931266248c2098971bcc30a8b131fa222443388c498c8e305c623c06d2221204e64c80151026308460d8641189230246238b1298931b042ae8b18988f3f444488e049027018401980030846107c2d384e51026434c00b8c3b8262492243bc05d10ed30e61208c94985b29e43548886848332640018c6523fe31946258c2d18720904688861f002a22c46698c790aba320461f4c39985a3194256801500061da43b384110eca107c61c8bcd09e200cc63c82f718ee016c09786e9014618142bd81e3271608fa61ccc65185a22c41208c63095a16ac2d086f319aa09c41378c2319d231dc2834c2d98fe319463184ad000616ac2d08c731906332c616855d187209c41378c0918ee30ea616c003084610646238c2d04e209bc1698c0b1892427c0988f1101c1332e25685ab0b424bda641c4ad0b56168461f803905a610942834c7f8dd6319462584ad002a000c2d585a118e231cc63f8d1119a6187c640c85118cd31fe62580150c8a18649754c7d80a604744334c4b98ca312c67a862f18f71da43b386550c2131e625685ab20f5312e67980150c8a31e46258c7510be22546388e0519ed31c63b4863518e131e663184ad000631ec66f826f18f131ee63184ad000631dc60d827118f33334710816498ef00cc0f3888298eb014c8a34c739c42141a635d0291f1631aa638c2d50d7931ae32286f32341319e0138494896722444478fd1205612ca632c4ad02c9318e0018ac098c3322c1378c8e98b701348a34c53a056310e32292b69883013400e81cd01092dcea8b817e96bf077c2c14b538e824412463c059116d22c63b4876505ea5242456c03d23ad130e136905a802b131c00a8ff30986325460984cd192522ae3b28792912740f460f84d319f9005600a805b0b42130c2d585068a1f16842d5850e901b33fc67a84c91a11005600184c70066029c40680150152104420f913b03ce224c9258fb90471224e0018033098e16ac21180a7249e20360018033098e107c2d388928987131c00184230b56107c2d384c3101a00cc8698061026204bc05e8893802e204e862913b028d130e2618073098e204c7f98cf49027130c26384db1fe633ca406c4c3098e3fcc60d44c38ed21d9c40986110986204c40684d509b2131c60f80030846107c2d3803321a608f4862913b028e005c43ad24b2491204e40684d509b2131c0018419083e18e460f8d0f0066018405490c52276079c63c8c610ec633948578cd0901b3274039c62f00e51d8e7e792bf208d1d6e02481cb0fc11ce60109028800709ec001467b8ac619963b387650cca1d62334c7670eca19a233cc7670eca52ba334c6630abe1d62202c61909b243ea001c28f00050e163b387650eb21d6c2a5837f0709000e001829319390e16870905686e3158c3ac40738ed21d9ca914003991e000c14882650cd201cc60b8c1b0c8e18641b88c1d070a00040288c0b080a19cc4098503184910164488fd1052210122aec03905a61096096906c880b40a460f438585220dc460e864704ca1d9c3b28385111e3e74044824f18520dfc9c3438585220dc460e806b0c32191c1328561070a30a445b8673098e204c8cf8c24870b1d9c3b2838486e30994a9640738cd20994039804d1dce134c3228371080a19e21b8c4d3009a458a039c669191e000c1328073199a012c1b8905b1f3a223c21284db19e5109632388c7080b1574375824119ed0dc667887670eca))) (q (q (ReplayFast.packedGroup 6 0x304c0e589aa9127000c0e28c95190e2304609481b9966059440d83708e8f32cc0b2874690370edc3b9cc95099e32623a3c3b705ea0bcc28747418a3a14ce2dc85328e4700d425243b7883e411c2af84190cce3b1c1db8fd70ec61d9418683110f291b366e183b704b51b0e00f804901091a5609d81d70062125a33cc6f1152519a67fa88308b43318455c458b87825402211c6472159101e1828309014d0dc66598c9d0e160dc414f868e870f0e1c64743d995b21aac5b64371993a32cc0b283d90006305460c8411083e46e4634828706ea309c60b837106a24e948eb8c2887b33274659870b02ca46e413290f118d211dc1928ca923ea000c20f841118d20dd4647801f06a2474c4038b67123a20d41ec4389879250e21c3c35119510d4e0018387196e331c1a98c58870f40ec1a8835518b90c0602f828d22750aa61cd874709690a9e02592b284971974652424785e64bca0b2ccb300061d9433481650c3618549b38cc282cb091c6598165084619a434a85a11916012c1bf8003054e092c448888f112a3fc481587bf091a0c041548cc88603012c00187650cf21d742a59057197a0aa600f82291fda0212125c6470eca092c33a42a78cd2059421182470d2a322c8b682a90cd2059464586471fe20a9c88242a982ca108c33482470d2a1b342d042a79966059445884230cd2091c34a85a119160e1c1c483bf0eca0c0455d848d175a10c423d884110863e4c1538af7060a0c745998bd905521b0c6038836854f0a9c354858b106d0c0632380030cee223c44a8f9d0f7e0c0436382a91a1a3314603801f045201d46168433080d1b363b2874117b51a56001827104ee32d22d0c2470cd2108c65981651162000c3b285a1198a335c24686470096093c7ce8795111e1bac42845a1848e19a42118cb300061d9432086950096093c2d08f9d1cc2223c24686f125da1e543848cc28d2b059464545a18c82093c7ce888f0eca2144125c6eb2609091e2d08669084632cc0b288b1077e000c60f8c17184a3054602848d0c8e1bc430d826b10a24c4c448888f183a3f447f88f9d113e224c6058723017e02cc0968c09000201541148075181e10cc4508c29048e092c170869505be4d8c701803b18351a563b28b8d16fe1dcc363847b220a21043898836848f10cc123838906761a545a986cc8d2b1a54349881a9813000c60a826b0c8e21444488ff10e4604b4059888f1f3a093c1bf867918524334607848d0eca1e540ef856107ee0c74a21472380063054604802520ea01d461182b90e121aea2d0c669084632cc0b288b10b561684391850a91270b8c02891668e47000c20885a10832016c391812f091a0a6c6378295191632646528c8700aa45ac378861b04d60b7c8b34723825e460a334d1ed1939108e8f68c9d02ca47b4659848d0846334466784db09aa19a460b8ccd07ae1c8a211ccb3091a22c400185a108321d9432384231cc2343430d826b0f2a1bac38486731a1622444478ff11f3a41d461e85a71126307c8e8804b003e0c04627824f04520b7c033812d20e20dfc1a5940f07e5169e09890ec8847133c65991ed02ca22c400184230b56168420c85990b4e32e43348c211a0632ec14d917704d60c0c62682e3150d32e6659848d09aa136c2678cb919f630a468383d719a532e626a84db000634241eb8c1b19720a6c1358ac087af1d9c31b83d69a1332cc8f681650eca12343ca8709116220343918d09184d1c8e20c841f0536079c66983f723ca1c8a684c7110c8e000c6128c15184609ac34992c7220a224267fd5351085334e0018411083e0a6c03081e72272414a458c48d0e0643c2406c0030c36185c66341659966059438188b08e474e84406416585061c8c0b24c219126342461084d119fd1c8e3919186999f334c66784cf19a147d60018c86a3db32cc14e91b8a3cb45941de51db8ca6016496443718ece10643b2841f076a0ecc32b837098d3000c3b38411083e18ac6349518a3af0e0c5aa5189806201740eb80a4a2db22448fd51638c0a1d622b3d1af0ace142289ac453085e16dc9ec81faa2430f3c67c4f8fa03a3e3c9d3511f8a2e406288bc46929e5441e20d840d06e543ee057911ea1e31d943ca42c384420b0a870c0d32311432e7128d39038e37ca859d2db002e03340bc49c792f22a641e78ab092d7271c4b54e19801e42ca286cf291eda35fc70c850d1e25431e1ef91068977145c25d507b88aa172c67ec5b519f940562db9345202a2c4a71ace3510f941de21583cf08f9319e2e5851118ce493282dc5e1189540f62ec8780a05f1e548544b13885e2c4a806c273218d3f262cc85a10bf13efe23787869aef118c6bb4f8b87b6400a788c5cb249939d622f930c9c0b39dc75e82e31bb136eea9992c29b6f556c8414d7787b6472a6afc5dd0ad134a6230933298f731ec7364d1f87d24a4a68ec7932161346e3d8876c9a3316e428e81530a6531a663483729a2f35d468b8d7a9897040c6254d178996363268ac79d1d5d344e228847e9a23118476b4d0f88a610bc23f4d018206432267ec431202d33e66448f8f257933de2db842f260d33d62da8431213924e649c923099e7134c6b74cf1a932054490c4cefa02a11f2676c043282922e62db88b899d709a47304ce987b6123a673c45d266d1be633786f899bf091473a4c83887e) (ReplayFast.packedGroup 6 0x1344750902d0a0643d42b0854b1d7a37fca348e308c43075c75983851a920d9414e8e890ee609a400f804b010a1ef43dd8ff123a63b043108dff1dd6137c3e5462183ae3acc1b2829d1d120e146a4801f009609a43b980850f761ef47f8834f0452188475c870721fe1f2e3e58ea08ee7073487a8dfe86cb075c75984e903ae3acc1c28d4904d21dcc316890702420d946d847738c5a13448d48ea0870b016c097829f1cb9075e1c28db1007602cc09690db1d721bcc6558d4900b6075c26380a7053640e447487731c063a220ebc05b025a00ec13586470c3619d4448888f1fe23e743e58ea109c2029c052829b1d1220c488c81d699570e146d8812d0166436c75c86f3007609ac00f84db25da22447f88075057241b21c2c0e7195639646a4804b09b6048496f83849cb3016c09784eb006a029c14d8e89207223a48948e039d8238c48578dfe83af37fc0eb8e309b87140c6ec4d5189ae3ab268dce971a1b13247564d0b899e3ab2684c6410de2099426a91a111223f4430c8c2f26c6008473582911a91341e13c8d488967471475e86411d1209d473583951d721bb427584e51d2e3a8475684b30ce1341613a8e6a8d2b37fc34a889085530aa48068d039b62224c6ff4cfb87c61d72406c219042e164c4064cf7801e002c0df4cef806645c2402c62120ea20143574ceb88763eac3b6458988a653742c491a299c34bd483c4cd782ae1d02669c45320ed33462179016999f09e48f54ccd88be4962664c42b22410d4e00183528503000c1404499805612623adc2790eb5312626a8c4890ef00c443b46db88e61b6a663c4631f150c06277830098eb133c63a4cc58c4e4a021aac3552595100e0018fa885cb100c1724cc3880654821cbc457072d32f601592d299774e64a21492188a24a4224fcff9093d1b5622389208d671b54359449d883a127265cc46f29ed32de0019174996b09cc903427d800609f2088c0031aa101be088806e99530faca09471f8bbe14fc3c24347868e1c7a652c5130a2e2ada650ccef0bd93276204932e993311cc2134c95885e114c2e68cf708fe04749ea4c93885e49d2647c42d181928e622a8a389917145c9864c8783be0fda637c48d1cf131ae1e3847c98330f7460c4c69889e541c9ba4c618f164c8a62fc5d9251130960829066832f3094201819698bb16d4a154c5ba96e11f262cc42f22b2526a62bc5cb0ef1313e15286c5267531362da937c988b16d46e04c3d8ef21bbc2f74c2f89aa4532614ce5929ce39cc1348e62984f1154612d2511f5e41da611c81925c1308621a952a8b1321042c491a4983f10241d94c1d99d639c260dc75113551b6e36d87889833094c8014c1780c601ac8b7490da65624323ebc1270fae17ba60ac01100160372609d2e3041d2eb6008800b1759303e19f83df06ed209e2dc8826981b114c9eb8b26981711c48b04c098312149a603c1051ddd30162388103042d2f6e360850897b311c448d4bad8bb6463407f8218971b1f5c0934b53888617047228b5309012da62f28b679f2e51f49ad4b598b921d1a3dbc7b702452d4e96b889326c12cce2e68b2695ef10c4921847e95af172c2d987b124a12a3e2ec878f08d21e123f4c1d50fd211f24d5c5df0f011dee22a842b0ef5246e2ed91611f320a52460c4550aa122de37186df0c2122ce26b82a8874b0e949c948b1803e09a402592fd049d025e8e98711100222cc3a4408f812e023c00b46718c8a186426586708fc31864025827123fa1f82449c0b3006e3e6240dcf97101b1024102477380b604ac89446c3838e1b0a34bc6970cbe184200dc047003630ba3afcead1bb2047c6a447478b6617b2399d48721764c8233dc51d0b92154a334c5e309ee1b7c28545a18cc20bd44e6825c8b331d7c09a875887af135c9b143b78092072c03f43878c8e012c30d8273003e0e1c12783b7010a0f1476491fa876f186c87443878c8e186c1398fe4870b012c82782a686e3047c8204281807a0a021a9c27b1dd1092e329805923ee469c428416584960d4c1b881650006104420c841f1916321c64787731932136c26a8c13192640e48b98375070e0ed48eb8cae84970d4c1b8866b02ca000c1eb83b7054631840018c991916321c6478c450c36014445b8caf22e63254989824b07090f5e0b2837106a63184335800307ae0a8c55c450f8b6a172c68d43d780b601c4073816506e20d4c6308003082216643b2841f025e44a41b983d71916321c647848118ae191c418834f1fe22da44f18b59112216f48a884a087af000c20f841106e616646438c8f0902315c1a78a8f13c6246c18c94a715ad0ede0b283710b420d4e3a38cb302ca0edc20c841f06a6017c14291c50d9a143c0ee901286a70594449881b19660dc41db83d700060d4c33587330cf6428c33447338006107c208837303d231bc4ca8c13038e315a334c0030e66338465e8d051a0e317c33492cc8e67203400190931122223c7f8902b18b6305460c883118190f5e001841f08220dcc1db866b0ece1ccc1eb88b09127206c659816506e20edc33580030ece104420f889f11260dd477585450e6222c631890a3000632546438c1319263264650801f18d5227e02f82852275224e659816506e2206c4499213076e19ac00190a3192a321c64983871de9224e1db85431126400409d8c6f191e)) (q (ReplayFast.packedGroup 6 0xe643588eb903ae3af4762918b225e38da0c8c0411d2e135c0c8883a81f303e4180d0b71d4103e66568069050239ac1458e890cb64f9407c813b00823a5c75684d7004201c402688b3055236c43af803701061ef40ec8496851f20ec1398802849b0c046a4407f823e010474b84d705ea3af403f81d7a6c61bbc3d041918f7a3f441eb40f9995a32bc1398e6b007a3be4a8f82f106c23eca03fc6b11d7101060c8804109d63522020c04100fe43d4759407f80823ab403f854323d239aa03fc07f1cee0a3c750864504ee007c1b88dd900ca0d4a03fc07f0f7e22541388191098e010407c8ec10c2e47ea03fc191098e01c403f8e6b054e3ab40eb875e80ff093403f8040849b09c43238191098e010474483871cd609341c28db105a64a347609151111e40ac263905909ba3a82126c6470322131c02087bf112a454412643858096131c72c4353808200fc656835304f209dc744827d1cd50d4e1478ea10c8a06442638041195a0d4c75e866105ea444413d8e6b003e3ab41b88dd9070a04640908db11126086c8429070870b007c95c4353851e3a8402680410a863ab466091cf0c2a36c48058eb8851f13740c8428384ca4442126c0f91d81091e3798eac842b471475e4191a37a010203fc28f0c7622b2020c07f1d66010474482470322099413c827504de35247358e77006a40e4677863b23be08f411f805f05a2101c8dd9392832306447508247042a38c402b824d00823a2403f8eb31bfe0a0c7608ccf215e352473b91c51d7a33047564283848e064475080411d1201fc7598dff207215046a491df09a6310497f8e6a848f064475080411d1201fc7598dff098e13ac6a48279009a216210ac0411d1201fc759824d048e341410a424d80fe3acc30d86171cd62d44760421583223a840208e8900fe3acc6ff82471cd620c440487bf042a3b0481c8d4909a6310210ac0411d1201fc7598dff048e39ac4188ff11122064475082151a164542123c1911d420104744807f1d6637fc6678d49052245920c8c21500823a2403f8eb31bfe32b465784dd032239ac1a991df1cee150429d853504de3b0430b90af1c623b1c32f913d1d7a38146ec80511d5a093437888968323137410a80411d1201fc7598dff0052186c41882751fe222440c88d4920723b0433982471c6242bc0e48e771066199c1429298848f3b1c32f877283230104744807f1d66064473b8cab070d06460208e891bfe01fc759883110121efc8f18e31032220ea10ac0411d1201fc7598dff195a191432386411d4239dc75e84dd06a6478c82391c505ea39ac718854b1a923f5c4188049038e04dc1bf930a808301fc759804100eb19144408ea0808301fc7598dff195a32bc10a8e770506091c6a48075003a39ac020863b23260d4c13e8edf047a3a8403280691b620b242698dd91c62168408d81c7070901d610a8e770506091c6a4807f1d66186c13b84a922223af428d807509ba3a84756804d1981146e03f8eb30506091c58c4075842a39dc14182471a9212a48888ebd00fe3acc13b80751b62412475c86930dda186c6ff802910a222447f89105211a08a43878ec1069618dc39b44a980fe3acc13b8dff005201940368dd91d420dc47564247806a13ac0f3917080eb085473b82831bfe12a476090391a9232ac03a86c3229638c46ec9449048d12a610a8e77050601fc7598dff211a20043ee84a90a36352401a89068a37131c14184d31d42450c7e79047222a38c2254cdff211a3fc4448807f1c7e3aca10ac07f1d6637fc10a8e6b04d6380c28d8d49009612a401d8db10d6e397476046b7895200ec6d882151cd601fc759826b1c06146c6a4804b1cb201d62a0807f1d66186c6ff80290f7a1efc7f8889500ea41d433a82b91d721bac35b4e5da11a20243df8e59896a3ab2254c2151cd601fc759826b1c06146c6a4861b1bfe12a47608ff7211912a603f8eb304d637fc01486370a8212a426e8ead1d42075c1b88dd88a3737fc014803509d640e414d917703ce459405485a71d82376471880451b624234057851a9c0701fc7598cab1a9200d414d8906995701fc0c88eb2842b01fc7598041051e08544838b1983223522483c4c703ce02a40308ead099e3a8210ac07f1d6608541388d4909d63fca10ac0410c760a3c11e8cad047e32dc9348eb91dbe36c48f08ec100fe3acc6ff82151a9213ac876832316323ab210ac6170096008c33b9181111e22541bf8f9d0f7e0934042808322960b7c0e281c70232376471882150371220632386411cee3af403682832221216642c8c408ee73af42fdc6f11d59137e7568c751bb10d9682c8e768323136c756407f86ca18b4274807f1a924c6c440407f9bfe0d947568dd900fe06448da91c6870b40fc75e41918c5a46a203fc11f003a011c132829d05260a1c7448e6b1cee1dcc1a7807f0f7a06447f88e31045242dc2fd8ea106e313441b8436586ca019473b890707090d961b283859cd613a47f943659bfe0d948898e7686cb0e146a4826919563a8426f902d0a06152c75e8ead0c9a0d940968db1100a3ae48e6829d1d1242b42b08e30995700a47568653070a3524134836509a24802483c3851a9209a400f862d0016018c71884e921ea439c2548dff1d8214bc0e38621826e1f6a1b2c1d71d660e146a4826906ca0a747448621098e) (q (ReplayFast.packedGroup 6 0x181c7f4825d056e2732064c0c91a9203e40c88eac832b18d416a926904760034005836306b6234c7f4860b056e273412d419180fe3acc13b8e6b04e239dc13281910de21bcc75e8eb90506002c934419183223a8403f8eb300823a5c0108671032a22420c8c07f1d6609e4744807504ee39ac1388e7704ca010474b8619195a32bc03691ab05060b6c75e86791b6103e60208e9700fe3acc30c819103ae3a8407c88810ced03e60208e9701923524010807f1d6603e444841d780823a5c0648d4900fe1ffc75941918192352403f8eb300823a5c0eb81910ffe3a820ebcead00823a5c0648d49004201fc75987bd032b3f4481441919d5a3a240208e9701923524010807f1d661864616875b1bb238c42818ebd0c821bc45498db10192352403f8eb300823a5c2b090471cee224c3f081cd1bfd01d603f80751d6503260648195157103260ca807f1d6606447508645019239dc0208e9704fe0a247358e8903ae4ca4769869483af38c402b807f1d6601047738e96832b064475080c91cee01fc75980411d2e075c73582751d12471487e8ebd1b6245dc0ca41d783223a840648e77006601fc75980411d2e471487e888d1d7a36c40cacdd91d5a1bc463e4191819239dc87e8285230e41bc17882df1f9e0dfc333917f1bb2411c2a5805f00fe3acc44f85611bfe38c409b804f03223a243b181c9068a065400b87df00663fc44188e6a832343f46d880af00823a5c01390ed02321e9a064c07f1d6603247358033032209941378e8903ae3a84030863883af010474b80c91cd601fc7598191072a3ae40eb8db10c02213c815826f1d1245dc26f41d780fe3acc0c8826f0b4e3a220c8c1911d7203240dcc3951cd506460648e6b00fe3acc32380411d2e18640c8867511223f443008db103723a84148813121a506e60208e9700fe3acc32386191dda064603f82471d65032603f8eb304d6064444880c8832301fc75980411d2e00b407ccfd120523ab2064c0411c763a5a041c0411d2e01fc759826b1c7901fe0208e9700fe39dc0418d4901f203240eb8e6b032237fc12081e1037244e4055806102623a846d8905921c60e6a0dcc07f1cee075c73580831a92010474b84e703723ab2120c1d71cd601fc73b8e8904ce020c6a481911bfe00c406480f909de43148df8e30832301fc73b81d71cd6032407c80831a92010474b82411d12099c8968801205613bc0c8824c848301fc06480f90106352427790ab22ee1a3c38083171c0a2cba0ebc0c901f2020c6a480411d2e18bc01990d91d4213bc0eb8dff0482079c05680a90d1a3b0402d86550d9e3764140c5471d7909060418d49223638c427780c900fe39dc74483b907022e2a0ebc0831a92446c71884ef2416032407c807f1cee47640f18e89077202ac1c0899d153e0f4c18f8b7e8193032407cc083053e3522064c4c7019239ac31780f921ae3a8207cc0411a35032607c8e89098e010474b80c90323010474b802d00fe39dc13380831a92018432c90b7227642fc7188dff1d82072409b85310fb503e626380831a9201fc15090ab0d1e03e473587010b4e45dc18b8707064638146d88eb9057a2b4a07cc0831a920a840208e970c5e46a4064cd0d1d41020e0208e971aa2020c744807f1cee010474b80c91cd60a7475680f91d7a06448d481b984823a820c8c07f1cee193413480411d2e189c01086290c563ae476083d70d26213c42b88870f5e1c9411440f981063a2403f8e77019239ac756829d00823a5c380868f07ae138c3e5884e8193020c744862f052e46a475080831d1247646ff82970c5e01fc73b804b00823a5c94e8db11d5a04842fe8ebd20b2219c42d86eb0dde3f4434786891d723b14367860d091a3dfc760408380fe39dc02580411d2e008413680f9010620543df885f010a072c71890b70499020e03f8e7704da012c0208e970042020c42788570f8202140e58e31216e1f2a041c07f1cee09b40208e970042020c71888790929020e18081911cd601fc73b826d0096010474b802110d6481487b8e3105be0dfc0eb88610f82032404280831bfe071408c803d02760a0484481b8850301c43af41d780fe0d920c8c1910f7a3f440eb8eac849b416475041d780820f5c74b419180fe39dc02580411d2e03e4136802100e220ec0418e311d5a0aa43af40f98082354474b407f850e01fa064c4cd188101fe03f8dff00823a5c07c8d491d5a135c12681d71d1232d473581910056444c94e8dd91b62011c05780810f7a1f1465e80c8849b444c3af41d781f235241458e310092010474b84d7032201fc6ff802b01021ef47e886cf1d82075c6d8910907ae39aa0ebc0411d2e0e6c2498e6b0a5e0da435f419181f2352403f8dff039a071c744828b1c6103e60208e9700fe37fc0158cad0806017c73592c105be03e46d891131bb202bc756811d238a3af40c880cb057a3ae465384c709ce43ec75041918c4e1f243e3889d10a61abc1cd8eb9098e329a07cd1131bb23ab407c8ea109ce43f207cc07f1bfe196c07c84ef217e3b0207cc0411d2e1324367884f2056443410a407f849a3ab40208e97195a01c401084d701f238c4024807f1cd6476414091f11d12019476081cb0ebe188c04087bd1fa2125203fc0f91c62010474b8ead09ae01c432d8cad195e064474491131bb21d7c03f825d073e) (ReplayFast.packedGroup 6 0x189c125425583e20f74116833f026a441c12a944b27bd1cee39d8df2911b10c434e92bc8e370ebc38d94f891131a74589408388e20ab422488870106085c087918d291a3e5a041c19902ba020a443c4492aa90e8e44c83a29103425c45248799f864942433c0d10b2a26dc8c6814690cb1e34943485f88e633b23a5c74b2555216613c950290af31e442b94a085a30b2416884268f7317343dc8b3290af18bca384853879e2dd20dfc1bf197604ec89547678ece4012300c5c10c011dbe2dc87290edd21460a89202909f11bc3c59414907747bc3d2912a86cb111c1b2483388922da2418c4f92915205643e88850d3a45e22ccd3a90b312036a3c809890070f249cf46a98b6a114c47c8af726fa210430e86a911a231c493787110c922222259c4b311091db621d84610b6a17bc808887b10fa23447c993551b821db438886490c3a1aa444447ff8b860c020dcc43103711f7e64a91348fb7091478347cba4ee096c03490a48f9335dc6198cc686cb17047228481006e02ce236836501664582145d47b1f5a49ac0b4859501a246341458413028e26da3e3d4e111991f1622a8f8924991ef621e8a388f5f013c07887a78fda07ee21e85bd290e07ec09b8023229d1e8619f83dd28150af615e88f88f3f4384aa9478188de1d542f1477388de52b23b1c6df0e3d1b6e3aa86da8d5f02dc00b45e38bc61aba10fc5e12562087a3afcd4d06463b8a3adc20308124a9239cc6ab19d51cde64e82028e1f178429085c303de08647cb881b256210648a046f782e24222361c755285213ec2b446b7a8f64222357c7850f121b643ce41a58a5206b40b08de28337066c0d290e08d2b203433cc0ff230919de233941c842f11c408782168ceb03fc951467188862da2323c46d1cbd19162da85ec8c773f8488e46398886119c5b3463780c2467a310c4670516465a30dd46f0d0d185e86485031d9918062248f8501a2120406c8bd88bf7061460344e78ee20dfc27345a78eba00622d0c4a50946002c51b458d806a0184052454982ba26da2a3c1530fd1146e2e084491f0a224c24044e78eba1d1400c44df867e0f7c93844dd8bb612d62e085f88967212c47c44a9887e415224cc38b1161125e2f19426892b1154152842d1845124e79a8d8d04da3c62203c4071e9e13347b1440789b2134c79f44038b863f842a443d790ca271a1d2c45724bd0e7e9288533119a163441f8746873739ec74084cb1cf90e66218938328550e561ca83c507922d821cac999078226921c3c06720590e160ae90e08703550c5bb437184ce02221b2c5db03620a521b1ccf720850d6e09882b301790d4e00b817902fe0344aab43018892081216dc4131f810af6424883f1082234422a85cb0b6a30f406442a985520af44ad815713510af60a7815313fd0aa64f1899502a22d92095c12b28e9015602a90f8852f07fc10084090517164c14a428989ca45ba141c5c1226500a60148620850316fc2c1427f80864c8a13ec2a5296909760718132849b355c7838edd04d235b2123ceb504d639e2120c2671e3108ee79a8f0704d63b7211cc70b1851085635586f683af117c64541cd88be16d464541b98b9a30320cac5171fdd06462da8fdd24a103e62228134819316d457b407f9f1a2344a86924726a901d691d915d0f0101b611993c0808304dc027879e8057013c05787a6803301fc75980411d2e006426a8eac8033010474b807f1d6600646a48ead00561ef47e88738805701d4744807f0082006406484f11d5a3a5c6a4802100da3acc616875b1bb238c407c804b1cee199c17993e50056342475e40f980fe010400c8d4900ea3a2474b8eb30eb638c4010806d1d5a30b46ec8085096a0734681407580fe010400c8e971a9200847598075112202b67e8930880eb01fc02080751d2e01b48e18eb28107318c14a402b808e370a00cc06d00823a5c03f8eb30c32020c75c8ead0de602b433a8c2f1bca223c00c802b005a36c47ce8dff1cd604c416982911daa21dc1b38e311d1237840f18ecb1ced02b603f8eb30c8e190410a8e7681070e5473580ad1d7a471473b80830192139412640ad80823a5c1ca8e6b00da032403f8eb30c3219040568675111e40ac7568de51b6239046ec910d09ca3a82056c07f0bf63aca036c0c900fe3acc0368eb9015a3af407c8d490bf6064207cc0f91cee099403f8eb3195a32bc13c82771d120654735419180da3ae407c8e770192099403f8eb300823a5c02f81911cd609d474484e503ce3a84756888b1b620e6c63e884f1bb240ac1799147074a015c718419180da0e5475c40f980fe03e475940ad80fe3acc0568e7701f309c413581b91a9102b6132807f1d6632b465780f9032a471473582771a9101b613280c900823a5c03f8eb30c3201b473b827104d609bc6a48e6b1d1200cc05681e709ca220c7608ea11d5a37643798c7518fa216c6d88fd105a6427c24c83671bfd01b606480411d2e01fc759861901f201b403a8e6b04ee352402f91c503ce222c75e8db11d5a1bb4549406d819203e413280411d2e01fc7598619195a01b48888ebd0c821bb413e80391b6230dc30040f980fe3acc74484b31a0d01b6132807f1d66010474b8cad195e0044005806500be01b46ec8d491d4209e4744919301f20b4c1648db10b420a0430040f9a32608e411e835b0c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc15c84c702fa380425c8ea300ae216c1aa86bf1d85015e2a584af0962193c02b877686ab3f447f886cf06aa3a648f48e6c872b17a41ca46f78efa14221a9c5dd06a51b2e3b282ad193101be0378940872b1e741ca46c3889212022abc5cd2ae914a65428a25188e2b121a9c59d0ad106de0db81468603087c1f98e7e828f177c361406f80de15bc0a3806f0b864d643b884490bd2152c9bc816309020c041a9804509820e543ce86eb0db250ec1f9821f1d0a39f432584b710ba228c365869305b23a0a1cad0210aae087e10f839517090e6644f8a6880df051c224806f0a520efc37b8399061616d444b943b1126298c1d480ef163e0f0458a48978b6a2cac44b85ed0b9a294a44bc87b1f1a2ccc52b4893808633b40b490a708260b3a1ccc06f028e17a43ce839926823abc28b88928def14a403781470b6a1ffc18586f72876225c10fc395043d225ea1d86d90bd233b418e844d219e36ec69146f78b6a1bdca1d8ced063a113469192c301de2c8a0d7c1b7035e005a3ffc5e91a2a1f0628b8bec8eef00642b18e328a5301bc29483410b6a17b42e68a628aaf4084aa845298eee1afc16385290aae3aaa294c777058e1afc0a385e90a523a1c3ce943b07e51dde037814708921ddc0b487ff0f8212ec2f4934111272ce40dc8a608fff1ddc0b4814708920e643e0c0430db233b48538c1b08261d3435982351ab20dea3bbc1470eee0e6425d8bec8eef010ca1d94311d150e662f4879d054e3aba10fc9a1079e2d52037c06f028e3374064cb6f135e256c5f0406f976a051c66e84750bd206943bb8399278a178c676942f0e9a1e7407288b7043e08d42da87c108a24df403780c88f832c7c1e4898c8733051c3bb81a5176a11d42f484bb278a178c676942f0e9a1e742da8ba501ca113c45b821f046a0e6495a806f8e421a8c037477788ea177c22494290eaa39a412a81b50e3338844ff46f7934a2d844ad8bba8a5340841f98f38858f2d843948bba843f034406c9089043d0a9e28b8bb280df11249b682dd11360abc9e7829b00de4f720a3c5290ade14a415381470b6a0b1c7348d3726f217b4442884b126624044758cd312390b1e2da82c68a5314a415381470b6a152cacb92a71a6e17b443d887d110a3e4c425890112a22344937889d126514a62b682a7028e07bc2ba85e90b6a0b1c83289510a520bfc47e45298b6a0b1c7348d370bda240443d88d112a23e34489873d097254349378305830a0c12163c9510b9617b4442884b126623ac7bc8928854f11241538203054e039c2f48797028e0b1c290c6bf1d860e7e4a2872912390a9e153806708924d6c2f4858709720a9a163c1470b6a0b1c1cf42a781ce051c2da82a7112e0e7e69b85ed10f63e3448083a925de24d2163c8b312850a9e15380e70bd2051c2da85870a421ffc1cf82c70e7a357a1cfc951118224ca153c0e7028e15b42ba87190dee0b1c153839f0a52177444c8932854f039c0a3856d0e321bdc16380d901a2131c2f487970892152c15384810eee16542c994d2858f051c0c288b5058d1dde489810f0eed0a9e44993dd1d4638cc02d80651a9639e43299057117e218474587c106ce0a9c73646f788921bdc0ff439f91da251c48f8153073d1bde2b686f7028e05241cf88fd923a2b5c4a2439f928e0e7c48f46f7889207fc0a3856d0e32039c18085950b261bdc3bb873d0ad20614163c2c712011dde69b85ed10f61ddc4a88461118223f237bc1610ded27fe19f83bc92272544460918f12251dde7c688d104221ddc481485990b2124a4f1cb8d0be1127e9b2849e9367000ca2a49a99e8231246798f3a933b115422f8b16916b034445a49958a262f424adc153073d101e2038d16920f36146f5811b1b9523362d2946c916b036495840bd8b2e02f244cc5690e7a2302418d251119e212c1c7458b8856162a0cec1a7033906b606893e6828f2fc40a381ad08c217a444c93790b6a20c244cc5b508c211242f488990b86058c9ac848106a615b42ee84c10aa2149c39e8185255d226623085e91063154476b852725861cf4360818501ce433c8af4147835a173444381471f5a159493585b50b26165c068801709823fec9a145578a2615d45d441478b6a051a182c6c122bd051e0d6814708c217342a585ed1dae21ec43e88851f26212c44e41478892080c2da888708c2226459992ef2a1a2c8c0738185055a20c42ee85511dae1cf4360915f0982155c00b815d0902051c2cb8413068a0c14a4f4529889216542948301090203640bf489d91a24d5462e953d09361c4430e9349116922663fb8f9308e32ebc9288b5a835b06b453141b385fe28f20d6c471035a233444c81b3255a0fcc2f487971d1626641e48b54913306b495688cd0bd20d2c1f9834b0f2e1afc7458ec3079e22720d6cbc9035a11c6224816326b2422444c41ad835a06cc5b041ad95ae2eea087c5e108e23e5c14a81ad021d234e2d98a5c916716d4952844d254e068c2f088871165233644b8a62916706947d6926b0b2a034400b806729a615421c6c2450719229691d915d222d227e3948a46833b067400b489d8e5226ca44cd3590e1d06ce0d2947b291242240d992b120be20c235bc1a50d6d225e4438895a54a104c95381a3021626dc2a4927c9123004c005817e911f2ccc0778d2c8c4f00c45b9424b805a) (ReplayFast.packedGroup 6 0x14c16980d12922461c27b850681a3015c1908319008e39b4367824709721ffc18240538bba52cc0f78319064241fc2fe844100a60b740018427040e034445f9187075a0eac2ce4207915a4c7a068c1ef0006109c936907f01a226cc0368207098245ba068c23f26b200cc249852880a70c8403940458bba015c18c8047088211a48108785114a1b7c29f80452ac208d4029805706323054a3a8321008e319463d875680a7011c36f85dd00ae11a43c2853f08820c648109561046a184c1a580570642014a022c04700ae11a48108319114a1d94047832108820ae42a581ef084e23f406c80d1045655bc02284c1091e07bc637835d06be4de475186cf1d86194c70084b7098e0d5442d422b80ae0c64023902108d21104ab0408f882a08ac16582af0836011c02b83210882123c6d986cf1bb6046c6a581e103b649f4047422b85920b3416582b100ae0c8418c8047118222741a5822b20fe1ba42fe865d198e3aec02986151d6908ae1a582c905960ac420a80570642011c810871f0c26014e15c854b1b6639b43678025098e12e41158ea3100240ac02948fd80ae0c840238fcb144a1b3a460c8bf2042524244ec2c900ae0c8418c8047113a41fc2fe89771cda091c47e47578ffe1d5a44ec41500ae0c6402384412042558211dc24d06fa08ea446c351252d011e02b8307008d0c162da830490c316d4489469b8eaa331a2cec8bf22be472c888907f23e514f61678d7689632b445678e75150d0c166d185ef10f63e34468889d0f722a2491c950d24de1cf418240858bbe50a2023c05706420214258805b0d3614f402384b90bba015c246859d111a4d7484a87c112f647fc430488d80b614f4aa687c110c339c4aa48e7e8b3b0214258869b00e2039c2b4c7ff13c512c634d80850a7a177402b85e9091a121c25888570f2514f62ee9277255a108a258c057091a0214023869b0bd21ffc73f8793098e152c69f84b91d3601342588861102e098c73884c30ca6446400c85631c51021602b832100ae319402384b90a121a6c2ba856909de14f402e954d0b6a12348e289ab010914f625c8db90a7915a625c8c650b3a14242ee85e90c7a123416987930efa1b8c2da856927ca31e4042c7ff010914f60a38a288847461c71080652129098e7108f04841b51849ae80aa808f1a6c02b8321090e1234023826328c216c410688c10642123469f856f0d1e3a9473f8279094a14f4747420d8d36011c02b848d0642121c131946101ce1a3c49c8e7f1d4a34fc13c85b5111a072c03c820d1441098e2ee868f00ae4d74a3e829513fe4ab4055825b294232942b082631571011e2ee869b00ae0c84347848d0a9652cc02380ab118207740f18e291bf2108c516d1c52961108e7528e7f1ce225ec21148c180ae0c8449c47578b6a021654387b91455011e24683210d1e18f416990a3194a3a9416c8ea70c2a398415c8d3f20c2089c40487bf1baa011c2da8757038a021446084908eaf1a3c31e82d3214616d46528d3f111a01e455c469b8632015a0a3c5dd144a1424283859d0ad2051c3ab869a94531774284859d21be15a2512c4b922dd287632e905c93ff1774a5e49aba2d2216642c826f289d216673182671ce5090601a8d94847708ec120826f04ea3b42249c49310b235b41388f068483090477d497b9d4a39fc1378e7092ef319402b48fd8ffe23f24b4c6051b7924ee73f8d3f04da39c2489c89d0f7224ec2ab48fd8b6a2274460c7b91505202e0f9880a917f3f5c93b923b04b64574a1b489f8ac245ba34dc69b0dd122765168a1d1cea28a2446c9690f7225823d1d54b0b6205fa294c5b50ffe22343d185288b5716aca368164912f145c59c488d8a5225a44ad8a7c8f471e8c4bb8e7512f51ffe28b8abe8f47256c54b8e7515351d3658a8b4102ae27722f8c21f07e6374a02bc057176901be44b932680af25042f4805700de1ffc2f887970ada227a2f8c5dd088a1b640218ced183650a418e89ab08261d3435982350e5e0dec1ba816f07ed14862f49340829b11542278a5080df223403787df14c501be44e830b1182223403792ad085e373c23f406fa55a23042f48797111a16dc42187ed120a030c0608f7b109220fc44e806f0a9622fc2f8814d0a26148408e84b91bb63a8c18e927700a639e442d80590f45230644e827f00ad22fe9a28be2913b3f6c44e48b588aa11445a648b394722fc244ec88d085e2274442884b1a262cea451c44f08a22c7a44ec7c10be122360378a0a90bb1d541dc46db8bbe1b6a325cb7d10ba2fe202bc0570ada192a02bc88d00ae24ca446c06f00ae22742da89010b9a17b443e8885109623dc446891c80af17a402b864b2ad63abc3cb856f28760c0244fd56b1d5d227644e864b0bd21e5c2b78892913b015c36c938f112f158c8754893a55a0fcc10f8e8a90bb547450c464b80de2f845b787f3141514864ca85210c951e6e7d3847e8c9740749ca45218b9616d4424883f0bde144c7d389fc84c73a6c75284cb09a63a3c01a8d3e80af015c8198262895f00d48ce42638ada1b3a029c4b120b212bc0298e790c96376c1318ebe80af015c81985208eef13ec2ad46cf92723aba327c64f0d9e132c66d46cf9d3a136469e464f9d1a3a442698d3a80af015c2ba85e90f3a3abc289851717ad0e5628b8a7280af0e542f495970f36)) (q (ReplayFast.packedGroup 6 0x4ab44d78bb527d204745da8043141603ac12390150bfa041473485e90f2e0ca45cc8b3d286a0fdc3ed8ac2823b2ed44d78a0b090a010c5da88b5135e31642b68be0808726bc0758bb5086216d4a1d811d1146282c9f48c210086173465040438db2290c95a80430d463a2c386829d07ed03ae5da82470456124c075853f0a52155a075c22b092603ac5da4493848e124c5da822b075a17a44d7878127d215b4258ca0b18b22f82115c9af0b6a2ed4123822b1cd2432430a853f0aae172c25b84b08c2b2ed41158e69114643242da940d0d823b5c5f845fd932a250a12ac44504a917c63e089408a93003c3cf436382ce15220edc1db06c5065e1e78196841b437410645ab86da26ca0dbc5a5036d0f5e23b83d68953118c25444e78a96139a147c01f051d0536229814c8b1b01145f244e189c21632095c05b025516762358c1885330a6486c4585885e316a2b4c4531825159e0e2896a8aaf2f442888bee8a7f2cbc2888b388a53172c258851114c24b9c50444b78a222e5450483c9085e4c72258cbcd13fa126621787c4845704141154493979e14445f640eb94c616d40758bf0890b4ab49f443ad88a2114c51e43ab88a211542298a3e81d71154075435f8b6e10bc650435daac608ac08ec5e90f020d7c08e932281d74b0c76b80e701d5091e1238b3a860316dc4ed42478b6a12142da83ab08ba091c1ae8f570bde21ec7c6820f030a155c07387b906022f248088a1f0d820b8c39e893322be39c4194918686030d741804147897236e40a3435d86ba0eb42e68453092616d42f7887b110a3e34425820f030a263499f845320ee126c1df8b1f0ee62c52249c5b506ba12161d685cd0bde108e9ab888487eb04dc01543ad848e298a1aec5e90f020eac2da835c8757091c52b435d8b9a17bc43d8f8d134a407c5c24247848e0d74ab184310b6a22ca1afc475020a0d7a1aec35d16550d7e36c8567092d0d7612385b50bd2041473495630f2e2f2422f90110d8237ac2848fd705c63c521aac3c915d1091e9568246860b1144a6e41a5834a224a180cbc51cea2f2217cc42d118906962f081a505f2034c06686792562086217cc5e1034a09ec34a92b10cf202f213dc44702e207fa123c11d1d5d08ee5f682bd17e108ae0228332817b3e5c20a80bd1035083683f8696830713643f0411d808a17a41998585008a0cb413283330e161c0c384821f07e6060c08e80e106023a047418e851b421854402820d04f6396a08ec5dd008a0ccc381818320d23ddc1f9821f023a0cb4132870b0bd24eb43cb8409092e41ac29f8613041b3a0473f8e85293a39ba0c1c3f3043e0114196826506661c2c38187090dd6060c07083011d023a0c7428da10c8220146f28e5b212239ea0c1c11d09fa011419987030b5607bca9c80c8823b011419985e90b0a011419987030a123f5ca06821f07e617c47378e7f1d0a0b8c9ca8914823701f467840eb8d825032068c46319d10116022894081471b1463f408f8bba50a453f88b680af194424c404580ae0c1c02240479b0a39540e38e1a808b015c18c80450bba023c075820d00b612e4023935d2129011e02b8319011e03ac10684ef00ae023c075805b0632028c2d88047008a55349569277023a060c190811b01a103ae07580570456023c889935d0b62039c02280470306091a115c05701d64d7404780e7008a011c0c18321063208ec11583e324ee3ad46a582711cf108ae2ee8423092503ae04780e700ae0114023818301d6444c11585b1048f0c8418c8cb11a9639e411d826d18f63a2c164951f090a044211dc7ff10c108ae02b8321063203ac0479113008a011c0c1844108ce047495689ff091e0fd411980d10f82081e60e8d3e81d7023c02b8045008e060c1908319088203ac11590631962352c10381211b6508ae075808f00ae0114023818306420c642208467255a27fc247927707ea08cc61480d193960342103c0e71966352c75a886104e209e473c8e8b24ee0be44e640eb80ae011c18c808f023a177419084230d9e03ac25c84f10ada47a4614411da1624ab435b83f4811f015c1908045008e142425c86ce808b015c19080450aea0472022c05706320c840238441011e0114a229030808b023c02280570632388419080e7008e081c038805b2a9a08ec2b44207808a015c18c8e210a06081c0478057008e551a047c04500ae0c6471083210a06023c818820700b655342da87c1276e0342103c05706420c6410384f10ada47a46148aad01a1081e02b8321023b011c367408f80ae121402283191c420c842ee8047088240843c2808f07ea08d408e86fb2202081c02d8883111600c4912420798f603aa08ec04700ae0c6419080eb02371f049db40eb8ffe3aba047c4690ec501ce231876680a703ac07487aa808b01140238057064215d4367404580ae0c8418c804520fe17f4029807305a63054a3a91111852081a039c05706320c84022907f0bfa01cc2338463090a22fc02b83210632011c74586cf1bb63ad473c8db3097209bc08e830480e7015c190804520fe0c64023844100e6123c6588ddb1b6632dc11f811b0066352a039c05706420114047844100e60b72103c5b501a31ffc258405380ae0c64190804520fe17f42ee94b300a6118c45f88fd05a60342029c0570bba52cc18c8321008a41fc2fe808f008e) (ReplayFast.packedGroup 6 0x545413d41b38a5208b40d881ef06ba1d9402184710802297c52985b514c2215443e88851f26212c3b4901d036628ba200c52900862f942da8401181114a653184710c8215b443d8f8d2666117443e8f930a5115b62da885488e3188411642c38d561da484b82c28803114c5da422d8b6a010c1168be50802215443d887d110a3e347c9884b0cc21da42b68a4314a628bc80e8471061228ea2b6c85510f63e341ae85e9268215b2200cbe50b6a215443e8f9314c61004294cbed16761da41838afe845b010c1168be5097716d42944153897627940a98a048977053c0a88b6a845b528c1ae41b1941616d4021835d17ca215425d8485045a21f40d8887d1f262bfc7db8bec8d2b2ecc3b48aec845b121425d827f06b906c619f81b1088a08b225dc5b5008612ec5f2852990aa21ec7c685288cc329846448bb28c431ba41ae456d991210045914529976a322453144bb8b6a010c5f2885510fa1214505837f0f3d12162da80430a522f921aec35d17e111c666483cf097623fa1aec5b50cc20d740218be510aa21ec4689221090a15b43b9885510fa3e4c5f680430bd21da415e8aed0d2a11c22b6c04306ba19845f2885510f62344910856d174a3c447ed8b1a8adb1214330835d00862f9442a887f0fca21f47c9887b11a217a42b68f110ed21a5c3d487690c423f6c569462186320c1c5888915150601dc1e886208d2f0c7c34b456d8bd215b45b687a987b634722b6c467088634645b48bde890b010c1ae866117ca215443d88d1244221f4242856d0ee72e0415e8b948adb3e4c3f681f117da3c443b482bd13ea15b45918aed067e0bfc222800304591216021835d17ca215443d88d1244221f47c9848513da2e547db8f1115c20c1c58d448586ba010c5f2877310aa21f47c9887b11a21214788876910aa21f4294843f07b60cfc57f8307245e276a242c7ed141212147e28441187e2db23b9c85510fa3e4c43d88d1063e2fb478887690d2f0c4c56946618b6a1dcc3204555a442062c2aa435d8b6a2fc483d835d17e112ce46b87b31f750d761ae84b300862f9442a861510f623445318bb524422e5c19586608ce334645f044718d2e11c2259c04317ca215443d88d124422e5c0218be50c2a298c2368bb50ce203221aec35d0f5212cc5f847a986ba1ea23e0c4e7172d180e22f918f107a1cfc3a186028f5724940628ae08f5319042948bb51416215443e887b11a22fc4910879f887e30fc5cb456d8ada27d2294c85510fa1fb429447738c2a298a3b3c18b0e8a3eea38fc44901ae1c7a3b1c3db1bb91bee17e86fa8eaf062c0c488fa8e3f43ac8648cf71c7207fa38cc3f71c491beea7d938e845b3e4c3f693bc836308b43b28445125e0abc237833f03e2501411a8233270a06c49c78719235d1ba62378cec8db706c4875465d8cba1662367c2b309251b26575830516411ade20d840d06ed180e3d48602896712cc9a246a9867e0f74a0c81b126a11a6e839952502fd1a5e23688328d2b4de42c0453f831614fa330c4670bca51f422183db064e203485845558e8a1552310c62103a9101662190e3080918860e98149030a1882320c04317c914062808b848c2b118460445878e864e3225cd221149d0ffe9968bbe84774cb44fc4147a65a2f22021c9af0972161c1ff823b0086161c0a382df0dd61b6c0228bf115fe1aa453141478086416c2c3814707ff10c41ff45dd889e114c52643ff94c62e5c2e684531005051e2c381250bd20ffc3ce902117e211540a38aff0b6a468c5f6423b824a161c2f4879d204208ea2c3c1251769047621785b70b9a114c2f68ca1023a149a2b6cfc516b5155e7c987688a7f01dc1e581d2824b010c7ed8124890b24fc94d8afc824b298c0928045090a17345f68941032a2bfa294ca0b1f8a2dba25ccfdb008512de3739368892711ac82a4485862a010a23ec45514ed0ffe18b804287cf10b44de43a588a631620fdc9c707a242620b1ca2b044228ca0a3c30900850496189804281e7117caaf4043967616d44d780f30086051c0fd89411a9e01140b18469024a2fb4115c5170f8e1da2092c5dd15fa28bc28b94b30c72039c57c89ff024a256c05f827b15b107ee0a380f3008a250457f8bed036b4dcc5054147808603cc0a394a302c72fc40b1894108760a9422f85cb0bba152c8c785ed1dae143c43d887d0d8e1b243568f8d10423e4c5938c450e421c445318467296618e407389ff0c06218c3a480c9074a53441f38ac0828f010c079814682c7011457f4147808a528c4a08bf115fe282c2e592a081e72cec2da8043265a298c4d781b517da489c2e685ed10fa0ffca7880f301e23e4c3f680e708fa1da40c28043036a04642f48bf1172e1d940fd8755010a051c505822b02c511f62da8043265a298c0da8bed0d8a34421aec5b7141506dea518a18836b0cac0214163888607bc0da85870b86058c7789197040a13fc0db90b2836b11a40da42478cc24f92115c325008506d634d83db23961b8c9f241a5a0fe248a075c26524ee123449d404381d608ac02182470bd21e5c0d28909176a08ac45a89af0bba12e41ae81b50b6a2fc476b88990d8223321aecbb5086208ac45a93e908fa16d4424883f268a2fc2115c5e90f022ed41ae83ad135e298c5cb8fff267d04760e48e348087010c075cbb5086216d484e8a628087))) (q (q (ReplayFast.packedGroup 6 0x25604c80eb0bce11d4072843f07d24f8c93c90c9285e1e34198867727f208bc04a8ca921a20a8c1a1946f29fe47542bd873081cb0264075880d04fe039486480e7028103962f48cdd13f2179c23a84471f46039213fc27f013105064998af30db62f12075c0992ac602644498141001223ac00488af087e1634075833f07b622b2075c009063243ac022827f2a9e218c864897101d63aba457d0c9021611d42f3947d0eca51ec9ee957905964c7a456c5c90b6a17b443e922f12bd050643a809911260504004827f11591b6e28b88b88283432408584750bce51f409293dd0db60f6c0a048ad937226149b9895e913727441158ba48b8b08ac50b449d8b8a1272449c80d0012269207dc5111fdd026640686ad01324cb45e480fb2ad2226a04cc6ad101a224c5da80991281228e27389288133119c93c935d17ca17a43c985b70132119c93c83e9064e1c2ca2687cb15a252844d580330ced02660eb84e7013252ac5d2409988ce49e41f483270e16513455287cb0cee026401989aa9127228c44948a586421e4a451ca0b113b119c93c85e91f5a49ac14587930b2652cc8608098912727e45e4828b02d24dac2c98fa31126226e3ae85010031224e22392a5112a104c654832c8db7119c21f85e529660a54a3e810b27ba4c7c2ae8ddd133d1ab600489ae8ceb1d144944603a442266a09cc45f054a10e42db81eb267a3b5c8c7850f10f621f444286c70e8a1ab441b87ed0c0604e40fc45498a264a7a0cfc1050bca4cbc60384090332067c8708549017a26da0d0d32f082a301c99892490db505062f3847528fa43ac67b93c12192111c9bc957302824e2a07dc46d067e4aa41ef81a1264a19d407d480d901a558c4494899885a52fa449d07b17e120364068b3a911700244c6480d901a2dba43ac00911d521c681a919490c7145c4d640e58bc61e74a7d80e4901b250443a886308a211dc62687210516537c406486390c61634228887090c7114421888750b6a218c5f285c9223e282c7c1907b161e09fc586486388a210c423f88430fda11dc83d856f10c62fe450c934b161d21d6228804317ca21c62e48cfc90c709fc19948618012257a42ac451202d20ce3a2922110e24c52406d23329a25092401c5b708aa3e023ffc5b7085e447a3f0c9472442249a3edc8ef24d508b62db8cd082831d940f88141045a109a3e3c4432ab90b06a6582c08f5f063c91f820a841f114c80e884110863e3410887af041d1f1622987ad8b7a468a310c621026509a61348d551dee09c47674065a30e097c03285088817102c8cd47a9801e002c0e1426984d209ac13b8d6084d33c5c1348d8884eb1ea43d6827304ea361a3d6cd6b04ee3cc23d4ced91de609e46a9479f9d06350c7168eb7051e3992035c06b03751d9e7538eb109aa3a4a399d18704c61422395c31b06521aea38fc12f22e614220c9c6a910e2064a366c6cd07651bee0f4809d0afd1b6e049918c8d53173c3b346a383d2026ca8546a18816307a34bc3db067e16b434492d50cae331a34ac0f311a919c65a48ba3048a2b321abcc010eba0d5c00c4155826e0554015453f879214fa162c42d058919862b181e88c8b088455140fb81f6026c9fe81e881cb07c48648475264e0394885865c8c43040400b456da65e301c20a8199033e21d48c6453f88aa3e6a294c2b10d41147e661883689eb022c00b44bb867e5422123c46f2006472c1238788855f0abc92444958e8a2682242c437087a2552238cc07020a305c8be919f22dd0be626e85c10bb64cbc60381052aca102440d848101a6033409d92b1299e1c0c28442c5858a4b7417c43cd879a0f1c7f543cd92da0f344c8440188a231aa1ebc3c713410d069c2934e856716f47c0427b881a0acc9da4205888e4dac0b090e10409095622883c1067633fc17c41b3a30e039c5ed41b187820cec24a41ab8a16142427c84bd27b9052e1fc849307ed03b61eb89a481930fdc9f640c1826e1cca05cc1ef08921b2a004c0b900862f940048b970b6a2154442884b1ef22ed2004c0c906ba11a402181ab01721d940d881f10bce002486490eb28fa4e6467b8f9927824c7c16b8cba8013282c1ae80b9019206ac0218be5036200242da885510fa3e4c7d2872125ca1a8c3f6948702924c8405f80c111363df2060c5b510aa21fc3f289410a7e2b02004c5b510aa21f47c987ed0b920d2c4f6892503d64be49509321290e4b947d28ae1017e0304061814902961a8c30e8721060e226c58d8aa100ee06cc3eb80ed00121eb4a5188af172a1cac352851f09ea377a0d9c51704fe2e520d5c0c901720d743b28043035606cc5f284bb08ea179c38f90eb21923404a3e939919ee55e4116c6fb056d06ae05c804303662f9411681ab27d22ed20d5c5c9035508b605c8b9683674cb40d8c5b501722e5c9138a6281930d04021848517ca0d7411685e70c7203220d5cbb5089e0d7c50540c98ce22dba05cc0b9036206cc20085b500860d745f28855110a212c2238765125e032415986a926e22b0205cc1b1036610042da804301720d740d58be510aa21f47c9833f03de11bc3b2827f0d2a09547da41aba1d619d486481ab21c209ec33c440181720d060218be5176a17245b78645079e0d02064d01d167502e61ae81b30bce06c40f787652192110c31c80c9067e0f6c25480b90db6) (ReplayFast.packedGroup 6 0x3d5a0accfdb0b6a0fec42180498fda05dc178401d86961ab400283e917ca0f7c7ed82df0bd205dc3cb875d1a9600640e28c8703ca38cc70081370092153c00e8ea31f9e39e41c5865104a2203c3ec815902b616dc297825684e32e0c5c385b30a0230c2130c6ad07d205da12cc18f0ad1095e2e482570bda21ec4428f8d10964ddc2cf8b8484af234c2f688851096167c52b4231aa0a1e5a0d4c33f04ae007c9fe41a79fa64f220bbc5e910be4d0206dc4e30a11001612c80051fb61ab42f481a9087e1194247879301b607bc9af816924d6543c11b81e90386158c2b086e50aea445c00c82610d1e1d4449c82ef1ce21f6c7528e7f1d36184c46340db84b200147ed86ad01b605bc2b7857b03d22f94347873f0461036e2f48005035210fc232848f0f2622ac35682591fb609cc06d85df0dca15d442b82610d1e0bac0d390a303d232342d540db8d5a17a42bf84c702ee05b40ec82711df231e417992d50d62196c31582610f3e036c31e890c84e3428ca5093c706c20bd49d1827082ef07a439f87a902ed09ce2f48005035210fc232848f0f2609647ed86ad04622f94373913f0cc2157cac58508835309640028fdb0bd21e747ec81a8846317242da85ed10f621f47c68f9304624ddc55242598d5a0cfc12b846b000a17a419b843f0d2e123c4558793003e137c9fe81e9181e3774a6a8ee304b215ec3968fbd0dc2193c55c94a1076209c67f485a31fbd096619f843f29aa11ac167938b20064644307807305ea168c81340059fb6217c18a8005035108a62d6868c83531ab42f487971a963a2c69181a903d20614114826d04f239e43978eb4845316d4293846108b22a9a0d4c5cd0d5a05b42da85ed110a212c0d4827904e63ad477c8e6c83532ac47d88a7a800b0c54002401f83ea1b3a002c6ad067e11ac42f8fdb0bd21e5c6a58e8b000a05bc2b7857b0dc607a415a8fbd1d32061475184cd0b6a17b443d8f8d0c9209b413c8e791d6a0964a7f868c800b217c2f487971d16352c83286ad09763f6c16f85b5000a06140d482b50afe131c00f8ab104da09c41398e791d6a39b417982f5216e4ecc6ed8ebf1d46204c6d9401f8b6a17b443e87ed10f63e342f98cfd08aa0bc2002ce8b1a9632c41bf834b0d5a07142f481e91c661544214836f06da3b0c7368625003e09cc1478229098e2004403857f0fba20d42a58005213a0f523fac88510961fd499c8baa8feb292c56f8fb116fd167e2cf83fa8ea34d94a10473fa146528403481c304c2003c87746e38a822032324ca210be62aa22cfccf51a45154619f8db7218d0d6e6028c4b0b3e040c049835b231915360ee90ea88e70064714854f1d3502c60f685ed10f63e342308ed70aa24bbca8686930c921cfc2a688391bbe02c441242f1938a240c94d8a3484ef1b8c4da4271996209e413882771d1639e473682f10fe90bbe23986e105de4ea2372c6e50ea2445a3abc75711b908c61188a1a901b3b8c2a183788feb0bac08847db8ac2193a3ebcf731ec6153c72b472f80d24022301c603134d1b8e2a5875d0032125624a89ba8873395479781c91c3507e621c85b703f11b7e0c7896c8c2317c42e485b50bdd034621f80d08b27299c3b48a30893b21f47c9824194e61da451942318ed229ca0cec6d90a1102865f2872f01420cac59d82b70b6a353c4a040a18e5e010c15b8b3b01422fb40ce85b501462fc20cec3e9033a11a493c8a0b1faa0464027419d8aca05a493580cd01a643840ce808b03d1028602182b70e5e025459d80a10b6a01141188941093a173459387f70fda4aac58642318b6a23dc24e8a16814301142f48fad0b2e49ac9f593690142437483f935f0f261cc48a440a1808a49ac6da950f017e1aec7d6859302d24d7c0f783e9087e11a426f8fe706621b8c36f93a90c2253fc11882a31a3e01c40508241111e24dc486876689eb024c27a47c59dca4a82115c22b14e51e9e15288810ed11e6e2e68fa706091cbe5f282b7176a2cec39785cd08622cec22e879b14151cbe021816908ba17342b284310b6a30344a0926b21c2328404581a7077e07a238ec43d0b9a4b0c29385ed1f9a030236dc5130f71181e22e85cd19f90f9e80b822d07cd157605f8898893b145c3dc4301873a4752027c5b708ba173429392c30bda013c078887d1f260c021a1c7c5041d0c067db87a6856f025453142338a2e08ca145c33f088e05a4935819b0d4509fe2da909c82ab16dc22985cd10f621f47c687ed0be608447bd81551209030602780c103f108ce0c787f4812b203404a827f101a02541198b151656119c9ae8be507d20adc18c828b064251343e583010282172423385e72192039c48c88970fae01c442b8a82856f0d0c24e846724f243243c680e7056e2b4a24ec49d113a277224ec46724f20fa421f81f10eca4f8c86480e50f1a50bc213833113ba4de40b4926b0fb6157486090bd29fe0a8a1a1d35d05fb52ac0a042b796961b6c48c427fa65a2caa119c095111505065a2875d00322d343a28b1e81d71c741a44095812a2dba04cc607056d025604c8475265e0252072d0c90bce11d488582fd09064e3a04ac0eb0132337404a80e508ea43249f1942f07d20a2c18c8321088a179c2f4867727f208cc9f9837302821cbca388233045f26ac56041418bce42f49d1938f09fe1272072c80d1769)) (q (ReplayFast.packedGroup 6 0x3f6cab4956501d228520acc3c113e103067ed9565164a2e0c060946682ab4cb44fb4139a65a04e4ab48bb082732f24ab28c07030a20cc5c040a181422862074c049020a4cbc603844d030a286409c8841106603a44e8413991a221bc62b867b0d8236fa074c43313b627d44f683c11189030ea558947124e1a543f040c195de03cc5c140a78f5236747f180e281431d144f8405388760852024cfdb01290016024834b000a0ada024c04900a64cd43564049800a012459d8aff176a1e6c50540498b6a1ab41f4843f00a6001459d845d02de149c0c280a10af6012435181650126022c209841b083a30ecab740a18696001405085c90bda21f47c98b3b08ba353c356843f00a64d7c29781c5014e46ec3908dc10e3a23c2053c45d0e3a029a029c34b000a025453185b501d2030c1a580051676117402980a10b921ab42f68527110a063c42580c119ea27e2060c0c117020c1457440e98b6a0d2c0028b3b0142030c2e485ed1a9e2214499884b060a2442061c0e906961ab42da80051676117402980a10a9617a4961852701ce06140c780c302d227c42f4843f1ab635dc64083250656461c37b879281d316d41a586ad07d2001459d845d00a602842a585e92586353c07388f702d23eb402482890afd029e22e85271a9e063c47940538696001405080951676014c99e8885109628cc1828a5706960014050854b012a014c99e887d0fda16dc5198a270292029c35685e9087e0fa406180e9067e118c6418325059e0e749f283b481d317a41a586ad000a02842a580a7012a014c99e887d0fda16dc5198a270292030c43d88d10b9212e43d48cd914ee1e340ad405380a60d2c0028b3b054a117405385b70142152c35685e9267a149c43d887d110a06140c788210fda212c51383050292030c5c283df02722f24237877f19da090c3ce93f50d820b9a029c0051676014c3038af280a707dc1a580050142152c029887d0fda2cec22e85b70a4e061405386ad0bd230e4061c3e90df5029e1a580050142172404a80e9014e030a074c5b7069600140508b3b0d5a11740aa833f07be03a40ac933d0a4e21f444281850fda212c5138305029224cc21f853c82b31d2c9f840e98b6e03a20aac45d0b6e0554293818f125105562db8d4e81d3353c48840c38696001404a8a32814f4a8448040059fb60014531404982ea07a2002c6ad0092001405392551f59001600280a681830f7c14540a78d5a012405380c30182501c0ac40c18b9a16d42f6887d1f261da45e240a7818633d457940499fb60124519804913ae0d2c35681c505be16d4053804901d2114c21e85cd0bda0ea4293887d0fda055406040e992220c4c579404981d23f6c0bb804920f629da024c049062603a40d4cfdb14ad05de42f8176809303a4053804882ef3f6c05380e911fe0c4c2f4879d1fb23b940adc5b5093a17b2074c0e9062e03a4002c311000905662e685ed110a212c7d840e98b6a029c21d85cd0bda21f47c9909d0ed2253c1898bb281870c4c1868004814f0464002830d0b6a030c2e685ed110a212c0538fb10455030e7ed80c30b9603a40ac8177138905660bb87c481d305dc51a40c381d228ca015d50d00564bba053c9d70fbe2bca029d33d16b2275200ed35f1769001600e800500a6030c49986ad02d23eb498f950f218200bc14480a68187014c2da801d0d5a24cc21f83e9018617342f6887d110a23dc3f693211f2607b421e922f25ca0ce419f8911057620f422c892881873f6c480805380a64de4029801d000a3f6c06181590b9a1ab40b7843f07d2542c19f85b50bda21ec7c6815b254215bc18a8be526ee226a0adc5cd0b6a17b443e887b1f1a1ab40b7843f07d2542c19f815b26ee06362b78be482b71fb44e887ab264103a695089c28187294c2e6822a80a7001402980c30d5a05a422385e907d211947d6931f091e430411886e722f9030e0ad85cd0b6a17b443e8f9310f63e34356800500a6030c00e817715e6370439080e90aca079c0618169088e542c94986b7082600cc90491450c0a510419b86dd060503a65f2937704e1030e0b48447067e0f7ca85405382b6173400e80050456014c95083150b89014e0d486ad07d210fc2e685b50bda21f4029922f13ad014e2da8459258603a4293818d0b9a17b443e8f930fda07b416f8339062a275c586843d26424b9435288190186014c15541a988ca1ab41f4843f0b9a16d42f6887d1f2621ec12092a11b821c844f8833f19060dd400181a884831ab4574833f241e542c5878765035108ae57992a113f1056e00e80051fb61ab42f488d302b2111c0b4822b0b922f940ad83e908ca3eb498f8315091e165c86084b70f2508ae2f688731fb6295c18a824082b300747ed8a571466270c950822b0f8a171c432401d99ea1ab400e8169088e11dc0028fdb02b24de423b825682b30efc691833f2a1501267ed8900803b10c400e85b5213a11dc7ed907b02ee240a00ec43104fe00742e584771fb601245f286ad02b2348c26f89c50f8a28d2024c4310b9209fc00ec4771fb616d41f385ed08aa012443e400584a2173400e86ad000a0f7c1f483bf1fb617a42da85ed110a212c24d8ab104c21e5c6a585750fea01ec4964251803a1ab400283e9077e3f6c1288a5304af234c1fd8849107e05dc9a28a6484a315bc356415b82ee) (q (ReplayFast.packedGroup 6 0x18820b4c4590f5d058e22882e682af10fc34b41478b9e15520a2c54b0a0103a633280e8826f000c16840a388a6028a015c2b9005503ae0a280ea81f707141ae40cf819e0aba004c1c5001103a620d871a81cb09943af404f95fe00ae015857b009d01a62e68194809f2f3c0728069009e17342a4894080d304dc015935f140616d4034804f01ca04dc015935f11ee144c0b481b680d3013c07285cd026e00ac9af80e9026e03942e6802b26be01a2074ca01032a23d2034c0fb142d013e09b832b026e0c945f680e500d203a408c81370626013c59740e981ca173407d4069826e00ac9af89cf142e04dc015935f0d561da44658a030f6a144437c403980d2401a015caff17c2051c2ba8157026e00e40028be5005603a42d98a471a9e058a015c02b1281055e07285cd02ae06545f641578056253c0ab8729000a00ac35f86ab0d7617c47b64157800a00ac48e4147979e051c09b85b301ca173436d815702c70c5459d41578a2616cc2f5887d1f2600140c8876916f1051e0158039000a240448e85cd12120642063c7a903d100ae01581372946001409b86bf018e0c9435d87c7028e2fb43558ac117c208843948efc828f001401c8146818f04dc1928005007205bc0a385b5018e17340bb8a1701f615d450140c7887616d453989c302c6031c53486ab02ae2324394882906b20b020a3c5b502ea291a015c137065604dc01c80050bd200ac18986bb0f260c943e38a630b9a06340a38183159d051e11081471dfd06362f487930d7600141ec8eba83071da44618ac315062344926402b800a17a43c98183031a1afc08c8ec300561cd20c6c5b502e9060e09b85b502de00e42ba831314ee29cc51e8c6714b505be09b832b02de2f940028b6f17c204dc5f6874102924c7c05f87a705862cec0c0c30f158105be09b832b0b6a00e4002816f0b9a05d450581778bda1fcc43e855717ed05d62e68b790f621da20b7ca4714d229ac66b89c2805717342da85ed10fa1fb4325951d00562fda0b5ce991a963ad40c18e78826f04dc5da41698b9a06543dc876c826f04dc57f41599282303459d4137807204dc53141478d562fb209bc42d04fd031e00287690ed6164c3948a448147118422e8b2c805717342db85ed014621ec7c6950d10fa1fb42db81f91b4a031c09b8f8d005503ce1878ace81cb00e453140c387820962060c46f077901260c081f322a900e60618fdb003a0304a5180e5007219dc00790c927c600142a6857b127203cc024848b1d5d03ce30b8939219211d42f3876503e20014993938f091613fc2138523069216bc304853b124626a45e740c3803a11d42f38765007207c400280c3092e03cc3ad85c31f464324a3e816b283a120c9d1810b0076422c20185a510e24e5a079c01d08ea030c24b80050896432408a804988ea4a9423a876503e243ac9f1819929f61d848f3401d80720634079804900723f6ca558095003a05545cb40f3809200e42da80c1040610a49af8fdb295603cc2bd85fc81e717245e48dcf203101260248b012956139c570404994162fc402492ab0fd6234491094ab172d012606089510092030447b814703d6030491088d501e63f6c48c4147a95624a2081c5170b6e1ef2061cbe90183558c08180392ad21cdc0618a0701822f9a081d565172d03061ff9569000a2dd40608b088187030c081845b244223540a381eb1fb6025419d843510324cb459582a515e5051e06180390e6e08ea081c14701872fc43a2922111ae20b47ed80950bf62132060c5b703d6116c1e08169036229b405f8b3702060d6c099403997c200e4875818508ea33747ed809501862f942e480c1294617c40c840c18bd2178c39e93150f6621fc5ac403997c2030400285e917e23f6c04a815917ca4d740d186bf0f2e22540b38297007242820acc0952956494446188d124422e5a061c19f0183030c0ac80c126ba2eea060c0c1018625145f28a11042a2c120accfdb018603044a28b05142216dc7c18b408187030c7ed87f30129030e0b7935d13f205bc9ae80c31fb602542f4878102b233541fd416f9fb602545f280e998ee2d62061c0e902de16dc061935d1fb6025421a817502ee172c11592a115dd08ae2e585b708aa405a0bbc1771779030e0b780e9018608ac5f294ab0462139c5714231a5561fac4689221173908ae5f98b07042b172495040c39fb602540b781eb01d2030448b89490186243a0bbcb071f062d0a0bac0e9018225120b7ca1101d30304074817502de172c024951d0fda21f43a3416f800a05bc3f6887d16b22f949ae8bc882eb03a47ed809502ae05d422a8c9282eb0254a8e87ed108610bc6898b4c82df547448f934b15b903a6a5580e902de4d744fc416f8b6628642e585ed10f623445f28139a44227c2074c5e51f463f6c04a80e90b1e172c4ec89f304aa277a074cfdb012a04e42d980e88273114422a89de81d310ac80b40c1aac6559409c8fdb01d24cb4ab480c082d3172c952844d06bd03060f5809501822fcc5cd8b03167e06c45dc40c183d6056c0608bbc82b72f8c5c78155a4423e1c2c541399fb602540748a132aca27bc09c9569141d04e691088db1096162c0aa40e99fb60254074951d0fda210c43e813916b202542d9816902b63e8c2e385ec82d34ab404a858b268a1b220adc58b163a0c1457240e9a65a) (ReplayFast.packedGroup 6 0x241838045126a2f1c1198b868057035c02280fb0056010c4cb402b812a1ab404186ad00862de4058802b01d2010c0818b5a8057010c01589e7057a2782058c01d0b92010c0158009008a247c4f580b116f503a6021891c81632d8c3ef87ff1492113c9a38b56809f05142d3404381ae02c402780e90b96010c2db85ed10fa1fb483c8139023a068c47541398b9616dc2f6887d0fda41e4442884b10f623440158045039a1a7480a81f30c061632021c183016203a42da85cb0bda21ec468804f005648844ab8615008626fa074c0b1009e06540d8404f8012013c183801d01d24cf443d88d10272488443e869d202a2e1209cc04f00120c1c074801d267a22144258045174e162c5e440e9803a172401581b10b6a17b443d88d1027102c605880e902de16dc00481950b9617b443e87ed20f223ac18381a3a54226120cac1a30c8105be074802b10c10476183800881d3020c058c0e90b9605bc08e81ad0b6e172c2f6887d0fda41e47c9802b086e002447281f30a1e3e942c6872701623f6c0ca41ad88aa08b20b7c11d01d216dc00e933d10fa22144258f930012172c21b850f1f4a1c9c058934702dd0476074907b036d03a60d880e9023a068c2c68be5035a4ab43ef81b8834701140d9411d808a23b449a811d19c2068a074c0e9036200740278009061617240228bc90406300a0e6c8e50b16238a0dbc02b13f106ce67089ba823b0114476811d120506c601581f4835b00ac02289fb126a2bd49508009008a3f6c7ab4183803a1902041c183001100ae02280fb005626ba021cfdb001100ae015804320f6020a092c4e7149d0256027830b0011020e004804f0106060c5294043805600240278083036500ae67a8009009e0c1c5da401d809e008c2c64009808a03ec0158009008a049404a932d0b1a010c00e8988824b00ac2a5898d005606b40044095836200ac0048045012a04642c6801d024a263a04ac0d7012906c602280fb036106b602282fc824b011400e897d12a6200c4c340958056049446f4069902e093a015c04501f626bc0278009005606b4a5581190f821632015c02b00124cb4475802b00124cb40d6804f2956228c2c6402b935e01a408c81ad08be172c00480950056013c2c685b503ae2ed40f584a115ee495c42087250e4e1d0c46887790d8e0e8a034c06901ae21d20d8c00903f226ba0d6c04501f606c40db804f008a17a44528009009e0c640228ad10882119c6ad848f174e1f2c0d641b78046013c2c68009012a06dc0e641f5808a2862004c0d7001106e602280fb12cd06564b18ce1148100265318b3b001216d46a74009832a002410885b50c2a239a0cacb3b128206540dc804f06422ed20e6c0451791002600481b1808a26c20cac19514e606c40ca81b3039a2cea0f5c42b1a2506ce0228a76836324040cacbed1676311c4a0411783ea045a074c951008b01140ca80e9000a06c41858094836303a4022885f167606c40d986ad004624040f581b1086203a43568023008a00142c685c91252063c2b483c7063a242a0f5c0e90dd20112074c0e9032a00244cb40e9832a03a4115809481d3035c0ca8a47042a03a40f5821180862f920f5c453032a16d4604899881d303a40f5804e81d3065459d8215042206e45214053a28a03a2022c04500a61482074d13f0dce03a2115d3c5009d0856029819516c1011606b8009032a2cec0228451012a08543568901072a013c80d858c842b06540228b3b042a16343088423167508562e68005009e25fc64788e08423065448e404581ae065404a80530b6a011452b8b3b00a6311c49942038b6a145c40a85ee83f302f402740459262295459482a70f71010e0218045009d07ce0278981254225620cac009032a26ba0f5c05303e506560f58053032a07ce2f48fd906161e720f5c1b1004606540228be5167606de2e484370b6a21520d9c1b914c506c60298bb4832b013c4d7405381ae00240ca830700a50656027804317ca013ca5188eb1372172402781951309060e183804e824b1634027405380121ab459d81252946014c04a93e321d606149ae8be50b9250bc18c81b100d2145c2da85ef10f620ac5cb8ac10676115c0c141b1974a2b3ca9f81ad848a31ba092c9af167601a4a518a63188e2fb2034c0231281014e03485e7009e17a402981250c721602029c069009e528c029898b12a625f49b9932d11bd014e034932d009e260c0348095035a013c00284850b6a1aac3b482a5118623ac9df8517032a014c2c785c90d82487c4ae91170eaa255a0d6c04f294626e2034c04f2946035c0d681b1131625f403488de8363013c06b89b9188e23aa0d6c04f12c903a607482da816f02dc8ab40bd836205741b180bd002206b20d8c887283a104c22481ff10ce120205ec5e502ce05741b190890179068e9568be48143028450a41998cea25420c8d09f242208020c6c1d929fd05160a28bc883070f0c1c640f1999229a206bc0230d5901fe7c688d100fe4bbc0d9926e81970d1c65c4041933a2cb422b8b868047013c184804f063e2ed40c18b3b08ba173406b85b700560464217847f192621044218f8d0fda17cc108890501e2008c06580410f85060e027817514c505de6398be082eb15b406a81a082df222452b416986760f0c0b440d79416013c06b844903fe0574443921b019e))))) (q (q (q (ReplayFast.packedGroup 6 0x55941fb9563064607d4a1142738eba09ca13fc3f706e509e60828c070266142427290c4828f558c191831f028d09ce0a2801883272ebc5c08bb703262ec2138ca0d140e28140c989ec84c32f745c7874517c509662298092826f0dec19f83f680db01b409b420f888a0b7486a837a812710c49fd4081956a2aa455d8a2113922a042e88498809b0c7c5da832317da0c8c04a8081063e01343ca95630ae648dc18d83090232024c248866f139e2a1c56485d10685024e04a92370ae605342be8257093e0c8c04a857d01020c6c34780931a823a9426b8e9081030c8c04a857d0ae648dc18482b9023202045eb817702d7280c52d8bd3041e2cc2040c31f012a15f45d5404d8612024c12b80950afa0c8c18d868f0ae648dc0e28119029a127c02691870d1e05aa026c4071d6a3a8c74c8d4b009a00840408c530f75095e2bc8094841716fc04a40cf8b2e4662049c09503ba078c0f385730af2486c0a68445019e024c04584f52782082a12ac6050da107e694189ae82ef0254ab4932d0dd605da0a2c501028a2f0208ec11d265a1bac3ca818302ed05d65d685db0b820e140b38679103501169969563008a4874ab28140808b011490e81398ad62d02022c0452ac604e437581478f2a060a09cd21d16890116ab18045135e48745a6851d028e4874ab28b1e808b176c0f89229175a0114297932f180e55a40ba81a1033e104c20484190afa11c404381df027202de4e080b706ed011690e8044802b10c422a85cf07a6316400a8ba10b0a07e492b42518b9e12cc9294039aa3e00e463c424187a237cc69c95172a35031606289da84770c3459d40738c1e3664039411783e2045a119cb010d562fba118c6ab13a508b63558a2e8457315460881c718d9085620f800306e5084e3858d4c84232d4c04a403f807e12aa107c5d1041d082e2959588840710c492241e189da40da04bc03103c2220a000c3830e22025c3a480011176205c1b842018ba2062442841f98d261c4430e8586800b001457d41f5800a25d20e0c005038107ce002851883d700145fd41d7800a2d720e6c005152906e60028aae836f0fe44e381b38ace37ca0d8c57723d106b66a581c71c0106a63ca92230f25068e2ec82810bf106563c59020830717546038105113e17e20bbc5db08e217e4ab1879482df146c8754169885e33e20adcd391d02136c73f415989fa156a0aac5c126d501fe03f8840829b025409ccbe514162dbc2bc8cd717c103a600e8be5254e03a4952411d800a2f52075c095017300742b98be4803b00749418094803b2dbc00e935f012a488c0a4874117c1014e2dc84a0803b014c5da8095003a02e42bc88f9018705dc42140b998be2fc2029c01d00a602e45da8fdb01d610dc2e880c3172d03ae53b8155149d02e604a8579012a176402985c1003a047405c8be124a2233c4258fdb0b16293a05cc4370ba202e40618b9c817317440f684370eca07bc28e85b924a2230c4678591109613cc2d780eb01723ec40618ae8823b025402985d90b8200740f78bbb0a3a16e492888c303523e345c281ed0ba2082c2c880e709e64f6a029c09500a615e43ca86bf17c21ca47614053812a15e4029809524520474539883117ed047604a8053023a48a409c814d2452298a0a6c6ab08a62bdc2dc8be0827328cc4188b0480a702542bc80952452295c2e881ed0bb21d942e0801d0a9607bc5dd80530a3a16e492888c30b2213cc2d783370a4a094c1f28a7f0a59047600e80538a9607bc2249241110e1b2c0098052820700141ab40bd800a2b2a027c00514dd007604a9283003a2dba011c5d101de3e4200ec01d00460254022c5791681007600e8095008a02f40119229009d02f65a98c610665013e92888c3169a51dc58f4023803a025405e804f004648a42bc815a8047013c022801d012a48a428e85c10a664944465881f08a255143ea802315d1013e00e809524522d4c2a580bd009d03ee8e0829501d310249d640bd96a6318405e8332816300145c94045817a0072011c149069e1574100401d94c6007421b85d102b100765da801d245602c200ec0b1003a0014537800526be0d2c35f8381064200ac081811d000a2d1c221834b0a96528c3ae80fb064e55740118f0101d20014022411d800a523a081c00526be110c21b846307c6356c3c68103118649445fa4103800a17440f68f8d1042020ca5280ef042606141728b0b106d03ee002951281d311740f68437031e0cec3a2820b24c61fdc3fd87f91032208c41682e1072d02c60588095176a4d7c0748b408163298c4a08095176a4d7c0588bf701d3488c0a487408163499405887fd24ca4d7c5fc40b18ba202c45f840d78d562bb2058c879249902560028bea810700145a340458c8a2b9a021c7170a5900ae002894a804700144a68a71169219c45668ba301de05a200ec005178500262048294800b00247ed802b000a002418580230d5a00740218125005600143568009060e010c011801d28b61dca021c009005600141568307088a01142f48799196232cc249402380560024002830b036200ac00286ad00120c1c2f48023003a17240228799196232cc17f8043120629d452c814d0ffd010e01580050d5a002418385e9004601143cc8cb119660bfc0d885b5003a010c0a687df12563ffc9bb404380561ab400e8023000a) (ReplayFast.packedGroup 6 0x365a049c45102a2024a0f5cb790e522fda0e0c2450d5220bc1c940ff8bc203fca1941b7838a07dc0a7873a817702ec29c41b5a62e12520d8c2a10d1d05ee6018bfd174905e6304916282d72b1c3948a9882b749445f0414397da1aac53c411d8c9a454a065d0690e1642a2064c4c9179d03060708ffd1b4d02b62b58094812f42a404a408f836a2bfa000c6510001020e04a9069215102062b9809480eb10bc6658d1280af395c6c681c71c3d013e7df8074809b39845598d7d1ab900fe1fc81fb219500e61e6909b1325008602689af0042181401f831f063601341fc8095246e013c08e8323061207ec01c857700ae020412f93e50026002c0bc90ca81031a3c0fd83f92942056c55c40578aee1a3c87983f9025e28b404b85090102020a01cc021007e0c7c18d804d07f202542eb804f023a0c8c184803900ae04bc516809722de142404185f9010341fc3be91650771015e01c803f012a48dc18f804d063603240be81fb004218141fc830921964f94a504039807e025491b831f009a0c6c064817d03f6008430283f906460c2434784ef0c5e432c9f28c78804300fc18f831b009a0fe404a9237009e0474191830900421a3c277868925aa15dc2b88657135e0ee40648e190071008601f831f063601341fc8095246e013c08e8309015a03044d781fb010213c401080571cf639f469c852f0809020618f831b009a00fc04a89af03f60c24191811d009e48dc05683f9230e032c2bb856b010229fc04784f719710206a50815b01022ada065c1fb07f205f406490cb1a9a158470c823e811f0c6c1849187009a02544d7831f023a013c91b803f015a0fe42eb808f14fe22dc65c850b0c1614a408082d5098a35342bb80c982fa06da060c31f06120c6c026811d009e025491b803f015a0fe44d780c103f615dc2b8817d0956386486540c187f226bc8de84a3094e07ec865856b1c3102b61fc812f145a025c041803509d6129a04bc4e522e601841dc80a90ac23862041c9af03f60fe408c8e6f1cfa0e6c0e08e7e80af26bc0fd83f91d0100860be864f055237d46fd8d251bee008462180ad10b500fe04a9237009e0474026832306360c2418f82b9023206c40f5803f00ae020c060809708420b2c0648dab1d4e3994749816b098e1a3c3b340c9935e2b045f690f10bee0cfc1a585d70232032c34780c9098e04cc88982070dde07cc4348ff102f640c43be814282f73a546628e6681972b041a58bed0232032c06a416ba35a07ca06aca63176a282c1d28be0819714bc2bb856b019619bc0b58ba88197398c6288e90812f0c7c191804f012a07ac01f80570182020c02689af21e2111491b82dd0262035409680cb06d605ec04b422b898212f42c1417b9b7204d6967822a81970cfc222834b05720dec3ca846f01f2202c6488c8502f614bc62840c1859208d41b487950a5203e49c285a90195020e04a80b1012a00fc2fb804f067e11140268323063e020c06a82cb01820dec2a08d948183439409a902e8107015c01f844506460c2416e82b101822874060871f009e07ac06083a7063600fc041824798522b02060c057088a0b742108415063600fc026809506460c7c87885f7009e0cfc2eb811d061203043ca420f8de61bb475440c18f12050c0998a2d22ca03020a1c10104c613fc06085af0ab2050c0dd4097826a1e5202bc2cd06460c7c01f90f1009e0cfc222831b00ae109c90b8ac080af00fc191804f063e11bc3ca403f83d6013c19f8445012a0c8c18482b921e642a47e4859b048e0b6416682d512d243541078135210e2734213908f007e00641d0917d1d3239b47198e791d86025c31180571a95091e02680952152166c87981eb009e0c8c18d830917da091c237934f204232dc1d385831d763abc3798eb5158213bc63d42479d763abc37786f320f907ae0d8804f012a48dc08e804d06460c6c184831f03d63a2c2eb824683630c6c0d88ac0848f1e5419f844508de091c2948755270a1df411a94d50e660dd42a2922d210252020f5c04f067e111419182d51bba0dd42a290d48363013418f89af02d30f4c5da403fa3d20dec319803e823704bc8b7863722f9032627791b8816306c47f9408389d246e2027c04d06360c7c4d781f5009e05a404180b1170248dc2b5857113da2e3c5c4842f0235020e027816906360c2445f831f009a26bc0fa81eb0192020a0f5c11d009e05a418d8309117e0c7c02683230ae20fdc3478a63135e07d40c38e25216a52820b4c31b1581013e18d831f009a26bc0fa811d037a0934027923704e22e444f681691499013e02781eb086233e2138c04d023a0c6c18f89af04e606f41384273a62e061c52f4271935e07d438c424d809a26bc08e831b06120c7c5558b231702294c0c38245286a388a08ec04d06360c7cab289af023a07d60a3819387a60f2c5c0414785022aaa08ec31f06120c6c19181f5246e051c0268c072aca33dc4d7819302622fb4ab185e5049a11c408e85f923720fdc0ad424d863e0c2418d832303ea48dc0a3804d180e559467b89af03260b4c098932f0812104c93095630aee0fdc139827f0f2a09320c9c1052ac6301cab2813304f201c486286c121ba15dc1388193283e10bc1448cf104c3098400c4147828e07d213fc28907ee408c13f81b285130f4c140c3c9154907d6026831f0636)) (q (ReplayFast.packedGroup 6 0x2542ed812f0522023498c821d038502de0d0808782ca05140fb80950bb607c4010812d1b3a470410e8f97082611b404380d10af2077c0b18471016d058e0fb814c820b02542ed81051f2e11b4209821d23820ca40a281f7004205dc09881db224a058ca85814c82ef02542ed81051f2e11b48e0814503ee008409981770af203420bbc14503ee008404a8105026636742ed8f9708da104c10e91c1065202642c18c87010e3ee40a64163a38204cc05481ba828b558c0038163142e02540a284dc82c702541398a0a81eb09d456440d1a73233dc0714007aac6001a057c2cf1a7d027e57f87ad141501165f28be10e822dba003cbf1015e03444d79565013e011401086c5000e0d5407a8b090a7e0ff41c840f5804255940038ae8815f1bac0bb400781321bac06889af2aca027c7ed82ab04ca0114104811927d210b415286c508a24d34420884311a22084627881d0eea493413e81630ca2163c028824f1032203c40887130f9a03d400380af067a0b1415f82230d4e44120c1c7950641027e3759563013e05de0c1814581321e5204fc3592ac6027c0bb86eb265e10242099565020a301c04c8fdb05560a24099829b05224c641b981450eba087c744409f8dd60254ab28105180e02647ed82ab013e15c409980d105130084144939901c50d66ab1809509ba02643758794846308c450440d78132008406b8bb285e30bc43c24357866634fa1a3cf591d8e394a019c09501020d242df85f7068e00cc3918342806702ac1ee855f0ac2018489380a5239600cc2048ddc868f0d2c1a3434f8812400a1a4c0950bee0d24757834b05a204bc75a88a706410d2e75782db1a950d2604a85f70b7e0d1e74c8eaf1f8e1c8c75a82671a950d0e74c8eaf01923a8a1a0ce991d6a0b447574297852e0d0474880c91d390d0616882c31d190cee2e0809486730f7c19f81e90d46026c20486cc857b01e40e942979d363a3c15e8ea4842f36141608f5e8367019c14b410f8616085c0878cba82fb05f40d941cd87f207ec73f40398072073454e83c51519073684d81cc803b00745f243359e8e3d741608d8286673a941728e8e85c735041718d3c865735e40648d80864b0d043698fbe862b4e8c34842e3858634fa125d173049509d6552874515a10476349811d0c9a0b8c89b424ba08e0ee2110c42b0a8d034604a857d02ed026618a8333066a036c35580d117e2333404c8a0a81a30254932878f0666036c3558315054a0cd419580210d760c941898a0b0b7a03445b7822104961ca48798be081a311a43c780d10f06337c5cb40db80422bfa04cc09508863914098812d24ca0cd419580210d760c94189925d090e123404c82750d1e40c406d4335864a2b020d3c179034d02660668095244607bc192831300421f1c76f80990b550cce1958bec865f36247b482cd1ec10c9e32f8503098a0c8e6ce8132864345f4854431586262cea062c32b018a2502182ce6101ee34d408f8dd083e751942728508818b02540f98315012a031491589da818b07dc06241f3a4561e44a5190a90b7e0c8c0f98305135d07ce5f88be106420cac070832702a24d4c3f58f8d274e3ff45318ac103e6369c96b807710ee4e243e74323a456282a062c323135e0c8418a80c50656038404a8327065e15c4a518b4d06660c8c4d74333838a0c8418a80c5065603843b880950f220c9c197814101a215dc0be874d1b2d0cbe0e280ab00f23482191c095060b0c8418a832b064e0c14a5185d71ffa03842b98a632452119ca0783231b410c16193857329460c542bc879106560c141908ffd01c2368419180d10d7e081c6d743238eba50d400c8d9f07062e5a182cbe507d2079c1f18cfb0d7e050400c845d0142064c10380ef1d56351c090937f0fee1fb4990407f80fe0c1218fd3ab29350c6e8c388d9272609fa053c1e904fe029c8258417227a04ca0c7c18f27ee1002184cc7911b2428a17ec4411ab50be62be809485e319743c342ef82f22f2a175c66f179d0b9626c8bce80f701ec5e742e18a2a2f3a16dc4d7179d0b4626a8bce859f134c5e742cd89a22f3a161c4cf179d0b062668bce857b132c5e7426789b62f3a000c2670001069637f81a484f70ab413d421b899e086a150c4e905410aee22394e8809f4a1402741fb838a07ea0bac15d02e90476028811c8307060c04a42b7823203aa020cdcf00810856208821483c318b40f04045808a0252125c43b0581086e135824a822f045c10d42b58f1640f2158c3d3079e0f245454039879a00e44b742af8b8244ac01888bc85570cbc0108334838750b41b98ddd1346070a136c6bb1e663dc46c48f1704da050a154c27f0ae215ac25142a780c64a3a150c9af0af23f1a03cc079179d08b61168a60818b031456942978cb205660ac84c483770174a23917b037502a6007801301510a3e333865b04fd010e89e81590a6e010a0d8c4ef03610a2e5bc83cf1789028e05194d88513002c0078c2503750a0603b80bc83330c640554193833225220a3c14703260f5c4d24147828e25e203ec07d179d09fe27882798c9e2f3a139c19f05f1007e00f953084e30cd4300833683af05443f79498839b0f2c5a741b983720f4c1e881d6837306e41e781cc84c748dc075424d887e1d8a11fc5c122561204a35805b0439081e5f0872916dd07ce1908ffd01c2) (q (ReplayFast.packedGroup 6 0x17048e480950af2026c35f85c1004206440f7857d0ae61684823808b013201040f2912b090204b4204840d0822102c33184c50bae497400992670b5e13ec18182ab0dd61c2401e8c2902d500f6134803c808302542bc809b0d7e170401081910afa15cc2d09047011607a41dc8d4d02ba198c91e816b24ce13142eb925d1c8a019c0b281fd09f601043758709007b00f46c48f6905b63d2a01ec03d014e3d54785811d1bd1029e16882e51b0100f601e8f52808305ac35f826d02861aec020409b812a15cc0a6408b812a15cc2bc857d03ce022c0ee87230136029c366846f0186092c14b40c3a5820bbc1dc40a78262106c1a2924909e9026e098809b068a41bc27a409b812a15f42b9812f03ba079c04d8ee1210502760248017012a26bc010833f07be029c04e808b0af215cc0ee81e30e460ce418b809b0d1e0a5a053c9af002e0f7c19f809503f20124010857d0af215cc3a780a7062e031c068827f0186131433180d681a315e42be83df067e034432b80d7869e0952068c3df067e08a4346840929fe07641d940c78042411c147827f04be444c19140a78e9e0cfc04c868f055609e404dc46b208e3ef48414049802e02544d780990652026c1f2804903f215f42bc874f014e09fc14380c70f2a0412063c57d0bb21dfc237818d0c35029e04a857d013615cc1f29047014e3e5482380950042030c26285d701c6198c07e8cbf0771030e0338322814f008404a902d0bae0402024c095135e15cc04a8017135e05342bc83e50136011408d81e8808b07640cd912a80831afc01e8f531ea23d0c37881ea807b0b441728d7e802f00844d780950ae6005c01e8041011a2bfc003814d07d610c43558bed062e2f942ee8b3b14c617445cb818f1581010604a8573008202341df843108a611e44208f8d172e4ddc5f24041812a15e41df800714d201044e185bb000e293c22782028083001c04c8a56807b26bc00b81e7012a15e42be8007013207e41f886bf053a1cac01e804107323db47b882671b1d01064d780950afa005c0f2809903f20fc419481e70af220ec05385c1090210a41df845308f6210c7c9815b16dd00f64d780950afa005c0f2809903f20fc419481e70af220ec05385c1090210a41df8021172e0f6422780c308f5005e04a89af0afa01044d78049012a034400b81f90652026c04a8017007a05242bc8044814f1afc01086bb0132035c16380fe807b17040f4848111422bc420485d724ba197c3c481a8802f026c194809500421aec00b85d702020c9c81684c50cc640f400c93d102f5005e0038095013615e40638165208e00842fa85f7020240b426282a30c1a029c01e801701c50406005810101c503460688007135e02540208049013615e40638329004209fc1498315020a17d42fb83010266035c1168231029a0de40a482588267026c13f8329060202643ca829302661e2449e814c8267008419486bb193e026c13f8301052605944918609029a43441bc815f0a5a16bc27c84ff04b904166a58e9905823a8a068c09503f2001c4d780410092026c2bc80c7061e0ca413f8293050e0c5408280d10237052402240d1812a17042ec827f0602008435c80070132120420487890d82034473083350a1a2e5c06b83d9111a0f0479540d184fe1ae4335808703d60e6416381ed08a62bfc35580d10dea22a45b7834d1675041604a85c101320124194902e81a335ac16d8f20809326bc020804901a204bc04a8105020f175c8b785090e0617e2082c0950262078c89585790116027401084c50c0a0e7490483790299034604e809501320aac34785790e460a5c861811b215244fc3ca4049809226bc02080950afa15e4068868f000e031c13f40d18132012415589af01a24c0c04c8049055626bc04a80410afa008408285d7020e49740714105935e010402480990556034404a857d208e1a3c0038579018e00842fa85f7020e038c0fc81911a9a050c0b586bb242603fe7a98d8f05b63db2071c133064e36b2068c0950afa02640f48ec71142175c083865f1fbe060a024c007135e0254020857d0af2031c01086eb062e034418d827f01fe1e2c38187090bee05943ae810501c607a476390b9082e18141ce904b014e08f4949913d0091038e4d78041012a15f42bc86eb01a2001c063827f01fe1e2c2fb8165020a1d7438487030bea0c5c18d8021002e04cc28584f901c607e40c89213009335340b580f51eea3ae478d811d1bd9005e03380fd09fa4ff400b815d0091041600387a903d2059c0b6814c818f12943d280c681ff0254010925d21520c9c386917d081e4a2a068c095135e15f4020870b0e02032c1c383208197025438080ca816f3984830802d1add021e0438f3d059a35c2043c2db0655010604089ae800f025404380070ae626ba003c099028a0254003808701fe3f6c956832904b615acab18041038a0fdc0a3808d18b239bc59a8b8f048a2af2046c0991769001e0038bec810f559404a80870aee3f6c04c808d0652558c05b857d135e051c5588b85177e2f2459581c1177502de043808d2ac602647ed8041028a025419485770afa1d744d7814718b20982046c0072ac605ec2d34087aaca301c05b89af000e04140a2809919ee021c0468b79051606da043c087013204147ed82ab05364cc2046c087013204147ed82ab2662) (ReplayFast.packedGroup 6 0x1f443f2805903a500e61f78d39056200e2034c21100a2046402089af037201a41f780bd00ee34e409594752192017410c85e1020501a64d782110372014408c804100d201fc1408d3880ff04ac951947480d308441fc4051800e010402880d90422288a028c02b005a1704020821101660fbc014950f00a241b40df821d0e1e41cc2404029805600a430082d30611018e07a801880b705ac743404180b602548958f85000e014409d89af04220104909817307f207ec1cf8e8680b702548958f85000e01442ed85c11036039c03181850292064401689af04220cdc02d8d211a6a0cb408482f705e618ec6a281cf0fc61f9c7c987d3024e137411c8805157a1dbc548405b839a0fe40fd81211b41016610881fa80a317042ed80fa80970fe404540419c8a104420485db0b82206c89581f1123602ec45e402d805a017443b9475225500b62ed91c1052a016c2049478805348dc4854017814a15ac67b401185c22fb2002c62f002e398414e862d0c5218ac34186050022001404a401184ca3ca47a18f6d005a0a7c14380511afe3c4c2569301068d001631685d7000a18ac31780171cc20a74341861304ca00446728ce31e563c7403f802d000e0a7c1438d671e0642dc0258e490052382c02088011f3a0154796910f0abe019c0bc93a3235e379c1bf8fbf08de48f41d9824909f6106c29c82f1073e03bc1cc4041800e338c6729075044e371415c803701c2543c21280df0b8240b427c900e802318b42eb80050c5618bc00b8e610c260994003829f050e02dc008907523a6089c6e482b9096a0382008c62f002e18b405b80050d06099440088091f3a1efc6c280851e2a42dc2618e551ede0edc0e5910f135e0044005806701d603744834005800e18bc00b8683053a18b43158265000a12b4046829f008220047ce8059050e01a2046c005095a1a0c3168017053a01fa002c017053a001473f401b80c2449a002c62d000a18bc00b8e610bee02343c7868302ca0a7431582651d1e3aac64b8e9b005a42dc0d991d31c52375440487bf003626bc0e58d3f051a026200dc1c50ae603ac8db902d1a7e305400d8da6813342dc8db80610ae621748948379043d0016340879d01321a0418c8004813311dc31780171cc20a7431686290c561a0c30282651e523d0c7b6802d06a2474c4038835013102363148017011a3a9a04cc29f050e35fc78982c123f20d1a046c6810f2a0c643418681002e08cc3ca808d04760c3436281a51d5102363408bec81130124747407f9e3a3c8c14f807e80d301a46ae405980b221ac87b808906fe0cd49d185631a5e0b047264085842e3d22020ce61016e01048e98f1d1e4601fe1608d6680a301447a140699e120b0478640298a62071c01440519eb20b046bf40499a7e0b0474d40178d02005c5f640459a760b34746403d83160af200bc0070d060b844a04007800e005c5f24013826e0fe2003c0130132001c0b4803c80430d5c0108d3b05a23502010c2670091001e03480950ad615c4009800701322fb4194802100fe0352010c09500d22fb41948571069200848dc886c804302540348bed00260714010809906520fe4028800704fe01142b580d480a301a404a856b0ae23f1c39191df094a128c005860517da0ca418b825f048d008603480950ad615c40108fc70e461294251800b0c0a2fb4194831704be0394028402180d202542b8802117da02140988e7f1cf6368416880c91d0239f457f87070532328a042c0950ae20212045c08d01160b6c1688d68811b3c746b382e51e4d021669c80851cfd022e6b282671e3d01a604c86eb00d20aac1328050810b0b6c73d406980d20232022c4c1008901fe00981c5012a04c405482ae80d3004c02883d30dd602542b8830f0d1e0bac03e82df0ad604641fd8d41108a04bc09887230fca375c6d48e9103aa074c01383f480a3023401e80170026001c04a8051010a0eb403f808b06520a0c564856b00d1022e0288bec810b0c5c079407f807a001c1fd884111a22b04194808a80d32b1c62c89ce80a3036c028803d012a1ce42dc856b17c1014602880170026001c0108a6b16122e7c0c3858880a3005c5f2818106fe01fc3aa80850d82008457f807f000e0eb404a80510d562bdc2dc813880a300f41fd884110421dc400383ad002e0a9417382e900a200642ff865100d222ea03fc03d07f6210446880070dd6022a01ec01700260714003809900420efc046803d061e051c0fd8a2b14f62b24235833f1f6221049078ad10eaa021417a9002807b004c04683cf007a0efc00b81c5000e026401083ad00fe214c5bc821f15b6291c58a82a503da10b47d8884111a220849398b7d08de1d5404286c10a3d01fe046803d00fd022e5318b3b17da49cc5f8407f800e0eb40108095167601fc8ad809f17d901fe5f680bf00422bfc355892080933a4416d8332808b1704102403d81320ca4558801301320ca40e28147062e02541df8017000e00845158a7b150e2b240ca807f15a1005e0038a6301322ed40098c891f1a21040108fb115fd004e4d78017013a004c04a80450135004e4d780170092027404580950ae615e42be8013007a46e413f883b029900f64d7809d0079021e04380c9059a35d2043cd7b05b63cfa020c0871eb636041608f44807b02542b9925d0299004e04a857d0136)))) (q (q (ReplayFast.packedGroup 6 0x1c29a8543019a02a405381650236095c055811702120b0c8dc8d408237082c0f7911d0d8616bc01d94cc821314d41058c111a7a44f431e803b0211045e12b80a7000e02ac69f410f80f625e2084c535041637c42d741079a820b0c69e410580fa032603c890a808b011416d80c91a79040e0308777233d04067cf908c81ff26bc12b80810b4102162758722804b12b40558265053e0a14148829b1c0e385c7048e0d010a194c81c803511d238746f7862506a244644078ff123a6089401282b92a6e366a060c2c31bf1021604282c305a2383a042ce1301923842033c6590009015e32a8004808f01c4023826700ad012e039804a809304d44d7400180021c2407f8049233a25a40334049800e0122033cec7052d01263848001009225a4763404980021c240088049095e0212024ce9b00ce34fc02482cf1d1e3a940588ff90a821ae4002865b1cc202b475582b90c7e39c43128cf706fe22c2033c25703ba3fe41ab8e8f216e0122000c7090002030425780070022019c71440c1800202164b48005052d019e74d80491a7e3a3c16791bd1d4a37e40e380f2800325a400086ba809b00440604001800a001c00880010102095c1dd80848003001c0268011000a022c0b28795192e019c33486b505aa18cc3188e6106ae3aac1dd80ab22e60a6c142854b003239fc0008e7080cf019c0ac404d800e0c6402683bb010202aa026c011000a013405680859ff20d5a026c31900224854048800501522f9482384c50eb2002c033919d060e0214106850b0d321ad431a804d04ea12341dc40ff8e0a4b4204ac26f25b1016e02d8094807300e404a4017802e025207ec107012900b6016809481f70c9404a40f586420252079c2a1012903b6157809481d70ad404a40e985520252072c23f012902c6058809481c70d9404a40cf819e025206ec1550129036e427809481b3068c04a40d790760252069d265012903466308094819b43cc04a40c798be0252061ca8f012902f6605809481773f2404a40b9a262025205bd133012902d67228094816744ac04a40a98bea0252053c5770129027e2eb8094813b1e2c04a409b8bb2025204cc791012902463c78094811b17e404a408b8bee0252042c0850116360c1688d8a81170b9416d8f6a810b3d346b982671e8d01fe39a8b6e80e707ec076406b8d7e06f41cf87571c9500460088940800b1a3c002868680c740b400591b0801b0034005802f0c7500de03c82e10251000e01482b7018a00dc08c80ab000500de18c809500520adc90681192a6e00a406280038006004469f4029812a15c4014802ba4ba0252014c0c5012a0adc0148319241a0b4c2bb806b00e60b2c18389af244600dc2e0926500060464221821103de121c24685f500c600ac03f406382322f9498b875d286a0234a5d84ef060a018c711402b8f9200ac64085991d960a3a035d223241a00dc108851b027606ec0de907300d6055c01584f080e7025415b920d00520b4c18380bf24ca488c0018443042201cc9bc857117ca02140a087c9067e0f6c0bc871480e7025415b89af241a00a418c9223000615c401b8be5031201cc693857720e501ce08c80988053025415b89af241a02fc932922300060464108806917ca00a40398189010a08ec0458091013315dc31340919a4e543c840408b888608449bc87c9067e0f6c0d3407383de0844221811900060254906922324ca170415b8069005201cc2bb808b07b6123435f862707323642045c463018a49ec2fa807f0f920cfc0d3407388c60c349ff83e100e615dc2fa807f0f920cfc0bc87590e62182c1ba8d990b5502160778d2d27e100a603482b704222f944d793170422025403492650eba00a415b81bd17ca488c90680370006021408c8d331d960a4427784eb09ca391c72187d71c9e395410d8e50810b084404a806900520c3415b81bd0232488c9068037000617d42438d270122139408b94cd0a0d00a603482b7042206f408c8be5012a26bc911920d006e4994062800303de0cc423285770eba00a42469317010a022a046cd2b1a6209d41e58a4e811700646938e2504ea3b2c27786270b562162042c5c1023209ea014c0950232031419884650b8200a492d40638eba38ac135806280d315c404a4003812a046400180b9135d000e03c8571000500a624690a88007499400181c5042206f43ae811917ca01dc2e08443003209d40da83191c52047c9d68dcc800701e403b81c5241a488c01b85c124ca0464221821103de118c2bb857117ca01a424785f500fe0cfc3e481791fa60dd4001802880ff00dc0bf869b20e604fc09e83b30cca0ebc2d78fe905ae1a7c6cc4069838a0f841ed86bf02d641cc51581891c5d016e0b790c880b31a3c002869080a31d740c98018802f017400b404188c2080201cc78f288900b62be85790e9d00ae19f83db087e1d4c126402983de10fc231833f09520b5c05a93b4801300a401582630bb6170407481752256120406980cd231a0022015c029056e067c01540298072111c4d78211012a39140aa836502c205c40fa83f7000e00b4028810f065a0b4c69c80290612010403c4051800e02541088270808331842b88be504ea169a01cc9af00a20104034803900ee01e4108857707f207ec35f805a8073046401685db042202fc01c846d22c20a5407381850246) (ReplayFast.packedGroup 6 0x2a400286d900c626bc0a4922d06ce097c01d80a317ca01a40198703012d00ee002803514561c04614402d80760012011c0071562242c5158023150d00160628005009e04844d7806917ca00b455883ab14564ccc032cf8d10820e3a016c035005a018c032800500d202a4062804f024226bca508c2907f20d9c06e8040805b001427180ca800b00b401a807b216e1c2c002407b80c600b48818035008900b60238035004200b405480c5024226bc8de849f007d018e01a86050dae01ec0318087097e0152043c0e900a901ee00386d70c0a00d4a42867d0b6202a42554063800e027c32b86590a0a142484a85a5054e0152023c0c5008d017e003809f01ba111c9d681aa80a3001c4854047800e0cb201dc703005500d6003812128ca02ac27280fc804b001c11b803b0d5d00060028001135e001c00280251c660d0c1a08061215644a474581c91c0100960038051000a02ac14d8005006a029402f84e1008e38cc8de80630a9602b40f08fa100f6021c0128f1925b23cd2043ce330586030479780951e2901ee70a8f251e1e3d948578f6280c746f40028035014a017c95d84e11fe6011c71980f720722f944d784390316018c70a82c30049018e0e48f251e7201ec783404784ca0134055402f835a38ca002c0051a9619ac17282671e92013402340059c6602146c28d8d000a196c32c86571ac6021c6bd811d1f8e153c1c580a904ca476a002c0851b1a361400280631af600bc1a58d7480c712b402e8063010d0216757808501320b6c74c4099859a013471990f523623f1c4d7800b015a071c8168e14810b0b6c026810f008f26bc8de804680c702b47e3402f9f8e02b4031400f801e00bc076407da8fe48d202ecbe5095a017404282970242032202ec4ad010a46cc0908007006a4aec0ce84a702f200642a780a500ba01f2042c085095a032a042c4ad015d01ee08090f680b3013c04e80d880ab0134084402794162dbc00e89af029e2b0404c8bed003a26bc08c80770482000e03b8265038a0464375800307ee0aac19b83f900aa02ac277802680ab0ab460880f905fe1e54615402784ca1bac19b82ab04ca07141fc8445055a0fdc37580270f2a03e43458c9f19361bcc64b4027996632c40a5400384ca071408c86eb091a000c02a8059287e02ac27284eb091a033c05d84891d5e32c46d98eb51d323a8c013866d013e14148fb82fb18dd016603b8d4a80ab01dc24681b11a9501065058be117e2298c0208be4809b0be412b804d02423f1c02a8066809b0be4026805583ba0006003825700aa0214000405585f2020409091b700b2004408f400185f20a5c17c80070242004402881e705f202040008e8f1c523a9c752861900a90146003812105f20044757401d8242020417c801d000e0394068806700e20774aa0807b019a0a7c14b90c30186004402840cd80ce1a3ca3082970776197c07a407b82420be4068806703ba03340728007003a0bf403d4051828201440758ce70ba2174c5ff40eb94d6049453b40d184ae0be40e280d081cb02040038be5019a0be412b8121038a00440008ea701a23a3c30f806703ba38a402a84730117016414b4055992e059404591b7208e430c0818ea51ce225ec00c820f00a9019e022806700410346079808501fe02ba03dc07b0661033609082f907da1a3c0f3804d838a02bc07f8020803b0204026831300390136189830702420be402640c780d201e204dc1490fd100c6072803123124aec77740738e0240c419882ab088200e2035c121135d013e0908107294601a402780db07e5013e07d86fd01d6026c04e8fbf009e0c74a7d8122809f1b640908107294601cc00380d101f6027404d80a7018e1e1c7df804f08121c1c19682d5019a01a45f2806b03e63534a49812f0f4607fa097c1bd0d7e05f40b5812f1c95041e068810682474e8c35e4107800e036c034810729f6048c07d8131063a1af2098c069020e048c04e94150812104c06d86d9294603ec04d80a7018e04841fb80cf0a163f4c2d8926906e904be4b986df12c103ee068809d013604bc33f80fb0d0a048409894a3028d04c604e809b025e19fc07d812100d206f43428131018a1c62098c06917ca04bc04e809b0cfe03ec0909317135d04be04e939c825b114c23e412185f20482094c0071281048609082570252021406580ae8253032c14b4121810204a40308007003a07140904129800e02048cf8be5003a131433180eb038a04840f381dd04961f045f8412382f2036c9d14107813a429a057c107015d048607f8021205a0e1c60a80898c7a2502022c0450111047e0408be503ba11ca08ecf671ede0b346c940558c8619cc8228054820f041c16682671d3902be74d80af1d49043e6ba82671e9d041644891288193001c14f80aa80fb389c71582c31c5101ee14286a127fd00b603d810522ca00b42b082e280f700b40408007019201f403d88ea819300b40408007019225e2016c10903be02a408285a122ca477c9b2802d021d045e04f8504821f428c0b5832f1d3e0b3c6a34105800e414408241098152160a082c0a904fe15845af827f0ac2411ca508ac0819b0aac16c870c8153001c12b80a7019a027c12b80a7000e02ac0548d3b020a35041688356820b029c10591b901190336082810f11d502a6053800704ae26bc08280071282)) (q (ReplayFast.packedGroup 6 0x26094801d135e01dc21e9541030a075a003c00917d900165da8001067610c41058be11416001423f88430fda526402689ae800b114c228800d14c500060048001014e2f840348be5000a02e400e89af0016282c5f6843d17e20104a4c8fdb0fd652a459d40018252001c005800f1ffa001400e89af00f200040cc8d4a8003027c0048129000e2fb4002800f00163ff41838b3b003a02445f887fd14c607c461a846728fa042c2468319004e2b0400080ab00da428a007c0090252001400e89af0016282c5f693210fe21f4c01b8009000a00744d7800b14164c843f588d101722fc45f68069014e2f94020943d001b3f6c59d4005809a26bc00580051416298c5da8d0f1082210c7c687ed1912526c5f280ad17c100160028257001204a404f8007000a029c0088fdb001626bc03c8a0b176a2cec2178d13108e1f4c09380e704323e5c23680171a7d00167ed800d00260014040800e802700347ed82f9001f26bc5f08bb501262cea006ca0b0017002c053800f000e04a400482b700160034052806125760594009829700ae1422007c00b02ca004c00a400b8252001c00c806901ae0adc00580b50166111c0828014801704a4003800901ae0adc00a800f257623a4005808b06a500665f08005012e006400d80090f2a298c003800900b62fa200dc029025100665f280190036034c5f8401b97ca006c5da80651911006e09482b7135d006609482b7135e17440f6851d031234a4a0487f70ff21b043d98553095a045c2798826802b0024033400f801a003a000c0010d1d002e003806128d500260628bb5001604a4053806b00f200540048a0a802b027c00380a7015a01740b2820b011a0484009801502e6006414b8d3d0dfe4aec2844019813e001c046812100361c2c0104015800e048436180b32a1e54dc022902d0041004e04f80070a6a150c08d400b824226bc00381290242002c00986bf00d201e400a812900160064034807900261afc00f86c30166081c0038069024254dc6a3401f80261afc004807f02a637f200cc0090676282a00ac105040e351a009c01300164ab45318013067e00041ee800b0012036c0948015088e0374a0c8069016a059403c80bf0032007c5a6901d01de1eda00fc33f00020f740908253003e06bc8414019800204a4009833f07ba502c7c78b3a802b0cfc1ee8a1928163e3c4ee400b8012004c06d812900022f9400a800b1432270c0118f8f13d21e844ee400b802a2f9400980db000a002c10380190047065c078401996fa014c5b8400b813e002c19d808d0e06017a00ac01301b6002400a8647030a11b482680e717ca00045f0846d0b72309c128873d003227a41ee833f0b3a400c4ee824324fe12848ee89d68033038c5b7401594322fe4071819716f9002600980db00020c7409481210012005422a82b315fd00564dd8b0f00f216f4a538f811f06039c09680bd1699002603580a7002a2fe40a885bb00ea00245a64015814e04a422a801505662c1200ac45500d604a400081510b7601d47c0831115a9004e5cb80c5000e25045da8121135e004c05683c9002a02dc04e833b00de035200ac0070792004c056844f06fe048400a806900f200645fc84310fd20e240a48a6901ba00c41f98d38803301e41e4844f044201e45b784310136037200ac013015a0f2422784b080270dfc000812117ca004c3ae84e704ee00641e48015014231a418e8b0e802b2f94090837f002609dc0c583c909ce3de442287e5007a0744053814917f2037468c8b7c8027048402c400b863a0002004c311000100160268582800300041858007024226bc000800b01ce045400983bf000a01c4055806917ca01f4531400580020014062812100260fdc23583f90016045400480e7002a008c13f802518520bb41b38049022100961798000804702c41798c28802b001c07080148027001c000800b022a0014062800901c2039c0098023002b4bc400a8da91b4e348403482668047000417994a0802b2f945158ab10862506a009c00702420004002800b02265534179822e8013001c000800b0226043436e80c5024226bc054801300120aec0fd80b32246484401586bf1cfe1c24179821302d63cdc76d8dc7100a3ada004c00700260cec0f780010016043408a8005018a04844d7812b20da54ec9d7827f0012001c11b8215008623ba009c33b0002002c089810d018a048436a83f88017000436e81210a12002c00384e50155002e00380011fb6048405486dd0a1208ac04f850b09f2001406289af00164ebc07080df004a0374004c04b001200fa005c007011100160008121000a1b7438580831a96138c85b8084801301a470c4005800e0df2000c0c5024226bc5608009000a00045da83d3063e2f845f8877b015a00545f24009800a00245054001809e0274a6d80010ac60152002c0c5000e001409089af006a002c3818073002652848c38e2101f9004e01180511a96031c5f2400b805a011c09083f9088a0fdc054800500c600d404f87030e02023405d85950b3600ec009802f001608ac6ca827e805f011c031812107ee0fe400287030176027c04685950b3600ec38086fd005a111419f89af006a097c01982d7074200ba01dc445046a0da416486b3210e4f2a019c007008e00d416e8c29204a18f4028402d82420fe41fb83bf005a) (q (ReplayFast.packedGroup 1 0x4a4183808e800704a400380010676023c0008005000e2cec19d820b08820c64094801d135e282c5f08ac126a6000c3f580391f1a2fc400493a714c5) (ReplayFast.packedGroup 0 0x20cec00280070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32951 : (runProg 6 (evenMask 217) (s32951,get4 s32951 0) p32951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h38 h60 h62 h64 h80 h88 h102 h103 h104 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4609 u38 38) u60 60) u102 102) u124 124)
  have u81 := (R (R (R (R Z4610 u38 38) u60 60) u102 102) u124 124)
  have u33 := (R (R (R (R Z4611 u38 38) u60 60) u102 102) u124 124)
  have u97 := (R (R (R (R Z4612 u38 38) u60 60) u102 102) u124 124)
  have good : Claims4 f s32951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z719 u80 80),Z5153,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2499 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z163,Z3762,Z163,Z163⟩,⟨Z1019,Z5330,Z1019,Z1019⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6284,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2667,(R (R Z7438 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4781 u60 60) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1193,(R (R Z5480 u38 38) u102 102),Z1193,Z1193⟩,⟨(R u103 Z2021 103),Z6584,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u88 Z2873 88),Z7564,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z510,Z4955,Z510,Z510⟩,⟨Z1368,(R (R Z5654 u38 38) u102 102),Z1368,Z1368⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z6860 u104 104),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,Z5198,Z894,Z894⟩,⟨(R u93 Z1496 93),Z6008,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z187,Z3820,Z187,Z187⟩,⟨Z1035,(R (R Z5354 u38 38) u102 102),Z1035,Z1035⟩,⟨Z1758,(R (R Z6332 u16 16) u80 80),Z1758,Z1758⟩,⟨Z2731,(R (R Z7459 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z366,Z4838,Z366,Z366⟩,⟨(R u88 Z1242 88),Z5531,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z2110 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z7692,Z2946,Z2946⟩⟩,⟨⟨Z544,(R (R Z4999 u60 60) u124 124),Z544,Z544⟩,⟨Z1392,(R (R Z5699 u60 60) u124 124),Z1392,Z1392⟩,⟨(R u109 Z2320 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z934 u81 81),Z5236,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1528 93),Z6084,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2576 49),Z7318,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z249,Z3868,Z249,Z249⟩,⟨(R Z1117 u24 24),(R (R (R (R Z5387 u38 38) u60 60) u102 102) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1809 103),Z6380,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2787,(R (R Z7486 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4873 u38 38) u60 60) u102 102) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2176 108),(R (R Z6787 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3012,(R Z7742 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z563,(R (R Z5064 u38 38) u102 102),Z563,Z563⟩,⟨Z1414,Z5742,Z1414,Z1414⟩,⟨(R u109 Z2359 109),Z6955,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z986 u81 81),(R (R Z5281 u38 38) u102 102),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u29 Z1569 29),(R Z6204 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2614 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4738,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1161,(R (R Z5445 u38 38) u102 102),Z1161,Z1161⟩,⟨Z1848,Z6500,Z1848,Z1848⟩,⟨Z2828,Z7526,Z2828,Z2828⟩⟩,⟨⟨Z491,Z4921,Z491,Z491⟩,⟨Z1341,(R (R Z5605 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u108 Z2224 108),Z6815,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3050 u124 124),Z7784,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z605,Z5116,Z605,Z605⟩,⟨Z1444,(R (R (R (R Z5799 u38 38) u60 60) u102 102) u124 124),Z1444,Z1444⟩,⟨(R u109 Z2421 109),Z7085,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3495,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z724,(R (R Z5161 u38 38) u102 102),Z724,Z724⟩,⟨(R u93 Z1484 93),Z5956,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),Z7221,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z167,Z3767,Z167,Z167⟩,⟨Z1023,Z5339,Z1023,Z1023⟩,⟨(R u88 Z1643 88),(R (R Z6298 u16 16) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2676 u124 124),(R (R Z7442 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z340,(R (R Z4790 u38 38) u102 102),Z340,Z340⟩,⟨(R u88 Z1230 88),(R (R Z5496 u60 60) u124 124),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6608 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u88 Z2881 88),(R Z7589 u104 104),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z519,Z4973,Z519,Z519⟩,⟨Z1378,(R (R Z5663 u38 38) u102 102),Z1378,Z1378⟩,⟨(R u45 Z2297 45),Z6871,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z907 u17 17),Z5204,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1500,Z6024,Z1500,Z1500⟩,⟨(R u113 Z2549 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z191,Z3827,Z191,Z191⟩,⟨(R u29 Z1057 29),Z5363,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1762 u97 97),(R (R Z6340 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u62 Z2743 62),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4846 u60 60) u124 124),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1246 88),Z5538,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u109 Z2122 109),Z6766,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 Z2965 62),(R Z7707 u104 104),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z548,Z5014,Z548,Z548⟩,⟨Z1396,(R (R Z5708 u38 38) u102 102),Z1396,Z1396⟩,⟨(R u109 Z2324 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z957 u17 17),Z5246,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1534 93),Z6128,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2586 49),(R Z7345 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3876,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1122 88),(R (R Z5405 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1819,Z6396,Z1819,Z1819⟩,⟨Z2805,Z7491,Z2805,Z2805⟩⟩,⟨⟨Z459,(R (R Z4891 u60 60) u124 124),Z459,Z459⟩,⟨(R Z1304 u81 81),Z5580,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2187,(R (R Z6791 u16 16) u80 80),Z2187,Z2187⟩,⟨(R Z3023 u60 60),(R (R Z7747 u64 64) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z568,Z5078,Z568,Z568⟩,⟨Z1419,(R (R Z5751 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u45 Z2383 45),(R Z7013 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,(R (R Z5295 u60 60) u124 124),Z992,Z992⟩,⟨(R u93 Z1583 93),Z6224,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2626,(R (R Z7408 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z302,Z4745,Z302,Z302⟩,⟨(R Z1172 u24 24),(R (R Z5451 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u108 Z1858 108),Z6516,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2835,(R Z7530 u64 64),Z2835,Z2835⟩⟩,⟨⟨Z497,Z4938,Z497,Z497⟩,⟨Z1348,Z5616,Z1348,Z1348⟩,⟨Z2241,Z6833,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7805 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5124 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,(R (R Z5807 u38 38) u102 102),Z1451,Z1451⟩,⟨Z2435,Z7134,Z2435,Z2435⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),(R (R Z5175 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7251,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z177,Z3794,Z177,Z177⟩,⟨(R u88 Z1027 88),(R (R Z5343 u38 38) u102 102),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z1733 u33 33) u38 38),(R (R Z6310 u16 16) u80 80),(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R Z2680 u124 124),(R (R Z7447 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4810 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1234 88),(R (R Z5512 u38 38) u102 102),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2047,Z6656,Z2047,Z2047⟩,⟨(R u49 Z2895 49),(R Z7606 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z533,Z4979,Z533,Z533⟩,⟨Z1383,(R (R Z5674 u38 38) u102 102),Z1383,Z1383⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6882 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z5215,Z924,Z924⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6042 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2553 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3849,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2764,(R (R Z7474 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u88 Z391 88),Z4855,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1250 88),(R (R Z5548 u60 60) u124 124),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2156,Z6777,Z2156,Z2156⟩,⟨(R (R Z2993 u124 124) u126 126),Z7718,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z555,(R (R Z5028 u38 38) u102 102),Z555,Z555⟩,⟨Z1406,(R (R Z5719 u38 38) u102 102),Z1406,Z1406⟩,⟨Z2329,(R (R Z6944 u16 16) u80 80),Z2329,Z2329⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z962 u17 17),Z5257,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1555 29),Z6148,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2590 49),(R Z7369 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z281,Z3880,Z281,Z281⟩,⟨(R u88 Z1132 88),(R (R Z5416 u60 60) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1825,(R Z6420 u104 104),Z1825,Z1825⟩,⟨(R Z2813 u39 39),(R Z7500 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z472,(R (R Z4902 u60 60) u124 124),Z472,Z472⟩,⟨Z1322,Z5592,Z1322,Z1322⟩,⟨(R Z2210 u44 44),Z6800,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3042,Z7759,Z3042,Z3042⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5090,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1427,(R (R Z5760 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u45 Z2395 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3394⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z999,Z5306,Z999,Z999⟩,⟨(R u93 Z1593 93),Z6244,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2649 u60 60),(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z314,Z4753,Z314,Z314⟩,⟨(R u88 Z1179 88),Z5458,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1867 u104 104),Z6536,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2846,Z7537,Z2846,Z2846⟩⟩,⟨⟨Z502,(R (R Z4943 u38 38) u102 102),Z502,Z502⟩,⟨Z1353,(R (R Z5635 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u108 Z2273 108),Z6845,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3211,Z7834,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5135 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1461 u124 124),(R (R (R (R Z5815 u38 38) u60 60) u102 102) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7188 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨(R Z772 u80 80),(R (R Z5191 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1492 93),Z5988,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2525 49),(R Z7267 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z183,Z3810,Z183,Z183⟩,⟨Z1031,(R (R Z5349 u60 60) u124 124),Z1031,Z1031⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2713 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,(R (R Z4823 u60 60) u124 124),Z353,Z353⟩,⟨(R u88 Z1238 88),Z5522,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R Z2052 u38 38) u39 39),Z6680,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u113 Z2933 113),(R Z7622 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z539,(R (R Z4988 u60 60) u124 124),Z539,Z539⟩,⟨Z1388,(R (R Z5679 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u109 Z2316 109),Z6903,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z930 u81 81),Z5224,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1508 29),Z6052,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2557 113),Z7310,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3855,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R (R Z5379 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u103 Z1796 103),Z6364,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2783 u102 102),(R (R Z7481 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4865 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1254,(R (R Z5555 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u108 Z2166 108),(R (R Z6782 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2997 u126 126),(R Z7731 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z559,(R (R Z5051 u60 60) u124 124),Z559,Z559⟩,⟨Z1410,Z5732,Z1410,Z1410⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6949,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,Z5267,Z980,Z980⟩,⟨(R u29 Z1565 29),Z6180,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2604 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,⟨(R u88 Z1137 88),(R (R Z5434 u38 38) u102 102),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1834,Z6440,Z1834,Z1834⟩,⟨(R u103 Z2821 103),Z7517,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z480,Z4910,Z480,Z480⟩,⟨Z1332,Z5598,Z1332,Z1332⟩,⟨(R u108 Z2219 108),Z6807,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3046 u124 124),(R Z7771 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u108 Z595 108),Z5101,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1439 u60 60),Z5785,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2411 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3413⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,⟨Z1009,(R (R Z5318 u38 38) u102 102),Z1009,Z1009⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6264 u104 104),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2653 u60 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z325 u39 39),Z4768,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1186,(R (R Z5474 u38 38) u102 102),Z1186,Z1186⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6556,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7555,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z506,(R (R Z4949 u60 60) u124 124),Z506,Z506⟩,⟨Z1357,(R (R Z5647 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u108 Z2281 108),Z6853,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z694 u16 16),(R (R Z5145 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z5851 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z720 u80 80),(R (R Z5154 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5870 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7205,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z164,Z3763,Z164,Z164⟩,⟨(R u88 Z1020 88),(R (R Z5331 u38 38) u102 102),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6288,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2670,(R (R Z7439 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z334,Z4783,Z334,Z334⟩,⟨Z1200,Z5488,Z1200,Z1200⟩,⟨(R u103 Z2022 103),Z6588,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u88 Z2875 88),(R Z7580 u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z511,(R (R Z4957 u38 38) u102 102),Z511,Z511⟩,⟨Z1369,Z5656,Z1369,Z1369⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z6861 u104 104),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z901,(R (R Z5199 u38 38) u102 102),Z901,Z901⟩,⟨(R u93 Z1497 93),Z6012,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z188,Z3821,Z188,Z188⟩,⟨Z1039,Z5358,Z1039,Z1039⟩,⟨(R (R Z1759 u97 97) u102 102),(R (R Z6334 u16 16) u80 80),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2734,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4839,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1243 88),(R (R Z5533 u38 38) u102 102),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 Z2115 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2952 62),(R Z7697 u104 104),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z545,(R (R Z5003 u38 38) u102 102),Z545,Z545⟩,⟨Z1393,Z5701,Z1393,Z1393⟩,⟨(R u109 Z2321 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3319⟩⟩,⟨⟨⟨Z87,Z3615,Z87,Z87⟩,⟨Z936,(R (R Z5238 u38 38) u102 102),Z936,Z936⟩,⟨(R u93 Z1529 93),Z6096,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2577 49),(R Z7319 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z258,Z3873,Z258,Z258⟩,⟨(R Z1118 u24 24),(R (R Z5389 u38 38) u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1810 103),Z6384,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2791,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4875 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),Z5571,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2177 108),(R (R Z6788 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3016,(R Z7743 u104 104),Z3016,Z3016⟩⟩,⟨⟨Z564,(R (R Z5070 u60 60) u124 124),Z564,Z564⟩,⟨Z1415,(R (R Z5744 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u109 Z2362 109),(R Z6958 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z988 u81 81),(R (R (R (R Z5282 u38 38) u60 60) u102 102) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1580 93),Z6212,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2615 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4739,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1167,Z5447,Z1167,Z1167⟩,⟨(R u108 Z1852 108),(R Z6502 u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u103 Z2830 103),Z7527,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z492,Z4926,Z492,Z492⟩,⟨Z1344,Z5607,Z1344,Z1344⟩,⟨(R u108 Z2225 108),(R Z6817 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3051,(R Z7786 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u108 Z606 108),Z5117,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1445,(R (R Z5801 u38 38) u102 102),Z1445,Z1445⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7089,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z745 u16 16),(R (R (R (R Z5162 u38 38) u60 60) u102 102) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),Z5960,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R Z7240 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z3769,Z172,Z172⟩,⟨Z1024,Z5340,Z1024,Z1024⟩,⟨(R u88 Z1647 88),(R (R Z6300 u16 16) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2677,(R (R (R Z7443 u16 16) u64 64) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4796 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1231 88),(R (R Z5500 u60 60) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6612 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u88 Z2884 88),Z7594,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z522,Z4975,Z522,Z522⟩,⟨Z1380,(R (R Z5669 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u45 Z2301 45),Z6872,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z908 u17 17),(R (R Z5205 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1501 29),(R Z6028 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2550 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z192,Z3829,Z192,Z192⟩,⟨(R Z1065 u17 17),(R (R Z5364 u38 38) u102 102),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6341 u16 16) u80 80),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u62 Z2749 62),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z380,Z4848,Z380,Z380⟩,⟨(R u88 Z1247 88),(R (R Z5539 u60 60) u124 124),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u109 Z2128 109),Z6768,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2970 u60 60),(R Z7709 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z550,(R (R Z5018 u60 60) u124 124),Z550,Z550⟩,⟨Z1400,(R (R Z5714 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2325 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z958 u17 17),Z5248,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R Z1552 u126 126),Z6132,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2587 49),Z7350,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3877,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1124 88),(R (R Z5409 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1821,Z6408,Z1821,Z1821⟩,⟨(R Z2808 u39 39),Z7492,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z460,(R (R Z4895 u60 60) u124 124),Z460,Z460⟩,⟨Z1307,(R (R Z5581 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2189,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2189,Z2189⟩,⟨(R Z3024 u60 60),Z7756,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z573,(R (R Z5079 u38 38) u102 102),Z573,Z573⟩,⟨Z1421,(R (R Z5754 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u45 Z2385 45),(R (R Z7015 u64 64) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z993,(R (R Z5300 u60 60) u124 124),Z993,Z993⟩,⟨(R u93 Z1590 93),Z6228,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,(R (R Z7409 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z305,(R (R Z4748 u60 60) u124 124),Z305,Z305⟩,⟨(R u88 Z1175 88),Z5453,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u108 Z1859 108),Z6520,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2840,Z7533,Z2840,Z2840⟩⟩,⟨⟨Z498,Z4939,Z498,Z498⟩,⟨Z1349,(R (R Z5618 u38 38) u102 102),Z1349,Z1349⟩,⟨(R u108 Z2269 108),Z6834,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7806 u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5126,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1453,(R (R (R (R Z5808 u38 38) u60 60) u102 102) u124 124),Z1453,Z1453⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7151 u64 64) u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z750,Z5177,Z750,Z750⟩,⟨(R u93 Z1489 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2522,Z7259,Z2522,Z2522⟩⟩,⟨⟨Z178,Z3797,Z178,Z178⟩,⟨(R u88 Z1028 88),Z5345,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1734 u33 33) u38 38),(R (R Z6312 u16 16) u80 80),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u49 Z2682 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4815,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1235 88),Z5517,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2048,Z6668,Z2048,Z2048⟩,⟨(R u49 Z2908 49),(R Z7607 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z535,Z4980,Z535,Z535⟩,⟨Z1384,(R (R Z5675 u38 38) u102 102),Z1384,Z1384⟩,⟨(R u109 Z2313 109),(R Z6883 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R Z5219 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1505 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3850,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R (R Z5373 u38 38) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2773,(R (R Z7477 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4856 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u88 Z1251 88),Z5550,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R Z2159 u44 44),(R Z6778 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7720,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z556,(R (R Z5039 u60 60) u124 124),Z556,Z556⟩,⟨Z1407,(R (R Z5721 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u45 Z2330 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3635,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z967,(R (R Z5259 u38 38) u102 102),Z967,Z967⟩,⟨(R u29 Z1556 29),Z6172,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2591 49),(R Z7372 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z284,Z3881,Z284,Z284⟩,⟨(R u88 Z1133 88),(R (R Z5422 u38 38) u102 102),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1828,Z6428,Z1828,Z1828⟩,⟨Z2815,Z7512,Z2815,Z2815⟩⟩,⟨⟨Z475,Z4907,Z475,Z475⟩,⟨Z1323,Z5594,Z1323,Z1323⟩,⟨(R Z2211 u44 44),Z6801,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3043,Z7760,Z3043,Z3043⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5093 u38 38) u102 102),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1430,(R (R Z5776 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u45 Z2398 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3395⟩⟩,⟨⟨⟨Z147,Z3722,Z147,Z147⟩,⟨Z1003,(R (R Z5307 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u93 Z1594 93),Z6252,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2650 u60 60),(R (R Z7417 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z317,Z4756,Z317,Z317⟩,⟨(R u88 Z1180 88),(R (R Z5461 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1871,(R Z6540 u104 104),Z1871,Z1871⟩,⟨Z2852,Z7552,Z2852,Z2852⟩⟩,⟨⟨Z503,Z4946,Z503,Z503⟩,⟨Z1354,Z5639,Z1354,Z1354⟩,⟨(R u108 Z2275 108),Z6846,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3229,(R Z7842 u64 64),Z3229,Z3229⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5137,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1462 u124 124),Z5842,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7191 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3527,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u80 80),Z5193,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5992,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2526 49),(R (R Z7271 u64 64) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z184,Z3813,Z184,Z184⟩,⟨(R u88 Z1032 88),Z5351,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1752,(R (R Z6326 u16 16) u80 80),Z1752,Z1752⟩,⟨(R u113 Z2719 113),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z4828,Z354,Z354⟩,⟨(R u88 Z1239 88),(R (R Z5523 u38 38) u102 102),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6692,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u113 Z2934 113),Z7630,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z541,Z4991,Z541,Z541⟩,⟨Z1389,Z5687,Z1389,Z1389⟩,⟨(R u109 Z2317 109),Z6911,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z931 u81 81),(R (R Z5226 u38 38) u102 102),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6060,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2558 113),Z7311,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3857,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,Z5381,Z1105,Z1105⟩,⟨(R u103 Z1797 103),Z6366,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4869 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5556 u38 38) u60 60) u102 102) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2173 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7733 u104 104),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z560,(R (R Z5055 u60 60) u124 124),Z560,Z560⟩,⟨Z1411,(R (R Z5735 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2336 45),Z6950,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z983 u81 81),(R (R Z5274 u60 60) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u29 Z1566 29),Z6184,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2605 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z294,Z3886,Z294,Z294⟩,⟨Z1138,(R (R Z5440 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1837,Z6444,Z1837,Z1837⟩,⟨Z2822,Z7519,Z2822,Z2822⟩⟩,⟨⟨Z483,Z4911,Z483,Z483⟩,⟨Z1335,(R (R Z5599 u38 38) u102 102),Z1335,Z1335⟩,⟨(R u108 Z2220 108),Z6809,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3047 u124 124),(R Z7773 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z599,(R (R Z5106 u38 38) u102 102),Z599,Z599⟩,⟨Z1440,(R (R Z5787 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2412 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3417⟩⟩,⟨⟨⟨Z160,Z3758,Z160,Z160⟩,⟨(R u88 Z1016 88),(R (R Z5324 u60 60) u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6272,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2654 u60 60),(R (R Z7434 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z328,Z4772,Z328,Z328⟩,⟨Z1187,(R (R Z5476 u38 38) u102 102),Z1187,Z1187⟩,⟨(R u103 Z2015 103),Z6564,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2867,(R Z7556 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z507,Z4951,Z507,Z507⟩,⟨Z1358,Z5649,Z1358,Z1358⟩,⟨(R u108 Z2283 108),(R Z6855 u64 64),(R u108 Z2283 108),(R u108 Z2283 108)⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z695 u16 16),Z5147,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z721 u80 80),(R (R Z5158 u38 38) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),Z5874,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z7206,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z165,Z3764,Z165,Z165⟩,⟨(R u88 Z1021 88),Z5333,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u88 Z1637 88),(R (R Z6294 u16 16) u80 80),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2673,(R (R Z7440 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z335 103),Z4788,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1228 88),(R (R Z5491 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6592,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2877,Z7582,Z2877,Z2877⟩⟩,⟨⟨Z512,(R (R Z4963 u60 60) u124 124),Z512,Z512⟩,⟨Z1370,(R (R Z5660 u60 60) u124 124),Z1370,Z1370⟩,⟨(R (R u108 Z2293 108) u124 124),(R (R Z6862 u64 64) u104 104),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3555,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z905 u17 17),Z5201,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1498 93),Z6016,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2531 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z189,Z3823,Z189,Z189⟩,⟨(R u29 Z1044 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1760 u97 97) u102 102),(R (R Z6336 u16 16) u80 80),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u62 Z2736 62),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4840 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1244 88),Z5535,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u109 Z2116 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u62 Z2953 62),(R Z7704 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z546,(R (R Z5009 u60 60) u124 124),Z546,Z546⟩,⟨Z1394,(R (R Z5702 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u109 Z2322 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,⟨Z941,Z5243,Z941,Z941⟩,⟨(R u93 Z1531 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2578 49),Z7323,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z261,Z3874,Z261,Z261⟩,⟨(R Z1119 u24 24),Z5399,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1815 u97 97),Z6388,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2796,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4886 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1292 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2178 108),(R (R Z6789 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3018,(R Z7745 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z565,Z5072,Z565,Z565⟩,⟨Z1416,(R (R Z5747 u60 60) u124 124),Z1416,Z1416⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6984 u104 104),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R (R Z5284 u38 38) u102 102),Z989,Z989⟩,⟨(R u93 Z1581 93),Z6216,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4740,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1169 u24 24),Z5448,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u108 Z1853 108),(R Z6504 u104 104),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2831,Z7528,Z2831,Z2831⟩⟩,⟨⟨Z495,(R (R Z4934 u60 60) u124 124),Z495,Z495⟩,⟨Z1345,Z5610,Z1345,Z1345⟩,⟨Z2229,Z6829,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7795 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z5118 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1447,(R (R (R (R Z5804 u38 38) u60 60) u102 102) u124 124),Z1447,Z1447⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7092,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R (R Z5164 u38 38) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),Z5964,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z7242,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z173,Z3771,Z173,Z173⟩,⟨Z1025,Z5341,Z1025,Z1025⟩,⟨(R u88 Z1650 88),(R (R Z6306 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2678 u124 124),(R (R Z7444 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4804 u38 38) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1232 88),(R (R Z5503 u60 60) u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6616 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2887 u104 104),(R Z7597 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z524,(R (R Z4976 u60 60) u124 124),Z524,Z524⟩,⟨Z1381,Z5671,Z1381,Z1381⟩,⟨(R u45 Z2302 45),(R Z6873 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,Z5207,Z920,Z920⟩,⟨(R u29 Z1502 29),Z6032,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2551 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z193,Z3830,Z193,Z193⟩,⟨(R u93 Z1070 93),Z5367,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R (R Z6342 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u62 Z2752 62),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4850 u38 38) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1248 88),Z5541,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R Z2133 u97 97),Z6770,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2982,(R Z7710 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z551,(R (R Z5025 u38 38) u102 102),Z551,Z551⟩,⟨Z1401,Z5716,Z1401,Z1401⟩,⟨(R u109 Z2326 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z959 u17 17),(R (R Z5249 u38 38) u102 102),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1553,Z6136,Z1553,Z1553⟩,⟨(R u49 Z2588 49),(R Z7354 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z275,Z3878,Z275,Z275⟩,⟨(R u88 Z1125 88),Z5411,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1822,Z6412,Z1822,Z1822⟩,⟨Z2809,Z7495,Z2809,Z2809⟩⟩,⟨⟨Z466,Z4897,Z466,Z466⟩,⟨Z1309,(R (R Z5585 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2205,Z6793,Z2205,Z2205⟩,⟨Z3037,Z7757,Z3037,Z3037⟩⟩,⟨⟨Z579,Z5081,Z579,Z579⟩,⟨Z1424,(R (R Z5757 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u45 Z2386 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,Z5302,Z997,Z997⟩,⟨(R u93 Z1591 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2641,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2641,Z2641⟩⟩,⟨⟨Z306,Z4750,Z306,Z306⟩,⟨(R u88 Z1177 88),(R (R Z5455 u38 38) u102 102),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1860,Z6524,Z1860,Z1860⟩,⟨Z2841,Z7535,Z2841,Z2841⟩⟩,⟨⟨Z499,Z4940,Z499,Z499⟩,⟨Z1350,(R (R Z5621 u38 38) u102 102),Z1350,Z1350⟩,⟨(R u108 Z2270 108),(R Z6838 u64 64),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7809 u104 104),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5129 u38 38) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1456,(R (R (R (R Z5811 u38 38) u60 60) u102 102) u124 124),Z1456,Z1456⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7170,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z767,(R (R Z5180 u60 60) u124 124),Z767,Z767⟩,⟨(R u93 Z1490 93),Z5976,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),(R Z7264 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z181,Z3799,Z181,Z181⟩,⟨Z1029,Z5347,Z1029,Z1029⟩,⟨(R (R Z1735 u33 33) u38 38),(R (R Z6316 u16 16) u80 80),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u49 Z2694 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4817 u38 38) u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1236 88),(R (R Z5518 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2049,(R Z6672 u64 64),Z2049,Z2049⟩,⟨(R u113 Z2921 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z536,Z4981,Z536,Z536⟩,⟨Z1385,(R (R Z5676 u38 38) u102 102),Z1385,Z1385⟩,⟨(R u109 Z2314 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z5221,Z927,Z927⟩,⟨(R u29 Z1506 29),Z6046,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2555 113),Z7307,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3852,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z5376,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1789 u33 33),Z6352,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z406,Z4858,Z406,Z406⟩,⟨(R u88 Z1252 88),(R (R Z5552 u38 38) u102 102),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u108 Z2164 108),(R (R Z6779 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7722 u64 64),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z557,(R (R Z5044 u60 60) u124 124),Z557,Z557⟩,⟨Z1408,(R (R (R (R Z5722 u38 38) u60 60) u102 102) u124 124),Z1408,Z1408⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6946,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z970,Z5264,Z970,Z970⟩,⟨(R u29 Z1557 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2602 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z285,Z3882,Z285,Z285⟩,⟨(R u88 Z1134 88),(R (R Z5428 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1830,Z6432,Z1830,Z1830⟩,⟨(R u103 Z2816 103),Z7513,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z477,Z4908,Z477,Z477⟩,⟨Z1327,(R (R Z5595 u60 60) u124 124),Z1327,Z1327⟩,⟨(R Z2212 u44 44),Z6803,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3044,Z7763,Z3044,Z3044⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5095,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1434,(R (R Z5780 u60 60) u124 124),Z1434,Z1434⟩,⟨(R u109 Z2409 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3397⟩⟩,⟨⟨⟨Z148,Z3733,Z148,Z148⟩,⟨Z1004,Z5309,Z1004,Z1004⟩,⟨(R u93 Z1595 93),Z6256,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2651,(R (R Z7418 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z322 u39 39),Z4758,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1181 88),Z5463,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),Z6548,(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7553,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z504,Z4947,Z504,Z504⟩,⟨Z1355,(R (R Z5640 u60 60) u124 124),Z1355,Z1355⟩,⟨(R u108 Z2277 108),(R Z6847 u64 64),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7849,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5139 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1463 u124 124),(R (R Z5844 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u108 Z2467 108),(R (R Z7192 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u80 80),Z5194,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),Z5996,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2527 49),Z7280,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z185,Z3816,Z185,Z185⟩,⟨(R u88 Z1033 88),Z5352,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1753,(R (R Z6328 u16 16) u80 80),Z1753,Z1753⟩,⟨(R u113 Z2720 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,(R (R Z4835 u60 60) u124 124),Z357,Z357⟩,⟨(R u88 Z1240 88),Z5526,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 Z2084 45),Z6696,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),(R Z7689 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z542,Z4992,Z542,Z542⟩,⟨Z1390,(R (R Z5690 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u109 Z2318 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z932 u81 81),(R (R Z5232 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6072 u104 104),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2574,Z7314,Z2574,Z2574⟩⟩,⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1114,(R (R Z5383 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u103 Z1798 103),Z6368,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7484 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4870 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1278 u17 17),(R (R Z5558 u38 38) u102 102),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u108 Z2174 108),(R (R Z6784 u16 16) u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2999,Z7738,Z2999,Z2999⟩⟩,⟨⟨Z561,Z5058,Z561,Z561⟩,⟨Z1412,Z5737,Z1412,Z1412⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6953,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z984 u81 81),(R (R Z5278 u38 38) u102 102),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u29 Z1567 29),Z6192,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2612 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4734,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1146,Z5442,Z1146,Z1146⟩,⟨(R u108 Z1846 108),(R Z6448 u64 64),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u103 Z2823 103),(R Z7521 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z486,Z4915,Z486,Z486⟩,⟨Z1336,Z5603,Z1336,Z1336⟩,⟨(R u108 Z2222 108),(R Z6810 u104 104),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3048 u124 124),(R Z7774 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5112 u60 60) u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1441,(R (R Z5796 u38 38) u102 102),Z1441,Z1441⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7082,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3422⟩⟩,⟨⟨⟨Z161,Z3759,Z161,Z161⟩,⟨Z1017,Z5327,Z1017,Z1017⟩,⟨(R (R Z1629 u16 16) u64 64),Z6276,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2660,(R (R Z7435 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z330 103),Z4773,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1190,(R (R Z5477 u38 38) u102 102),Z1190,Z1190⟩,⟨(R u103 Z2016 103),(R Z6572 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u88 Z2870 88),Z7558,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z508,Z4952,Z508,Z508⟩,⟨Z1359,(R (R Z5651 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u108 Z2286 108),(R Z6857 u104 104),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3242⟩,⟨⟨Z715,(R (R Z5148 u38 38) u102 102),Z715,Z715⟩,⟨(R u29 Z1469 29),(R (R Z5857 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2491 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z722,(R (R Z5159 u38 38) u102 102),Z722,Z722⟩,⟨(R (R u29 Z1483 29) u61 61),Z5938,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2507 113),Z7209,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z166,Z3765,Z166,Z166⟩,⟨(R u88 Z1022 88),(R (R Z5337 u60 60) u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u88 Z1641 88),(R (R Z6296 u16 16) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2675 u124 124),(R (R Z7441 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z336 103),Z4789,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1229 88),Z5493,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6596,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u88 Z2879 88),(R Z7587 u64 64),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z518,Z4968,Z518,Z518⟩,⟨Z1375,Z5662,Z1375,Z1375⟩,⟨(R (R u108 Z2294 108) u124 124),Z6869,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z906 u17 17),Z5202,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1499 93),Z6020,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2532 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z190,Z3825,Z190,Z190⟩,⟨(R u29 Z1051 29),Z5362,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z6338 u16 16) u80 80),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2738,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2738,Z2738⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4842,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1245 88),Z5536,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u109 Z2121 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2964 62),(R Z7706 u104 104),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z547,Z5011,Z547,Z547⟩,⟨Z1395,(R (R Z5706 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2323 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z953,(R (R Z5244 u60 60) u124 124),Z953,Z953⟩,⟨(R u93 Z1532 93),Z6120,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2579 49),(R Z7331 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z264,Z3875,Z264,Z264⟩,⟨(R Z1121 u24 24),(R (R Z5400 u60 60) u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1818,Z6392,Z1818,Z1818⟩,⟨Z2802,Z7490,Z2802,Z2802⟩⟩,⟨⟨Z455,Z4888,Z455,Z455⟩,⟨(R u93 Z1293 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,(R (R Z6790 u16 16) u80 80),Z2182,Z2182⟩,⟨(R Z3022 u60 60),(R Z7746 u104 104),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z567,Z5075,Z567,Z567⟩,⟨Z1418,Z5749,Z1418,Z1418⟩,⟨Z2382,Z6989,Z2382,Z2382⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z991,Z5294,Z991,Z991⟩,⟨(R u93 Z1582 93),Z6220,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2617 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,(R (R Z4742 u38 38) u102 102),Z300,Z300⟩,⟨(R Z1170 u24 24),Z5449,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1854,Z6512,Z1854,Z1854⟩,⟨(R u103 Z2833 103),Z7529,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z496,Z4936,Z496,Z496⟩,⟨Z1347,(R (R Z5614 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2235,(R Z6831 u104 104),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7796 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u108 Z611 108),Z5123,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1450,(R (R Z5806 u38 38) u102 102),Z1450,Z1450⟩,⟨(R u109 Z2424 109),(R Z7120 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z5172,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),Z5968,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2515 113),Z7248,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z176,Z3793,Z176,Z176⟩,⟨(R u88 Z1026 88),Z5342,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1655 u80 80),(R (R Z6308 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2679 u124 124),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z343,Z4806,Z343,Z343⟩,⟨(R u88 Z1233 88),(R (R Z5507 u60 60) u124 124),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u103 Z2029 103),(R Z6620 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2893,(R Z7604 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z531,Z4978,Z531,Z531⟩,⟨Z1382,(R (R Z5673 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u45 Z2305 45),Z6875,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z923,(R (R Z5213 u38 38) u102 102),Z923,Z923⟩,⟨(R u29 Z1503 29),Z6036,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2552 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z5368,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6344 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2757 u38 38),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u88 Z385 88),Z4853,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1249 88),(R (R Z5542 u38 38) u102 102),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2136,(R Z6771 u104 104),Z2136,Z2136⟩,⟨Z2992,(R (R Z7711 u64 64) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z554,(R (R (R (R Z5026 u38 38) u60 60) u102 102) u124 124),Z554,Z554⟩,⟨Z1404,(R (R Z5718 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u109 Z2328 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z960 u17 17),(R (R Z5255 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1554 29),(R Z6140 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2589 49),(R Z7361 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z276,Z3879,Z276,Z276⟩,⟨Z1127,(R (R Z5412 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1824,Z6416,Z1824,Z1824⟩,⟨(R Z2810 u39 39),Z7498,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z471,(R (R Z4898 u60 60) u124 124),Z471,Z471⟩,⟨Z1321,Z5587,Z1321,Z1321⟩,⟨Z2209,Z6795,Z2209,Z2209⟩,⟨Z3038,(R Z7758 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5085 u60 60) u124 124),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1425,(R (R (R (R Z5758 u38 38) u60 60) u102 102) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2394 45),Z7054,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3393⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,⟨Z998,(R (R Z5304 u60 60) u124 124),Z998,Z998⟩,⟨(R u93 Z1592 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2647,(R (R Z7412 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z308,Z4752,Z308,Z308⟩,⟨(R u88 Z1178 88),Z5457,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u108 Z1864 108),Z6528,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2843,Z7536,Z2843,Z2843⟩⟩,⟨⟨Z501,Z4941,Z501,Z501⟩,⟨Z1352,(R (R (R (R Z5622 u38 38) u60 60) u102 102) u124 124),Z1352,Z1352⟩,⟨(R u108 Z2272 108),(R Z6840 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7817 u64 64) u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5131,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1460,(R (R Z5813 u38 38) u102 102),Z1460,Z1460⟩,⟨(R (R Z2459 u16 16) u64 64),Z7182,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3506,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z771 u80 80),(R (R Z5187 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),Z5980,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2524 49),(R Z7266 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z182,Z3800,Z182,Z182⟩,⟨Z1030,Z5348,Z1030,Z1030⟩,⟨(R Z1736 u33 33),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2708 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z347,Z4819,Z347,Z347⟩,⟨(R u88 Z1237 88),Z5521,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2050,Z6676,Z2050,Z2050⟩,⟨(R u113 Z2927 113),Z7620,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z537,(R (R Z4982 u38 38) u102 102),Z537,Z537⟩,⟨Z1386,(R (R (R (R Z5677 u38 38) u60 60) u102 102) u124 124),Z1386,Z1386⟩,⟨(R u109 Z2315 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,Z5223,Z929,Z929⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6048,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2556 113),Z7309,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1091 u81 81),Z5378,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6360,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2782 u126 126),(R (R Z7480 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4859 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1253 88),(R (R Z5553 u38 38) u102 102),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u108 Z2165 108),(R (R Z6780 u16 16) u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2996 u124 124),Z7727,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z558,(R (R Z5048 u60 60) u124 124),Z558,Z558⟩,⟨Z1409,(R (R Z5724 u38 38) u102 102),Z1409,Z1409⟩,⟨(R u45 Z2333 45),Z6948,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,(R (R Z5265 u60 60) u124 124),Z979,Z979⟩,⟨(R u29 Z1564 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),(R Z7387 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,Z3883,Z287,Z287⟩,⟨(R u88 Z1135 88),Z5433,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1831,Z6436,Z1831,Z1831⟩,⟨(R u103 Z2819 103),Z7516,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z478,Z4909,Z478,Z478⟩,⟨Z1330,Z5597,Z1330,Z1330⟩,⟨(R u108 Z2217 108),(R Z6805 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3045,(R Z7770 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z593,(R (R Z5099 u60 60) u124 124),Z593,Z593⟩,⟨(R Z1437 u60 60),(R (R Z5783 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7076 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3399⟩⟩,⟨⟨⟨Z158,Z3735,Z158,Z158⟩,⟨Z1005,(R (R Z5311 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1606,Z6260,Z1606,Z1606⟩,⟨(R Z2652 u60 60),(R (R Z7421 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4765 u60 60) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1184 88),Z5472,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6552,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7554,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z505,Z4948,Z505,Z505⟩,⟨Z1356,(R (R Z5644 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u108 Z2279 108),(R Z6848 u104 104),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z671,Z5141,Z671,Z671⟩,⟨(R Z1464 u124 124),(R (R Z5847 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u108 Z2473 108),(R (R Z7193 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,Z5197,Z776,Z776⟩,⟨(R u93 Z1495 93),(R Z6000 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),(R Z7282 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z186,Z3818,Z186,Z186⟩,⟨(R u88 Z1034 88),Z5353,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1754,(R (R Z6330 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2726 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z360,Z4837,Z360,Z360⟩,⟨(R u88 Z1241 88),(R (R Z5529 u60 60) u124 124),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u45 Z2095 45),Z6704,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2942,Z7691,Z2942,Z2942⟩⟩,⟨⟨Z543,Z4997,Z543,Z543⟩,⟨Z1391,(R (R Z5695 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u109 Z2319 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z933 u81 81),Z5234,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1527 93),Z6080,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2575,Z7316,Z2575,Z2575⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R Z1116 u24 24),(R (R Z5386 u38 38) u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1808 103),Z6378,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4872 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),Z5566,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2175 108),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3011,(R Z7740 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z562,Z5061,Z562,Z562⟩,⟨Z1413,(R (R Z5740 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2356 109),Z6954,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z985 u81 81),(R (R Z5279 u38 38) u102 102),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u29 Z1568 29),Z6200,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2613 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4737,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1148,Z5444,Z1148,Z1148⟩,⟨Z1847,Z6496,Z1847,Z1847⟩,⟨(R u103 Z2827 103),Z7522,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z488,(R (R Z4918 u60 60) u124 124),Z488,Z488⟩,⟨Z1337,Z5604,Z1337,Z1337⟩,⟨(R u108 Z2223 108),Z6812,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3049 u124 124),(R (R Z7775 u64 64) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u108 Z601 108),Z5114,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1442,(R (R Z5798 u38 38) u102 102),Z1442,Z1442⟩,⟨(R u109 Z2420 109),Z7084,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3424⟩⟩,⟨⟨⟨Z162,Z3760,Z162,Z162⟩,⟨Z1018,Z5329,Z1018,Z1018⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6280,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2666,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2666,Z2666⟩⟩,⟨⟨Z331,(R (R Z4775 u38 38) u102 102),Z331,Z331⟩,⟨Z1192,(R (R (R (R Z5478 u38 38) u60 60) u102 102) u124 124),Z1192,Z1192⟩,⟨(R u103 Z2019 103),Z6580,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2871,(R Z7560 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z509,Z4953,Z509,Z509⟩,⟨Z1360,Z5653,Z1360,Z1360⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z6858 u104 104),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3244⟩,⟨⟨(R Z718 u80 80),Z5150,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5861 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2496 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32951 ok32951)
