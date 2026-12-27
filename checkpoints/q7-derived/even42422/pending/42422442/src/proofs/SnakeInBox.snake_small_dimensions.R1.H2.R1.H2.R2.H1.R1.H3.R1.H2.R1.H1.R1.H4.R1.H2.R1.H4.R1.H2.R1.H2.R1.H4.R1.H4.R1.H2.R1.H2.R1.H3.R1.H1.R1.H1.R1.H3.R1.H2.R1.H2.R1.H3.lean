import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s37538 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 109962840309806) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8855446067257749012544) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 78074720927756) (lf 7449976939) (lf 7449976939))) (node (node (lf 94568470151309) (lf 3408241) (lf 94568470151309) (lf 94568470151309)) (node (lf 30239992635415) (lf 6715326497336932417564) (lf 30239992635415) (lf 30239992635415)) (node (lf 133055269994707) (lf 85221547114508) (lf 133055269994707) (lf 133055269994707)) (node (lf 16175194349) (lf 101166210285606) (lf 16175194349) (lf 16175194349))) (node (node (lf 253979) (lf 954873077803057187) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 1008893184392675358) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 936839992360697894) (lf 1826971) (lf 1826971)) (lf 2023609)) (node (node (lf 127005338443943) (lf 9371864802941729341456) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736546106405347394) (lf 963864884029276204) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7852597349) (lf 138002668650576) (lf 7852597349) (lf 7852597349)) (lf 3408145))) (node (node (node (lf 78582687194285503361908741) (lf 3539277) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1071961176664260750) (lf 131953475846196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523106831) (lf 8855446073854818779212) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 91268994875406) (lf 7315693645) (lf 7315693645))) (node (node (lf 10671497359) (lf 3219847) (lf 10671497359) (lf 10671497359)) (node (lf 9076653869361651826838) (lf 8855247889082935050268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 10403086356) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880275) (lf 13154058308) (lf 16577880275) (lf 16577880275))) (node (node (lf 10551960982613777399830) (lf 131951059927056) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 9371720700947792756776) (lf 4362592287) (lf 4362592287)) (node (lf 761885) (lf 13959913552) (lf 761885) (lf 761885)) (lf 1720444884563640382)) (node (node (lf 31338833158153) (lf 10469621788) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964745) (lf 9371765740242601426990) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 1130533264412213352) (lf 16443547813) (lf 16443547813)) (lf 3490079))) (node (node (node (lf 9740205152083120300036) (lf 3342681) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339638464533) (lf 123158187999296) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192783) (lf 138004682096667) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994217999302828) (lf 114359142055956) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 114908697043081) (lf 10469531676) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115288703145) (lf 8855401011470265925660) (lf 106115288703145) (lf 106115288703145)) (node (lf 65426780905495) (lf 16845553686) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 130857453863016) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15101075613) (lf 7895963147455695224848) (lf 15101075613) (lf 15101075613)) (node (lf 17114325151) (lf 7822284270745919422504) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 891813891691561016) (lf 8523604047) (lf 8523604047)) (lf 1974465)) (node (node (lf 8560118005452542083208) (lf 117658348077086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 9371954891426951331886) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 8559928836122088685576) (lf 16577798375) (lf 16577798375)) (lf 3375405))) (node (node (node (lf 15944059559941) (lf 3309923) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915996881045) (lf 14227767374) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556881) (lf 1044920334828765192) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144046262788374758) (lf 7674737329858134196246) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12080873621) (lf 14227767331) (lf 12080873621) (lf 12080873621)) (node (lf 1548443) (lf 7896017198347805163550) (lf 1548443) (lf 1548443)) (node (lf 1549291054346977352) (lf 882795697320525860) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 17114783959) (lf 8560226107782356140102) (lf 17114783959) (lf 17114783959))) (node (node (lf 125905692598437) (lf 7822239221555506102288) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 7896161319033439420456) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 1130531062973005892) (lf 1843423) (lf 1843423)) (lf 3416479)) (node (node (lf 59926403915789) (lf 139649252048936) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181295691) (lf 9371864823832450269238) (lf 7181295691) (lf 7181295691)) (node (lf 13282128667113555558440) (lf 134149546344456) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (node (lf 61026049777679) (lf 117659421818926) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 963880277192065096) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059))) (node (node (lf 112161730035853) (lf 3539313) (lf 112161730035853) (lf 112161730035853)) (node (lf 65424633159703) (lf 6715371533333206204444) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158293) (lf 698140415144149006) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194321) (lf 129753513033766) (lf 16175194321) (lf 16175194321))) (node (node (lf 10478020865789331144716) (lf 92368640737296) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499765) (lf 8265105202209998159902) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 1130531060959739942) (lf 2056395) (lf 2056395)) (lf 16443580601)) (node (node (lf 12282355879) (lf 8855391997673941401616) (lf 12282355879) (lf 12282355879)) (node (lf 15503794375) (lf 9371900847131911159852) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 1098992668690514000) (lf 7315693605) (lf 7315693605)) (lf 3277077))) (node (node (node (lf 1630345) (lf 3539279) (lf 1630345) (lf 1630345)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 1144030862041055310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 114358739402766) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95668115996815) (lf 3441021) (lf 95668115996815) (lf 95668115996815)) (node (lf 31339772813353) (lf 8265006121918684200988) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653250196) (lf 1130512368053829652) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007157) (lf 127556637229126) (lf 2007157) (lf 2007157))) (node (node (lf 12819095703) (lf 8855139796094808195088) (lf 12819095703) (lf 12819095703)) (node (lf 8523341879) (lf 6715425583125804515368) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 15570526312) (lf 14832804045) (lf 14832804045)) (lf 17114783983)) (node (node (lf 10920940896786378440712) (lf 131951865233436) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120437257) (lf 9371810776238875213870) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1130537662727225452) (lf 7449944167) (lf 7449944167)) (lf 3260709))) (node (node (node (lf 13490069641) (lf 3539291) (lf 13490069641) (lf 13490069641)) (node (lf 93091568025198314593337380) (lf 13422411848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418185) (lf 1130485978969063432) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574767) (lf 7674728321559367811092) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 12080021539) (lf 1543675923) (lf 1543675923)) (node (lf 864792845495992488) (lf 6346436652957855711262) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804653068487) (lf 936833944711200790) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260727) (lf 7305793459875714990136) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 123158188507292) (lf 7084324422609508073488) (lf 123158188507292) (lf 123158188507292)) (node (lf 1441187619047702584) (lf 900812289685913640) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114603743) (lf 138001058037816) (lf 17114603743) (lf 17114603743)) (lf 3162371)) (node (node (lf 3154485291) (lf 94569274638376) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 7379562419573154644020) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 7674512142180183867400) (lf 16040911047) (lf 16040911047)) (lf 3359023))) (node (node (node (lf 42334217707533) (lf 3211625) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 17046683726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1080987069898653896) (lf 1130537656016338952) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144046262788341934) (lf 9076734915458884042774) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1237015) (lf 15033172003) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 819741998834958366) (lf 1564827) (lf 1564827)) (node (lf 761883) (lf 137999715860516) (lf 761883) (lf 761883)) (node (lf 16577650871) (lf 1044943972181147718) (lf 16577650871) (lf 16577650871))) (node (node (lf 1026919682631073957) (lf 7527136352371890192400) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117111747322053) (lf 8855401018067335692328) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 936857584546742342) (lf 942181) (lf 942181)) (lf 3547567)) (node (node (lf 11068532865973856059404) (lf 105564659515436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15705145547) (lf 8265096208204882935862) (lf 15705145547) (lf 15705145547)) (node (lf 132506789404873) (lf 8560172030501967134728) (lf 132506789404873) (lf 132506789404873)) (lf 3350935)))) (node (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 100067638165556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8117504253868195217548) (lf 8855446071655795523656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 8560226075896518934540) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 3162487) (lf 43432789811215) (lf 43432789811215)) (node (lf 100617327796375) (lf 8264898035527627112476) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 891797947900542990) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 108863999754296) (lf 16175145169) (lf 16175145169))) (node (node (lf 10537312397) (lf 100065222246416) (lf 10537312397) (lf 10537312397)) (node (lf 12953559221) (lf 9371954882630858309662) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 1107976778201088038) (lf 6510321749) (lf 6510321749)) (lf 2056435)) (node (node (lf 1035927981531660455) (lf 92369446043676) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535120453701) (lf 9372026947921477763116) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 127553751547992) (lf 15906709733) (lf 15906709733)) (lf 3375389))) (node (node (node (lf 1368215) (lf 3342675) (lf 1368215) (lf 1368215)) (node (lf 16308953267) (lf 123157516910646) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929432590) (lf 1080987063388209230) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 135249460641806) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 1405154423445291048) (lf 8265060165114212745244) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 48934106587159) (lf 1130533258775068692) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852433461) (lf 129756331606096) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671595665) (lf 7526983229984559317008) (lf 10671595665) (lf 10671595665)) (node (lf 12953575607) (lf 8264952085320225423400) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 16846258284) (lf 1826911) (lf 1826911)) (lf 9408965512754617893054)) (node (node (lf 128105521160359) (lf 95668115193886) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333810761) (lf 8265060175009817395246) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 6124949611188743929864) (lf 7986864231) (lf 7986864231)) (lf 3211559))) (node (node (node (lf 1006739467) (lf 3473761) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 131954818023496) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 16845438984) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291535) (lf 90170020102166) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 12885426211) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 7895963155152276619294) (lf 516147) (lf 516147)) (node (lf 1108003719927611542) (lf 1130533258909286422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975031351) (lf 8781587028970692018232) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 319523) (lf 7379481334988652527632) (lf 319523) (lf 319523)) (node (lf 175926223011896) (lf 8855337967672552390696) (lf 175926223011896) (lf 175926223011896)) (node (lf 17114587295) (lf 1130538758749208632) (lf 17114587295) (lf 17114587295)) (lf 3227907)) (node (node (lf 11745468587) (lf 105564391079976) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 7822320306140008218676) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15503777959) (lf 91268592222216) (lf 15503777959) (lf 15503777959)) (lf 3277107))) (node (node (node (lf 80999653353768227677749252) (lf 3178861) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424645268) (lf 139652204838996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 698140415009931276) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 108862657576996) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1252030385236402194) (lf 17046683683) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 2056371) (lf 864777995108745246) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 11140382747) (lf 1827037) (lf 1827037)) (node (lf 140204310323383) (lf 1062963868517204048) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 7527172381168909221904) (lf 1368103) (lf 1368103)) (node (lf 116561924391109) (lf 9372026945722454507560) (lf 116561924391109) (lf 116561924391109)) (node (lf 1925349) (lf 1044943975603830854) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 130304812884133) (lf 116559775957036) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 8265060184905422045248) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 936823495189987336) (lf 132506789388489) (lf 132506789388489)) (lf 3473729)))) (node (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 12080234548) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 1008918473160114252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 82472901722126) (lf 7584194661) (lf 7584194661))) (node (node (lf 43433863536651) (lf 3309943) (lf 43433863536651) (lf 43433863536651)) (node (lf 7010591510958326464662) (lf 8264916049926136627228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 738675560972320788) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896979) (lf 129754720993336) (lf 7986896979) (lf 7986896979))) (node (node (lf 8117414155484147122316) (lf 9664315408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 774711500119310376) (lf 12684992669) (lf 12684992669)) (node (lf 761941) (lf 13154607172) (lf 761941) (lf 761941)) (lf 208914457788476)) (node (node (lf 57727112241189) (lf 100066027552796) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852103) (lf 7084369475098456277038) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 138004682096728) (lf 16443613413) (lf 16443613413)) (lf 3522845))) (node (node (node (lf 1122313) (lf 3178841) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 112163071557696) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535523155985) (lf 8855446079352376918102) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080994218402152620) (lf 9076734911060837531662) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1225023080250834952) (lf 3473791) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12416639157) (lf 1008892084881047580) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 1130493676490096662) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 15570108504) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15100797073) (lf 9371657637358869921808) (lf 15100797073) (lf 15100797073)) (node (lf 12819292319) (lf 7896026211044618059816) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 16846323828) (lf 6510338079) (lf 6510338079)) (lf 17114734817)) (node (node (lf 128105521160329) (lf 109961766567966) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135164195684672269221896) (lf 1080959575597367342) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 6051171642093026263048) (lf 7986798631) (lf 7986798631)) (lf 3326247))) (node (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 117661435084876) (lf 103916265447573) (lf 103916265447573)) (node (lf 101553901283135817486237712) (lf 936833943771676680) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192058031) (lf 114359276273686) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190509573) (lf 13690830883) (lf 46731190509573) (lf 46731190509573)) (node (lf 11584834534455200006170) (lf 7379481342685233922078) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287348809) (lf 1130538756467507222) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783987) (lf 936856480538820676) (lf 17114783987) (lf 17114783987))) (node (node (lf 29140078370853) (lf 6715425569931664982032) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 8855355982071061905448) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 1130517868833275972) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3318163)) (node (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 9371846808334429126708) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129453998121) (lf 108860778528776) (lf 62129453998121) (lf 62129453998121)) (lf 3424567))) (node (node (node (lf 95118293082253) (lf 3244399) (lf 95118293082253) (lf 95118293082253)) (node (lf 65425170178103) (lf 131956428636256) (lf 65425170178103) (lf 65425170178103)) (node (lf 102158438002440724053245970) (lf 16845471756) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657386792662171728) (lf 129753378816036) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118209782210711) (lf 810743593928343587) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 918821190637289502) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 882796796832153638) (lf 1810587) (lf 1810587)) (node (lf 2023669) (lf 8781695128555888640080) (lf 2023669) (lf 2023669))) (node (node (lf 10847144907794660253730) (lf 8855337954478412857360) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1630279) (lf 864785691690139692) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1130534361642156102) (lf 1990891) (lf 1990891)) (lf 3195149)) (node (node (lf 1062944631225090188) (lf 139649520484396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724082885) (lf 1080969471202017344) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145129) (lf 9002947931467330224136) (lf 16175145129) (lf 16175145129)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 25841409253391) (lf 112161863598126) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 9371954901322555981888) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960523) (lf 90169349013516) (lf 7449960523) (lf 7449960523))) (node (node (lf 112160656195725) (lf 3457393) (lf 112160656195725) (lf 112160656195725)) (node (lf 65424633258023) (lf 8264852999531353325596) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 137998105247756) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 114360350015526) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1286299) (lf 117653516173379) (lf 1286299) (lf 1286299)) (node (lf 532541) (lf 1080950779504345118) (lf 532541) (lf 532541)) (node (lf 1728715) (lf 1130517866820010022) (lf 1728715) (lf 1728715)) (lf 16577798329)) (node (node (lf 12282306727) (lf 1008885487811280912) (lf 12282306727) (lf 12282306727)) (node (lf 12027736550504451858498) (lf 1008900880974069804) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258181) (lf 1044949473161969744) (lf 7047258181) (lf 7047258181)) (lf 3457297))) (node (node (node (lf 1171593) (lf 3359055) (lf 1171593) (lf 1171593)) (node (lf 1071961176664227982) (lf 139650057355316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806735) (lf 9371954907919625748556) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315693613) (lf 8560036925811680657422) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745239183) (lf 3375485) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 7084369465202851627036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 16845537300) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880243) (lf 127556503011396) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399822) (lf 139647641436176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 7379481348182792060968) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 16846028880) (lf 15101305045) (lf 15101305045)) (lf 1720444884563509310)) (node (node (lf 57728185999397) (lf 116558702215196) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 7527136368864564609070) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1130534363923857512) (lf 15369543845) (lf 15369543845)) (lf 3522847))) (node (node (node (lf 1188989886728839172) (lf 3359067) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 64325255864357) (lf 131954281152576) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412305) (lf 138005084799003) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 9932832788) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 10603749406) (lf 14026940557) (lf 14026940557)) (node (lf 12953526453) (lf 8855446047466539712540) (lf 12953526453) (lf 12953526453)) (node (lf 103367511432038939215151174) (lf 1130504671606538262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1103514964915290292) (lf 130857722298476) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15101075601) (lf 8264898028930557345808) (lf 15101075601) (lf 15101075601)) (node (lf 9371810785588483047582) (lf 7896071247040891846696) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6375989279) (lf 1130512370469748792) (lf 6375989279) (lf 6375989279)) (lf 1843393)) (node (node (lf 1044936279962468488) (lf 123155906297886) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035271) (lf 7379517383576880857140) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 81372987424776) (lf 15638257863) (lf 15638257863)) (lf 3391789))) (node (node (node (lf 24740152582149) (lf 3342691) (lf 24740152582149) (lf 24740152582149)) (node (lf 134702859460773) (lf 14362001486) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178579089) (lf 1130531058946473992) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017710) (lf 936831191771381782) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14228357269) (lf 14227767363) (lf 14228357269) (lf 14228357269)) (node (lf 2056381) (lf 8264952079822667284510) (lf 2056381) (lf 2056381)) (node (lf 1549291054346960968) (lf 891802896575283236) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 17114783927) (lf 8707800060372300988486) (lf 17114783927) (lf 17114783927))) (node (node (lf 125906229469349) (lf 7896026197850478526480) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943860034904130) (lf 8265096200508301541416) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843421) (lf 1130534361507938372) (lf 1843421) (lf 1843421)) (lf 3449251)) (node (node (lf 11068316684945203691532) (lf 95669054717996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5302214667) (lf 963870381587415094) (lf 5302214667) (lf 5302214667)) (node (lf 13282160193960348811304) (lf 7305793433487435923464) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3391803)))) (node (node (node (node (lf 9518817198302440800260) (lf 3293511) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11142112669538808283150) (lf 123156980039726) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793800333) (lf 1008916274136858696) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3195253) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 7379454319987958022172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610181) (lf 738675560569667598) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175177961) (lf 135251071254566) (lf 16175177961) (lf 16175177961))) (node (node (lf 10478164998020038606868) (lf 94567664025616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 8855401012569777553438) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 1071947981182058534) (lf 1663131) (lf 1663131)) (lf 1908921)) (node (node (lf 127005875364007) (lf 8855446040869469945872) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 8855401020266358947884) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 1130537660848177232) (lf 7852564549) (lf 7852564549)) (lf 3162391))) (node (node (node (lf 1237135) (lf 3178833) (lf 1237135) (lf 1237135)) (node (lf 92487031301390908245950482) (lf 12214452278) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100948774286038799349235726) (lf 1008923970718318670) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 9530179598) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 35737953558569) (lf 7896107269240841109532) (lf 35737953558569) (lf 35737953558569)) (node (lf 1761367) (lf 137998642118676) (lf 1761367) (lf 1761367)) (node (lf 7852679253) (lf 135253218738246) (lf 7852679253) (lf 7852679253))) (node (node (lf 14966579351) (lf 9371648630159615164432) (lf 14966579351) (lf 14966579351)) (node (lf 4228243487) (lf 7084360464600666636328) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 16846225512) (lf 14832803997) (lf 14832803997)) (lf 17114783967)) (node (node (lf 92919941079177) (lf 139648446742556) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745221) (lf 900815588220796974) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 1130537662861443182) (lf 7986815079) (lf 7986815079)) (lf 3309861))) (node (node (node (lf 13490266249) (lf 3318163) (lf 13490266249) (lf 13490266249)) (node (lf 93091568025198314593337364) (lf 116561655005256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 1130493675550572552) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856700463) (lf 7674737328758622568468) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3422724115) (lf 12080144436) (lf 3422724115) (lf 3422724115)) (node (lf 516157) (lf 6420223629252828135454) (lf 516157) (lf 516157)) (node (lf 1108007568553951430) (lf 85222218203158) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 65428660084791) (lf 8560181064089500958776) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 123158188507280) (lf 774698305979777040) (lf 123158188507280) (lf 123158188507280)) (node (lf 1441187619047702584) (lf 7822320299542938452008) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321375) (lf 1130531062167699512) (lf 15101321375) (lf 15101321375)) (lf 3187075)) (node (node (lf 3154468875) (lf 95668786282536) (lf 3154468875) (lf 3154468875)) (node (lf 114912455598217) (lf 7527136372163099492404) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 82472499068936) (lf 16040911015) (lf 16040911015)) (lf 3457327))) (node (node (node (lf 24740957888517) (lf 3260777) (lf 24740957888517) (lf 24740957888517)) (node (lf 9002857885867424759956) (lf 117661971955796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080987069898653840) (lf 698136016963354636) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1144045712696983726) (lf 91270471270436) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 30238650327059) (lf 15033172035) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 7896026205547059920926) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 1130534359360454692) (lf 778315) (lf 778315)) (node (lf 140204310421719) (lf 1071965570348023878) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125355869667493) (lf 864770298527350800) (lf 125355869667493) (lf 125355869667493)) (node (lf 125907840344261) (lf 9371909852132142661672) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 1130517868967493702) (lf 942187) (lf 942187)) (lf 3383707)) (node (node (lf 11068532865973856010252) (lf 109962706092076) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679437) (lf 8855446061760190873654) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 7674737322161552801800) (lf 15638257865) (lf 15638257865)) (lf 3375425)))) (node (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 105565196386356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707800064226900869260) (lf 9371954905720602493000) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194667) (lf 8707800028486463782924) (lf 7584194667) (lf 7584194667))) (node (node (lf 43433863553039) (lf 3211639) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968418967) (lf 8855193845887406506012) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632852) (lf 1130512367651176462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 114361557975096) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832345237) (lf 105562780467216) (lf 14832345237) (lf 14832345237)) (node (lf 12953559213) (lf 9372026940224896368670) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1130538757541249062) (lf 6510321741) (lf 6510321741)) (lf 2056427)) (node (node (lf 1384489) (lf 94568469331996) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 6715425586424339398702) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 138004279394392) (lf 16443580645) (lf 16443580645)) (lf 3391773))) (node (node (node (lf 1630359) (lf 3424597) (lf 1630359) (lf 1630359)) (node (lf 133053122248883) (lf 131953610063926) (lf 133053122248883) (lf 133053122248883)) (node (lf 1712209) (lf 1144037459110920270) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 936826793724870670) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361882121) (lf 3383707) (lf 44531361882121) (lf 44531361882121)) (node (lf 1405158271937331240) (lf 9371864809538799108124) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 52232775721031) (lf 1130537656821645332) (lf 52232775721031) (lf 52232775721031)) (node (lf 13724904574675183108148) (lf 130855843250256) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12953313437) (lf 711647911196475408) (lf 12953313437) (lf 12953313437)) (node (lf 12953575599) (lf 9371756729744811786280) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 15973179502) (lf 6510338135) (lf 6510338135)) (lf 2089201)) (node (node (lf 101716168319113) (lf 98966650126366) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933703852041) (lf 9371864819434403758126) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 76974940848136) (lf 7449927751) (lf 7449927751)) (lf 3227943))) (node (node (node (lf 2885787659) (lf 3490145) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573477) (lf 139651399532616) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 1130504670667014152) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438094895) (lf 91269531746326) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 29139004465171) (lf 12885450816) (lf 29139004465171) (lf 29139004465171)) (node (lf 516139) (lf 8264898036627138740254) (lf 516139) (lf 516139)) (node (lf 1108007568553853078) (lf 1071941933532561430) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 65427854778423) (lf 7674737355146901635140) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 352291) (lf 783705505234534416) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 9371846801737359360040) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 891820488761327684) (lf 1843297) (lf 1843297)) (lf 3260675)) (node (node (lf 15772000427) (lf 109962437656616) (lf 15772000427) (lf 15772000427)) (node (lf 936859236700815496) (lf 7896107282434980642868) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9076870068535266164902) (lf 7674593206973476683784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391797))) (node (node (node (lf 81000834017446539126980612) (lf 3195245) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 738675560435449868) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 114360215797796) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1252047979033059346) (lf 17046683715) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1400987) (lf 7896071241543333707806) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 11141341222) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 1071971067906162768) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724216359) (lf 900799095546380304) (lf 30239724216359) (lf 30239724216359)) (node (lf 125358017413317) (lf 8264925065921484406828) (lf 125358017413317) (lf 125358017413317)) (node (lf 1990885) (lf 1130531063107223622) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 954868679756595264) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 8560226073697495678984) (lf 15638241481) (lf 15638241481)) (lf 3506497)))) (node (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 855780147877691534) (lf 116560312827956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523139655) (lf 1080976068271784012) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194637) (lf 6125057700878335901710) (lf 7584194637) (lf 7584194637))) (node (node (lf 43433863667727) (lf 3342711) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 8264925057125391384604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 1130493676355878932) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 130854232637496) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 116557896908816) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7895981175048344272936) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 16845930564) (lf 6241820701) (lf 6241820701)) (lf 1711431637323710524)) (node (node (lf 31338833174537) (lf 105563585773596) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874311) (lf 819750794927980590) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 138005084799064) (lf 15906676933) (lf 15906676933)) (lf 3359007))) (node (node (node (lf 40134926016521) (lf 3211609) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140480991253) (lf 12885540928) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412361) (lf 9372026976508780085344) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 90169885884436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 106115288719529) (lf 1144000075715428380) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426915254295) (lf 747682760361295894) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443547861) (lf 16375513176) (lf 16443547861) (lf 16443547861))) (node (node (lf 15101075615) (lf 6420223621556246741008) (lf 15101075615) (lf 15101075615)) (node (lf 17114325175) (lf 8264961092519480180776) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 16510050422) (lf 6376054863) (lf 6376054863)) (lf 17114734785)) (node (node (lf 828755251310133384) (lf 112160789856286) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135754527527676485861384) (lf 1144009971320078382) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 6124958618387998687240) (lf 6912794663) (lf 6912794663)) (lf 3457321))) (node (node (node (lf 15944059559947) (lf 3195235) (lf 15944059559947) (lf 15944059559947)) (node (lf 101716973625493) (lf 123158993305676) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 1130517864806744072) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735727) (lf 10067050518) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 13690830915) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 783713201815928862) (lf 1564861) (lf 1564861)) (node (lf 53332287332425) (lf 11007123492) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880279) (lf 8560226106682844512324) (lf 16577880279) (lf 16577880279))) (node (node (lf 88255274378863047984037892) (lf 7084360451406527102992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 963862685006020648) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 107762542116932) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326211)) (node (node (lf 24741897609229) (lf 117659019165736) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249731208) (lf 1008905279020580916) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282160193960349040712) (lf 114358336749576) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178809))) (node (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772698647) (lf 139653010145376) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430150867) (lf 828747552983023628) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662138960) (lf 130852890460196) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14429905047) (lf 1008905279020367907) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 7896125284738862252062) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 1130511269750145062) (lf 1827027) (lf 1827027)) (node (lf 16577896681) (lf 9076843033735778336848) (lf 16577896681) (lf 16577896681))) (node (node (lf 10847144912192706764834) (lf 918813494055895056) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 47834058006599) (lf 7822284272944942678060) (lf 47834058006599) (lf 47834058006599)) (node (lf 133056612319460) (lf 1130537660177088582) (lf 133056612319460) (lf 133056612319460)) (lf 3326221)) (node (node (lf 1062952877763674252) (lf 98967723868206) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323595) (lf 1144019866924728384) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638012073) (lf 9076734907762302648328) (lf 15638012073) (lf 15638012073)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 61026049810471) (lf 11677581358) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 918844280381472840) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 114358605185036) (lf 16040960235) (lf 16040960235))) (node (node (lf 112161729937549) (lf 3482023) (lf 112161729937549) (lf 112161729937549)) (node (lf 65424633258007) (lf 9371657643955939688476) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610195) (lf 1130531059214909452) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175194345) (lf 11140792358) (lf 16175194345) (lf 16175194345))) (node (node (lf 1302683) (lf 85771570872336) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1144001175227056158) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 91269867700262) (lf 2056403) (lf 2056403)) (lf 2007273)) (node (node (lf 127005875314855) (lf 1080943082922950672) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 1144008871808450604) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 1071971070926241872) (lf 7047258149) (lf 7047258149)) (lf 3490065))) (node (node (node (lf 1237129) (lf 3408207) (lf 1237129) (lf 1237129)) (node (lf 8781505959233624260750) (lf 105565330604086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556239) (lf 1008922871206674510) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315497005) (lf 101164599672846) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938927759) (lf 3391869) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515577) (lf 8264961085922410414108) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 1130504671472320532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16309182643) (lf 114362497499206) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664369572064459407374) (lf 6346382602065745772560) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 8264925063722461151272) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 1269848) (lf 15101305037) (lf 15101305037)) (lf 1720444884026638398)) (node (node (lf 57727112224777) (lf 117658213859356) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 7822284274044454305838) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 1130537662458789992) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178789))) (node (node (node (lf 1188989886728896521) (lf 3391835) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64325255864341) (lf 139650862661696) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434513) (lf 1130480481410842632) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574823) (lf 129752305074196) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14026940553) (lf 11677319203) (lf 14026940553) (lf 14026940553)) (node (lf 12416622761) (lf 9371954881531346681884) (lf 12416622761) (lf 12416622761)) (node (lf 103366625961301253300994070) (lf 1130511268676403222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 134156257230956) (lf 2023543) (lf 2023543))) (node (node (lf 105563720745104) (lf 8855193839290336739344) (lf 105563720745104) (lf 105563720745104)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 936849887965347896) (lf 8523603999) (lf 8523603999)) (lf 16175079617)) (node (node (lf 1044936279962452104) (lf 131951999451166) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455614601) (lf 819754093462863924) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 7231790284410349322248) (lf 15638257831) (lf 15638257831)) (lf 3457325))) (node (node (node (lf 24740957921293) (lf 3424615) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 15033172046) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178546321) (lf 1130533257969762312) (lf 132505178546321) (lf 132505178546321)) (node (lf 1080995317913796782) (lf 8560226081394077073430) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 116560313417877) (lf 14362001443) (lf 116560313417877) (lf 116560313417877)) (node (lf 1564851) (lf 9371756724247253647390) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 1130512369127571492) (lf 778333) (lf 778333)) (node (lf 16577781975) (lf 8781587036667273412678) (lf 16577781975) (lf 16577781975))) (node (node (lf 125906229502117) (lf 8264961079325340647440) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 8855392010868080934952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843409) (lf 1130537660042870852) (lf 1843409) (lf 1843409)) (lf 3482023)) (node (node (lf 11068532865973856059428) (lf 98967589650476) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99740291179273090748661770) (lf 1008906378532208694) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960214593576) (lf 7674728314962298044424) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3473723)))) (node (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 131953073193006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886822541) (lf 1080973869248528456) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 130851279847436) (lf 16040943787) (lf 16040943787))) (node (node (lf 17043571204107) (lf 3228021) (lf 17043571204107) (lf 17043571204107)) (node (lf 93696104730989123407855654) (lf 756690504540028956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972254741) (lf 10403037198) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856721) (lf 8560226090190170095654) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10478164998020038606860) (lf 95667175669776) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499757) (lf 9371909846634584522782) (lf 499757) (lf 499757)) (node (lf 9224371956932425629850) (lf 1130534359494672422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 135256306679992)) (node (node (lf 15503581351) (lf 9371954874934276915216) (lf 15503581351) (lf 15503581351)) (node (lf 126458200129735) (lf 8855446056262632734764) (lf 126458200129735) (lf 126458200129735)) (node (lf 7852564517) (lf 1107999867945271376) (lf 7852564517) (lf 7852564517)) (lf 3277079))) (node (node (node (lf 1368207) (lf 3211601) (lf 1368207) (lf 1368207)) (node (lf 12282405043) (lf 116560447045686) (lf 12282405043) (lf 12282405043)) (node (lf 100949364581849158054887438) (lf 1080981565829988430) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 130307900154029) (lf 127552879132686) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953542185) (lf 8265042150715703230492) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106587207) (lf 1044920335634071572) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852679221) (lf 13959364688) (lf 7852679221) (lf 7852679221))) (node (node (lf 12819095695) (lf 6420178585559972954128) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 7379508369780556333096) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 15838576667) (lf 14832738461) (lf 14832738461)) (lf 17114783935)) (node (node (lf 128104447402149) (lf 92369580261406) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166948361) (lf 7896107279136445759534) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 1108016360619688046) (lf 7047274567) (lf 7047274567)) (lf 3326245))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716973740197) (lf 117661166649416) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395921) (lf 1130494775062216712) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324303) (lf 8560226080294565445652) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5570207763) (lf 12214255651) (lf 5570207763) (lf 5570207763)) (node (lf 499755) (lf 6715371534432717832222) (lf 499755) (lf 499755)) (node (lf 999917328870719638) (lf 137998776336406) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975162455) (lf 8560226100085774745656) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 123158188490896) (lf 6641611572038928285712) (lf 123158188490896) (lf 123158188490896)) (node (lf 175926223028284) (lf 7896107275837910876200) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114587351) (lf 1130533261190987832) (lf 17114587351) (lf 17114587351)) (lf 3195139)) (node (node (lf 7181033515) (lf 98967321215016) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 864790089736650804) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 7674521149379438624776) (lf 16577781959) (lf 16577781959)) (lf 3506479))) (node (node (node (lf 42333143932933) (lf 3309929) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002839869819446395028) (lf 123159530176596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898621072) (lf 698139315498287116) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1974385) (lf 101166076067876) (lf 1974385) (lf 1974385))) (node (node (lf 47830836371475) (lf 16107044899) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 8264961087021922041886) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 1130537657895387172) (lf 778267) (lf 778267)) (node (lf 140204310421687) (lf 8781695123058330501190) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125356406538405) (lf 7822284257551779889168) (lf 125356406538405) (lf 125356406538405)) (node (lf 125908377247941) (lf 8855446054063609479208) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 108862053744710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 95119232770189) (lf 112161729380396) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162635) (lf 9371954895824997842998) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257833) (lf 891787498916200456) (lf 15638257833) (lf 15638257833)) (lf 3408193)))) (node (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 109963242962996) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132620) (lf 954875276826361932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742797) (lf 9076734909961325903884) (lf 7315742797) (lf 7315742797))) (node (node (lf 25840603750411) (lf 3252619) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015642742935) (lf 9371702679952213475356) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 1130534357884059662) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 12348751928) (lf 7986913395) (lf 7986913395))) (node (node (lf 12684861581) (lf 109960827043856) (lf 12684861581) (lf 12684861581)) (node (lf 12685058221) (lf 6641602578033813061672) (lf 12685058221) (lf 12685058221)) (node (lf 794717) (lf 12349300792) (lf 794717) (lf 794717)) (lf 208914994790460)) (node (node (lf 31338833174565) (lf 95667980976156) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 7084360467899201519662) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 138004547862616) (lf 15638241477) (lf 15638241477)) (lf 3473693))) (node (node (node (lf 1630375) (lf 3359063) (lf 1630375) (lf 1630375)) (node (lf 1482805) (lf 139650191573046) (lf 1482805) (lf 1482805)) (node (lf 53331750412365) (lf 8855446078252865290324) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307497500845) (lf 8560226076996030562318) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023080250851340) (lf 3408255) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 106115288719541) (lf 954848888547295260) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232775720983) (lf 1130538756333289492) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443662549) (lf 134154378182736) (lf 16443662549) (lf 16443662549))) (node (node (lf 15100797085) (lf 7822131135164449013776) (lf 15100797085) (lf 15100797085)) (node (lf 12953575583) (lf 7379517376979811090472) (lf 12953575583) (lf 12953575583)) (node (lf 6510338127) (lf 16846274670) (lf 6510338127) (lf 6510338127)) (lf 2089185)) (node (node (lf 128105521160357) (lf 100066161770526) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 963865983540903982) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 7674476113383164837896) (lf 7449927719) (lf 7449927719)) (lf 3260711))) (node (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573461) (lf 13690847308) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843385361) (lf 1130511267736879112) (lf 62127843385361) (lf 62127843385361)) (node (lf 110620845065368920025317422) (lf 101165136543766) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190509587) (lf 13422362659) (lf 46731190509587) (lf 46731190509587)) (node (lf 516123) (lf 9371702681051725103134) (lf 516123) (lf 516123)) (node (lf 9076798001593970114710) (lf 1130537656955863062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086116386390070) (lf 891820484265033796) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 417827) (lf 8855220860888101011472) (lf 417827) (lf 417827)) (node (lf 1581241) (lf 7822338313941447966760) (lf 1581241) (lf 1581241)) (node (lf 12986944728738600517712) (lf 1130512371275055172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3285391)) (node (node (lf 15772016811) (lf 112161460944936) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 8265042163909842763828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 101164197019656) (lf 1908841) (lf 1908841)) (lf 3424565))) (node (node (node (lf 81000834017453136398098442) (lf 3244397) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 31339772796967) (lf 131955757547606) (lf 31339772796967) (lf 31339772796967)) (node (lf 7718232147) (lf 1130494775330652172) (lf 7718232147) (lf 7718232147)) (node (lf 62129722695761) (lf 11006574628) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282224791) (lf 819747494782369827) (lf 12282224791) (lf 12282224791)) (node (lf 2056363) (lf 8265006123018195828766) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 16845684774) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 1107999865461997648) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 56628003282983) (lf 7896107262643771342864) (lf 56628003282983) (lf 56628003282983)) (node (lf 125358554284229) (lf 7379508371979579588652) (lf 125358554284229) (lf 125358554284229)) (node (lf 1925351) (lf 1130533262130511942) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 846771849111306380) (lf 123156845821996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947140) (lf 963875879145553984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 8707800026287440527368) (lf 15638241449) (lf 15638241449)) (lf 3522881)))) (node (node (node (node (lf 4630683653) (lf 3457357) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 117659824472116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806795) (lf 1144026463994495052) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584194605) (lf 90169483231246) (lf 7584194605) (lf 7584194605))) (node (node (lf 9961448981879765196810) (lf 3449251) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9076653869361651925142) (lf 810733700068573212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 747682760227078164) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 135252279214136) (lf 16443662547) (lf 16443662547))) (node (node (lf 10551816850382935736334) (lf 117657408552976) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 8264916056523206393896) (lf 4362592311) (lf 4362592311)) (node (lf 761933) (lf 13288824902) (lf 761933) (lf 761933)) (lf 2089087)) (node (node (lf 57728185999399) (lf 109961632350236) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453641) (lf 7896026214343152943150) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 135250333057112) (lf 15906676901) (lf 15906676901)) (lf 3408159))) (node (node (node (lf 1188972292932182020) (lf 3277145) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 64324987412517) (lf 116561118134336) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434569) (lf 137998775836694) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218401956012) (lf 91269397528596) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9731956873) (lf 3539327) (lf 9731956873) (lf 9731956873)) (node (lf 12953526455) (lf 8265096193911231774748) (lf 12953526455) (lf 12953526455)) (node (lf 47834326425623) (lf 1130494776001740822) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443547829) (lf 16509747288) (lf 16443547829) (lf 16443547829))) (node (node (lf 12953297041) (lf 6715371526736136437776) (lf 12953297041) (lf 12953297041)) (node (lf 12819226783) (lf 9371765736944066543656) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 16846340214) (lf 8523604055) (lf 8523604055)) (lf 17114603713)) (node (node (lf 1044936279962468516) (lf 10603839518) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912455614661) (lf 8265096203806836424750) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118569510) (lf 78074452492296) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3244331))) (node (node (node (lf 24740957888523) (lf 3228003) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025317) (lf 131955086458956) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579145) (lf 85221278679048) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485231) (lf 130851950936086) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981059645083369476) (lf 639011) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548467) (lf 7895990176750040891422) (lf 1548467) (lf 1548467)) (node (lf 1549291054346977364) (lf 16845668388) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577880247) (lf 1044942872669519940) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274414891845003001860) (lf 8855247882485865283600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 1008898681950814248) (lf 680003) (lf 680003)) (node (lf 1585320401323098192) (lf 138001863344196) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 59926403964965) (lf 123156577386536) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 9127526408) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277113))) (node (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508519) (lf 139654083887216) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309199059) (lf 1130504670935449612) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792527921232) (lf 134151425392676) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 117659959279767) (lf 954868679756505152) (lf 117659959279767) (lf 117659959279767)) (node (lf 4362575925) (lf 9371864810638310735902) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 891803996086911014) (lf 1827019) (lf 1827019)) (node (lf 16577896633) (lf 1062977062656868440) (lf 16577896633) (lf 16577896633))) (node (node (lf 100617059377319) (lf 7822338300747308433424) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687948871) (lf 8265006130714777223212) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 1107994370387132486) (lf 1876069) (lf 1876069)) (lf 3162383)) (node (node (lf 8707709974640019669132) (lf 100067235512366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 8265096213702441074752) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 1044909887320686600) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227973))))) (node (node (node (node (node (lf 155659) (lf 3211591) (lf 155659) (lf 155659)) (node (lf 61026049810447) (lf 116559910174766) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323533) (lf 8855355999663247949896) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 9395961868) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828892453732493) (lf 3506545) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65425170161703) (lf 6346436651858344083484) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972369429) (lf 1130538755796418572) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192074449) (lf 127554489745446) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286173) (lf 86871082516496) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 8265096195010743402526) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 137999850078246) (lf 1728667) (lf 1728667)) (lf 2007225)) (node (node (lf 15503532199) (lf 1143993478645661712) (lf 15503532199) (lf 15503532199)) (node (lf 14430052551) (lf 8265096202707324796972) (lf 14430052551) (lf 14430052551)) (node (lf 7852630117) (lf 1130534362313244752) (lf 7852630117) (lf 7852630117)) (lf 3522833))) (node (node (node (lf 1368201) (lf 3457359) (lf 1368201) (lf 1368201)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 1080980466318344270) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016382146554406048989228) (lf 108861181181966) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 3416479) (lf 11745353871) (lf 11745353871)) (node (lf 35737953558581) (lf 9371765730346996776988) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 1130511268542185492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 13288276038) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546511) (lf 8264843985735028801552) (lf 10671546511) (lf 10671546511)) (node (lf 4228309023) (lf 8855220874082240544808) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 2056280) (lf 15101304989) (lf 15101304989)) (lf 14093884494345342271550)) (node (node (lf 57728185999369) (lf 123155772080156) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 8265006131814288850990) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1130538761970434152) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 11342585993) (lf 3490139) (lf 11342585993) (lf 11342585993)) (node (lf 64324987297813) (lf 112163608428616) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 1130484879457419272) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574799) (lf 7305793440084505690132) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936828446616682632) (lf 11677491246) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953526441) (lf 9372026939125384740892) (lf 12953526441) (lf 12953526441)) (node (lf 135804116164807) (lf 891797948437413910) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260759) (lf 135255768875116) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 123155906789520) (lf 9371702673355143708688) (lf 123155906789520) (lf 123155906789520)) (node (lf 1441187619047702584) (lf 7527172394363048755240) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 1130517868027969592) (lf 15101321431) (lf 15101321431)) (lf 139654084690112)) (node (node (lf 1400875) (lf 139648580960286) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 7896026217641687826484) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 7305577260705321746440) (lf 16577847527) (lf 16577847527)) (lf 3506477))) (node (node (node (lf 42333143965709) (lf 3178857) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936804533563976614036) (lf 16107044942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353681) (lf 1130534357481406472) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788374702) (lf 8781587010278994346006) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14228553877) (lf 14362001475) (lf 14228553877) (lf 14228553877)) (node (lf 1564843) (lf 7527091324072197799966) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 90170356072484) (lf 761931) (lf 761931)) (node (lf 16577781943) (lf 9076734941847163109446) (lf 16577781943) (lf 16577781943))) (node (node (lf 98967590600869) (lf 7379562399781945344016) (lf 98967590600869) (lf 98967590600869)) (node (lf 97926681115941660810297348) (lf 9371900844932887904296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 1130538759554515012) (lf 843877) (lf 843877)) (lf 3514795)) (node (node (lf 11068532857727317475340) (lf 100067101294636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15772262603) (lf 1144014369366589494) (lf 15772262603) (lf 15772262603)) (node (lf 16175145191) (lf 882780299661443080) (lf 16175145191) (lf 16175145191)) (lf 3522875)))) (node (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 11142328842320922066958) (lf 139649654702126) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898132676) (lf 9371909869724328706120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 936825694213242892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603766799) (lf 3309941) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730988573316399126) (lf 7895963154052764991516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327403610133) (lf 16845488142) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175177937) (lf 107764488110136) (lf 16175177937) (lf 16175177937))) (node (node (lf 85837127663780156267462668) (lf 98965710602256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499741) (lf 8855446048566051340318) (lf 499741) (lf 499741)) (node (lf 1810525) (lf 1130537658029604902) (lf 1810525) (lf 1810525)) (lf 2089211)) (node (node (lf 15503646887) (lf 86871887822876) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 9371954890327439704108) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1130538760359821392) (lf 6778560549) (lf 6778560549)) (lf 3326231))) (node (node (node (lf 1630351) (lf 3293523) (lf 1630351) (lf 1630351)) (node (lf 16308936883) (lf 117659958689846) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 1144031961552699470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 134149948997646) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361898509) (lf 3539325) (lf 44531361898509) (lf 44531361898509)) (node (lf 11511056563710617616424) (lf 7822338307344378200092) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 65426915254355) (lf 1130531059751780372) (lf 65426915254355) (lf 65426915254355)) (node (lf 7852564533) (lf 127557308317776) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140077751713934) (lf 6641539514444890226704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 7896017203845363302440) (lf 8523341855) (lf 8523341855)) (node (lf 1008927826794610844) (lf 15838961772) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 17114718399)) (node (node (lf 101716168335497) (lf 94568603549726) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 7822338317239982850094) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 6051162634893771505672) (lf 7047274535) (lf 7047274535)) (lf 3162407))) (node (node (node (lf 109962438246537) (lf 3408225) (lf 109962438246537) (lf 109962438246537)) (node (lf 101716973740181) (lf 123158724870216) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418129) (lf 10402988040) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438324271) (lf 8781587009179482718228) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5570224147) (lf 12214362166) (lf 5570224147) (lf 5570224147)) (node (lf 499739) (lf 7379454321087469649950) (lf 499739) (lf 499739)) (node (lf 1108007568553951382) (lf 1130531059885998102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975162423) (lf 8707800052675719594040) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 303139) (lf 7084333429808762830864) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 8265042157312772997160) (lf 175926223028280) (lf 175926223028280)) (node (lf 14967038111) (lf 1130537659237564472) (lf 14967038111) (lf 14967038111)) (lf 3219847)) (node (node (lf 90068884478223274941366282) (lf 100066832859176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 8265006135112823734324) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 90169080578056) (lf 16577781927) (lf 16577781927)) (lf 3522863))) (node (node (node (lf 42334217805837) (lf 3342697) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 131955623329876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855446076609772716176) (lf 1130484879725854732) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946281) (lf 107763145932836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 9371765731446508404766) (lf 1466523) (lf 1466523)) (node (lf 12765570287955020955674) (lf 1130538757407031332) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 140204310323415) (lf 1044949469739286608) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125356406571173) (lf 8855301925681393827856) (lf 125356406571173) (lf 125356406571173)) (node (lf 1026937276964864197) (lf 9371954888128416448552) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892581) (lf 138001997561926) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 130303739125925) (lf 11543363628) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 9371846814931498893376) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 8560181037701221892104) (lf 16175145189) (lf 16175145189)) (lf 3440961)))) (node (node (node (node (lf 2483134469) (lf 3293515) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 112162266251316) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 963882476215320652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742765) (lf 81373390077966) (lf 7315742765) (lf 7315742765))) (node (node (lf 43432789794827) (lf 3277175) (lf 43432789794827) (lf 43432789794827)) (node (lf 135801968320663) (lf 7895981168451274506268) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 1130485979774369812) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679251) (lf 127555697705016) (lf 7852679251) (lf 7852679251))) (node (node (lf 14832345229) (lf 112159850332176) (lf 14832345229) (lf 14832345229)) (node (lf 12685058205) (lf 6715389554328785485864) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 16845832248) (lf 6510321693) (lf 6510321693)) (lf 208914994659388)) (node (node (lf 22542605918217) (lf 98966515908636) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 810743595673223214) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 130852286480472) (lf 15638241445) (lf 15638241445)) (lf 3490077))) (node (node (node (lf 891803995751956616) (lf 3424599) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 31339638579237) (lf 109964048269376) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434573) (lf 9371954912317672259668) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218402152652) (lf 8781587005880947834894) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1225023080250851336) (lf 3441023) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101717107974313) (lf 963856087936253980) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426915254343) (lf 738675561106538518) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 135253889826896) (lf 16443662517) (lf 16443662517))) (node (node (lf 12953313425) (lf 8855148803294062952464) (lf 12953313425) (lf 12953313425)) (node (lf 12819292335) (lf 819747496393097256) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 16375832692) (lf 8523620447) (lf 8523620447)) (lf 2089153)) (node (node (lf 128104447385737) (lf 105563719991326) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745161) (lf 1008901980485697582) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 8559919828922833928200) (lf 7986798663) (lf 7986798663)) (lf 3309863))) (node (node (node (lf 5033287691) (lf 3539297) (lf 5033287691) (lf 5033287691)) (node (lf 103916265447589) (lf 116561923440716) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192721) (lf 1130512367248523272) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090799) (lf 108861718052886) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004465157) (lf 13422362691) (lf 29139004465157) (lf 29139004465157)) (node (lf 417835) (lf 8264916051025648255006) (lf 417835) (lf 417835)) (node (lf 53332287348821) (lf 1107970730551590934) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798700558169410289718) (lf 8560181070686570725444) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1351717) (lf 9371729694952907980816) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 8265060171711282511912) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 936856485035114564) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293443)) (node (node (lf 128654538801323) (lf 11274928168) (lf 128654538801323) (lf 128654538801323)) (node (lf 1044945627757707400) (lf 8855337974269622157364) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129454243881) (lf 107761266884616) (lf 62129454243881) (lf 62129454243881)) (lf 3359031))) (node (node (node (lf 81000834017453136398098436) (lf 3211631) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 65424767508531) (lf 139652339056726) (lf 65424767508531) (lf 65424767508531)) (node (lf 5839151123) (lf 10403020812) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662171752) (lf 127554355527716) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14429708439) (lf 900812289283219496) (lf 14429708439) (lf 14429708439)) (node (lf 2056347) (lf 8265042151815214858270) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 1130504672680280102) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 8707908152260916215888) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 56628540203047) (lf 8265042144118633463824) (lf 56628540203047) (lf 56628540203047)) (node (lf 125358554316997) (lf 8264961094718503436332) (lf 125358554316997) (lf 125358554316997)) (node (lf 1990887) (lf 1071965573368102982) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 1062952877763674276) (lf 131952938975276) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 1008911876090347584) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145161) (lf 8781587002582412951560) (lf 16175145161) (lf 16175145161)) (lf 3547567)))) (node (node (node (node (lf 4630814725) (lf 3490125) (lf 4630814725) (lf 4630814725)) (node (lf 1071952929991475342) (lf 123157382692916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806791) (lf 8265096220299510841420) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722466349) (lf 8560027918612425900046) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593105863934074890) (lf 3187075) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 9076626847213796245654) (lf 8264952078723155656732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 1130494775867523092) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662515) (lf 108864805060676) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960965571011592206) (lf 123154966773776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 8855211866882985787432) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 16845946950) (lf 6241755165) (lf 6241755165)) (lf 1720444884563640414)) (node (node (lf 57727112241161) (lf 112160655638556) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745223) (lf 8264961095818015064110) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 138005219033176) (lf 16443547845) (lf 16443547845)) (lf 3473695))) (node (node (node (lf 1188989885118226436) (lf 3293529) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 64324987412501) (lf 117660629778496) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523123217) (lf 2056219) (lf 44535523123217) (lf 44535523123217)) (node (lf 1067481769849749676) (lf 101165002326036) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731940489) (lf 9664225296) (lf 9731940489) (lf 9731940489)) (node (lf 12416639145) (lf 9371900838335818137628) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003799) (lf 10403102742) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443416757) (lf 129757942218856) (lf 16443416757) (lf 16443416757))) (node (node (lf 15100780689) (lf 756683907470262288) (lf 15100780689) (lf 15100780689)) (node (lf 17114325167) (lf 7379562412976084877352) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 1130511270958104632) (lf 6376054815) (lf 6376054815)) (lf 1974497)) (node (node (lf 1044928033423917192) (lf 116558836432926) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 8855446057362144362542) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 7674485120582419595272) (lf 16040927463) (lf 16040927463)) (lf 3326251))) (node (node (node (lf 42333143932939) (lf 3260771) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702591025301) (lf 139651667968076) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912724066449) (lf 137997836812296) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773452463) (lf 135249997512726) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 639043) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 8264925058224903012382) (lf 1548459) (lf 1548459)) (node (lf 1549287205854937160) (lf 1130504672546062372) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 17114783975) (lf 936857580050448454) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517413531813) (lf 7084369458605781860368) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 1080956277062484008) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 1044942876092203076) (lf 15101321425) (lf 15101321425)) (lf 3375365)) (node (node (lf 59926403964941) (lf 131952670539816) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 8265060179407863906358) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 127552476479496) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326265))) (node (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508503) (lf 6198817663272125448220) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 891797947766325260) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 135250937036836) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 1008911876090232867) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 963857187447881758) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 1130512369261789222) (lf 2056415) (lf 2056415)) (node (lf 2023657) (lf 1071984262045827160) (lf 2023657) (lf 2023657))) (node (node (lf 11745435815) (lf 8855355968876922372112) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848834) (lf 8265060173910305767468) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 114359611883600) (lf 7315726437) (lf 7315726437)) (lf 3244303)) (node (node (lf 1062952877763625100) (lf 105564793733166) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 8855392024062220468288) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 9076842994153359736840) (lf 1925227) (lf 1925227)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p37538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ae37484d0a0d315c433250678a0613f4265506585da086a3c5c89f0f15418e13d817a84b3096412782f8a0c340ec81a8ffc8ff71fec24688a11076138a82fc6010c4d417606480f2a0b704440a2505986b20a24810903f206b40d44055057881a0dca205c40b0802143282ac8a10ff640aa829c66120a31b642bd50498cfe4122827c3bf0bf941363f4889a9003228442d856c8eb31d644004891913e22427fec1510b723ff231dc6050c75412e1ab801306cd41263028664a08f19fc2df8664a08b1e4c3ce504383aa0be2820c013205540fe0a885bb02f540f608880e2a0770d642db84b7070521be43787b8a07307044e950378222053281ac84b0f6d40ce27e840ea06315fc2f0502f8bc20e04816cfd910cd40ae1ab858b09160d9a269c3c106e9134626884fb09a540a623d84ce8d371a6c2cf857aa04f12341b350258222020a3dac2890f6921be3f4886f0bb9408e25c8a4ca04316dc26083828ee7404c43680430543212c3b9429f853e0b941504fcd829e3f323dac1510f69407e0a8827d033a05ec7f685e2a03b1994399866a8f671ecc3bfc8950efd1ed62d7817a8f1b0544064827b02f603cc3da827190f61e32136c27105ba09b280dc1010a6e0cbc3918f1b024140662a784ce9c1b0c8429c8fca9c130aa41568a24959702440498aca8c83382470286731c1918f632085710c79405e28e80691f8a18940f4901591561f1644287c4a02716b42f050118b4605ba24bc4970a19403e19b82989c6f1114049864b1c6d30662228457089e3062806cef31dde19bc7784f2f9e5e0842805c7e910dd056e2cd8f66802f053c00b81e102b5402606f826aa00f3ac4759866f1d5d40161998f8c8fcf0b643fb87e68fb322743ec50038206020a800c47d0d4d3ffe403888b9142222a7fec27d02f53fee10086649ff316ec1c0c35907013fde1ac83829feb08b417c4ff385c20bcc0fa4ff18b9615ea7f7c6690ed93fb633488669fd70d641c08fe980822016402889f0ed93f9e0e8821a927f110422b893e9fcb110c6064cb39a9e09046594833913a20ca7f1c57b0e221a842864fe185b21fac45987e0914b0c7c1a44761914a1d847efc84f0aad3f76180834a9fb70c0c38a436586ae0d921bfc35906fd3f6644f88049faf053c0ad4fd582fe06f27e9c91d122203bc4834fd186121c5234ec7110d393f3e1ab8583074e0d9234ec69d0a193f361208585003605723edc583075617823d7c2b10f5e227c3ed4fcb9f7e155a7e4c52906d210427e3c1010656026c0914fa5863e3e927e2c30d0c4a1c627e1c3030a2a14cc7e0c5591f7f0d347dec85310aa1fca7ddc51109b615527dcc51d0c363c9a7dbc0ff0aae123c085474f8b4209740d9816c8e9b002c3a7874c9f6b182c1f44fb38ab23ec63928faf9e3221323eec33f0e611d562cb81ad0bf91d2e2c2815a8ad31f6c3ee874b0eaa224443586d70ad217827d6c23105f13eae29484149f531afc3864fa7845a0a6a7d2c30306993e8e3a0814a907b1d5441e84de9f430bfc78747318e1e1cc27cfc87b0fb9223e23d850c8eb31d644474f9d8f4e21a27cdc5a306e53e66296814c8f4f22843d34f97854e27323d6c48d14951d763ae87ac906f21ec41e479b906e1e6a34fc2530b421a7c3614f8f9f1e1e6a7cac64304413cb63b2879e8ed71dac3cd48279e5a209a7c9c6050cc13e464db81351335208e4118f8f916621327c6c1d104413e2e29484a09f1304ec0a0898e9f0f3ddc2ac4f858a4a116c2084f83858e27827c0c8b310451e2643d878890eb225443a4f7f8a4a10427bec8a10ff520d645988349ef71e4c42747658eca209a3e1c8a70f851dae3b58f79909a15627bbcf25109d20de45988a28ec71d8c41b4f75938e3dce522813313551eae400884b0f553dc61898f528cfb184433e4f6f8bf60f6a7b6c7fb114220ea7b5c1d11e953da63fd88a110d13d9e3028638916322c433c47d58faa22744544f658b8e19827b1c1d1043915e62bb85790cc13d862b785710cc13d7e3cb88ac9ebb01647adc6111ea53d6633d88b1916222cc43f48838eca220a7a2c30b1e893d5e78c88a29eab1504323871e9ea707440fd4f0f8c8e3c3a7a8c7650f0602d27a7c7ed0f27229c3c94f4d9e760d223c2c7f3016a1d9e3b387849e97057c18a81f48fa7229c3e94f4981a21aa42514f478c3a07a27a2c5211e87187438c4f41845a3cfe0e8831505f13cf607f852102153cee79287ec9e270c3430e867910fe22043b587611046229438c84e51e253ce618a81fa9e6f148438b4f358b3e0dd2334c89f0f5d199e33385750cd13cce0488f1c9e6322f43fac3490ed31da43fa47cf8ed21f3a42cc74b10b215b2797cf2b0e493cb644288b89e5722e43e5c8850f951f2645987c89e5311ec2514f278cf21c644408f25914e2292791c10106420d340918f218fd63c7e459879a9e3b150c0808647065e1c940918f1b91761e8642a87a09e3322cc4584f1780b207ea78ac8b111721dac3b288a3104e1c64789c4e7085d3c4618a81f69e1f0c8c2a087251e1b0d34785c8b111661faa784c30101fe0d3403287f3021a1e5e3b387968f0303fc032810d016a1e4c45387809e0f11041a8c5350ab10d3e1a882cb069d3c1607f85170602042a781c1010a720c840904f018c9619ea2aec3e7081d156e2ae84e50ab5) (ReplayFast.packedGroup 6 0x14843088718a267057c134513188f61332897c6a904d544b60b9828ca2570f7c21751298c9222c2893c44f1f714496456881f0aa9448e319807d03f522c64588724a043171c8105121a02a079288fc32f0e46447678d8122a23717341c647d58ca61c92125c7d5049544663928827085d445e17681f6821f01640875115902622ea889c333044144463688722a21f0294110510d8f9e20a2885c7e911592076455881d07ed44260fa81d30c6d441e07486c5053944160be821a900b0e842dd8043100a3fda881c919121a026c483504f8b2a413a815c01f21be1eac81548a78b7605e216cc5af215a05ec114832504221f2c16c46878d0e17f2248c491114d44062d787daa1ff1f843e081e8a1fb1fac1a650fb8b460dd287cc5a104ca05b287bca67086a29e287ac5a306ed3ece2d683a3002216147d950f38022010a83dc00d20f543c612d80e69f673ecc02050ef841242b2876c3bd211943ae12d80e0a05b16a4339841f205943a62c783651fae0fac0ec8084a1cf16541e4908ca1cb044405d8080a1c7096c0b650df8486437a870c58f06c93fbe2da800d015a3fba86fc58d02b943762d9800d0166107c7f550db87ce183a86cc5c30bf9435e116829ca1ab16d40588fef841201047f78178a1a716cc006841f016643461c08805007d433e05f804ea19b031402750cb8e9243263bb8072a05b40b41c050c784f605ea862c5a102d9430e00f839502ba3e7480950c1845a0cdc14e50bf862a3d4a85ec07d082542ee2cb816aa17310d448c50b789720e647fb50b58b4605b2859c2e703f542c62d1816aa15f0e0c25c883d907a2022840c0c900a200541ac9081070542b62d7819f02f110660cf90748827104c27a8418a15718cc34950a986720a72853c5ad10d2219c7be8fd91f9e10e41c0409fa0460dfa003c09f000e03ca852c5571022213a73dc6731cf5428e1188588a14307542bd509f893a0dda817c5ad0b0640ba84ecf690bb5407e80f8e1ca1371afc24f50998e1239f280fce75212e39cc0128e510842407a84bc0291ce1425608d90938aa60522848c3ef1f9d409e19d82f8a04720dc4044fb7a07612dc7db50218af21bda80fc4b914c5405e2bf86750bb53ede404883709c13e4612f849e9f1320543c847fb8ff61fda4edc4d713b53d1e1aa814c99cb09fc25d8a2e9813149420748b38b021782431c01910c5229e2c58366914339d425d8e7e913f0b6c15147518ea2027a44ec59506e521765da80ef17351dfe42e8e6c8ea31dfc3a848978942140c20845e5884212e460445e386e60dc42cf84a28acf17942b385e2912b127479a48858aa204ba43dcce319ca1432432c5ad0701218e1f88fce90c304e450f485f84e61bda3d9c09f0f6605e242ece77033a39aa42ac27301f91e263c4800a90a7145c7db484b8b5e407a3b9c3a30ee51e06185878090930e848114847861a405a422c30d1e8d1ee613e87b890870d64810474b829e1d2a1b1cf891f21042e07f810a823b040408e41238202048a0aec14f02b9043607f810c821f03fc087410981fe04221abc35706c50496080812482430404090411f8202047a0bcc15102f11fde1d590268f471fdc3d147998fee1e623c3c7f70f0d204e42a8812903f215442947e990aa207a3a9c7e90ea51d6e3f4875a8fbf1fa43ef477b8fd21dea3bac7e90ee91f9642587e48f7b212c3de475790961d5a41fc84b107d202e425880a903b221440e480f910a203a3ddc8850f751e0e44287828b7b22742de4811914e20423afc8a70ebd206e453881a902b22cc40a47d791661f5a115c87b045520c643d88968fc722543f141cf912a073a3e8c8a10fa11de645087788f7f227c3df4749913e1d222dec8650b7915b6431856c905f21842b6481990be15b240bc85d0ad913be42484ee902b210c2774813908e13ba408c84509dd11e641884788fcb20bc23c43e590320f923f1c81507c91f4640983e48f7f20441f247bd902e0f9216cc7e505b11d7e3f182d884571f4411541cf8f7a073a3a9c7bf039d00863af802080171d4c00547518ea2002a3a4c74900151d5e3ab800a8eb71d6c005508f8b920e32800c3a1207516263889000802f162400b4fc78a863f1a7e6c1a31f991d562e287548d4f1c44353411982060462307c7130c1d04be082812e9e6f0c3c79b508d880a0dca841c2ed05ce0a6a0ffc3ab210507e60fc82df03fd422e33785daa04f007481350898236052a82bc59b20ad3d0619b8f40a0c70674831508786aa052a7f6cfed0bbd42162a687dca10700743ed8f69204d15a62d6827f098215a4159502da05a177a840c74d100d41b683680f2a04f0d5c2c19026a0ff3d3c1a3438386b20e0a83ec69d0937120428644978936125a1b3c35706cd05ee0a8817aa0c705442d79062a0f702b402050798222038283bc581202541d60078042870712e41c1500b8c0a1ca433046078c0e14327d9c7752016177a44dc60110b719542b688771142216a449c52909451ee60cd85b90f711e3e29b8fb2801316c430086d71126226c45087e910b61e3c2b6800901e521ce4508872a0e7162c24886b28f5f09f43d78ffc8efb227c3be4879912a21e23f0c8b30fc20b62838c5f50af541be18b82f8a09b16cc21383808f733ff434a86d7209a1ee2254c6e9053d129625284f3095141b63c787e91081)) (q (ReplayFast.packedGroup 6 0x181433f90528d1b34cc1e38c6d189e1c2c64480351a3a1a340168c8d084e3272346c38f0eaa1a348e44c9d8b660f1c0c98c6d0a16313c63b800d109243423c4cc9d078e313c0188033005632243c48d33191a347401582e900620bcc10d8427239e281264ecc9d078e313c2e2870b1911327638581930b2231b40b683c7189e0bcc17482ef0a0e0a74644802d03220884302857b0d6e1a9a644ccf303363452636c3c7189e336c0d0870b1a292bae20680888eb31d64839450b8b3a07cc0b543c7804a32241e3850b03262bac0278cad1a292bae08180e101c613e428383cd2135258e6708c6c878f32242858d1512c60f341e380270a02141c266850b05d20bbc14c8cbf193a09ec6928d1d097228ba4b1c50b1a2a32b40138023005233cc65f85010a0e133428582ef05d20a64179827b0436349468e8c8d09722bac4b14cad8a020ba41778507018a009c0148299099a34746928cbf193312e45178a4d04f60e646804c899a52142c0138cf3033a345256dc40720052176104842710ba2b6a636c50105e60ba41128507099a332c6448cbb198e334c66b84b7041231b2285c50b004a32fa285c50b1932008c0138029195a1e243818ce18a0203a428384d505d20bcc10d8d21191a34746798d331a76480410484c1176932b669491e319e5142e64c81930b3a1d3c0b6816b04b6142c6568103020a47ca656c4f90a0e012425191549943171c332450b83e6142c27c8411004600a44248d21191a31dc68c8d1d0842484a64cc0c523b203a40c9850109f2141c027838f079e0f140118027099a3e442508c9d193216740b581f31942357c6568d7124323642650c1510b5e323463b8d251a3a42046504c998a0e13e4250850101d2133464c8ce119c6486467381991b21338e6b8819919c5338667081991abd326665681991931327628384f90942140407484cd1a0a33f467c8c9d243312e42468a6aa42f020c4245215834e0112909c3f1072225ec0248c048f6708242da84230f6548461c7803ea41f1514091520d8afe067c2ef520b8a420c3c38c52099a42107c68e520781de1b4466b52059e420d2a901cd2907463472900c423084235da8ffc7ed068d47f62908718a3f733cc0cf8d28a3f31e644578718a3ef212448451ef873a43723c4c5bf23dd03763c480dca3bb100c0fd50eba0161a9a636c4271769201625c8804973b040c00791e921d631b2424c2f30a020ba4283810518ee212464680ad189e00940138029197e086c68e8d25099a12e45ce8add01262bfa5cec08f14112bae6798cbf05d20bbc0828d15053209ec575808f17392126011802f0056313c0598d21197e347405581030a02141c08281471a4a133425c8849134a116c8ee51f5a3ee47d41ca83ab1ad947de6a98d5f073e356a8fad1f51ae147662cd83cb23b147d61c98d90a3e70d540a250478c0a411a8f8c421191547be2c882ef0a0e18142bd87090e061a9a8f6c103020a051a8f5c2b904d547a6008800d18e53fa67f49000807b1dbc01e4f9d8b363e728f3c6810b8e402a7cec4030c7536b600680429a233e748ed4d0b9a16172c2e38d109a1736b42e78d0aa3cb18147f851e38332336a7c8c10309f2141c0718f9101c1478668c8d2123bf166c8ec51dd80ce29628edc5ab0bc147662018372a3af066c02151d58d1618e28e9c3ad0ede1db47be8fd92082400469b86fb1a75474636c87050d4d473e1048cf2a39b19bc2ee51cb871e01128e4d1c91ad20ecc6b651c9873a0e846bf51c78a7246928e2c321069520f625b883d2075470e037810c8c5318a4317857aa383166c2cc849ea2a314548a851bf8a9e1ba407c84cea37b0c74145834b0fdf1f643f751bb8e26182c28651b98a6e03fc28b8810a36f144c1fb51b58392024c19686531e5d46ce28b91a2a363145c8d18f7b0aad46be2218535235b145c8d191ab9ef615628d4c0b50f0f1e1c42b51a78a0613f426751a5824607ae7c7855683cf07ac16681e6a3470c2c032810ca34311b4209519f9db637cc1cb8ee08c771a0c31d4fb59f6a14328cec32f22fd44ee17f917684470b7c16d817f2275087e11182e7043d3f1628991251f89466e2398814a33305f414f519782fa4656841821ca3270d248c8cf0b0e45463e3e4820aa31b055c0f2518b8b9e06428c0c1c9108d3c562a2832f0122111478a48a98a8a0cbc36891808927124c45451898c92461e19785450e493c563238f1522714436108910d085d44be068912ea30b147438c50ff839243fa8c1c6a109011a8e3518232a30303bc393917f9e3604927cac08b1f2945f63f087c103c945ee3e6821082d316740b447cd8f421f328bcc7c9042145de0e481e8a2eb3c6489c51738a3a3f121fbc3df07ed22c619186470a8222c2419c6430e49124e4198492a2e30624807516f8eae20ba8b6c6310c5615ea8b5c6a91e6d45a61918722a2cf0ab445251398a8244e28b2c3090d621c5a8b1c1d1067e08828b0c543065e44e28afc2ad069145763248724a2b7057c0dd5159845a09aa8abc4fd082945562cd8374a2a73d3438b418383060a628a8c349229f3cec38c514d8946452e281841487eb442c1fa514987be0fd2125c30904961c5a8a3c5cb0321451632d833f228708748a0c02d044144fe0cb8e86a27b062489dc0a3043544e63238724a26f16740b65135861e) (q (ReplayFast.packedGroup 6 0xa0c3f04c7185560d3a06ec051002a0372635c5390ab21e3c42686431e3e4014045812295b7155c4bacfaf0e45258e19b910491eb3ef42ac488585da0b740af81f690c70c5488b826890ab0c54162815f222e44ca424c5210219201617382db0c6607ea3dbc49722a91ece2a9814a8f57019c08647798dbe41423b7c15f058a011c0e2475d86822212341c1f302dd10261ff84090a1916de00985830ee5163605d9024884f160c84e9040878f15fc84542e9870640d486341b98b9219820bcc36907b503067f68178813b100c31b403f813a313c0118d25018206e40138029015603141c78d2f05d2415c690803f1a5e0e641d88c9118fe33f46b88051078e1ecc6bb42e985d235b46b483a51aa50ba61748d5b0732355a174c393072235fa0dcc0c1007e012402389d2818303041c7803f1a5e012c4848849200610342c640c19a5e140428380c1109200a401284cd037234a468e8cbf1a4a0ba425c897485d347d48ec8d2107360ec46b641b99a5e0f1c174802705e6008c10d8029084e33ca060cd2f0182415c0dc8029004e008c012858d23ea16fc2e089628b1b34bc34185b6837334bc82b81b91a5e1a0c01491f50b6d06e68018d2f0206020431a858d0182140417482ef0a0e009c2fe81b90052009426682991a3a32fc68a8c991a491a0e08181f3010116de66d8d19003e16da31dc5bb0cd23fec0bc40c181822b6a2dac01f0b1e3f5a213cd1d1a66008c6468427041228122c6c103010218cc04143c78b22181433f85bf0af61984177850723a1027604e803f1a5e16d468e86830eba348431d858d1a661dbc1e345b7807e34bc081808301020fac0ec81f319b6163c2db458d9a5e18ec2c6875d1a4216d468e8683007e040c2d9920921ba3fac1c08c770156201c82b80811efa1e9c68c81f321d2336a31dc00d0c7631da2dbc3650f563f5a1e3cd3b078e02c4646802d005633cc82c8cbe878f34ec2db80411fd61db42108fd9191a00ac1e3458d8eba348469785b51a3a1a0c04e8039007e34941e9858d109231dc00690dd1fd234cc69d876f8cfe16fc805458d9a5e16d468e8683013a00fc081863b081a022480181d903e602ac66d80411fd21dbc69d87a71fae163437d8d368ebb34bc04e875d1a3216d468e8683007e1edc20388490ef234923dbcd2f0b6a3474341809d0eba346401f81031a4a1de405592168ef3004c8e980408ebb0f248ef4683871e0e5c1ce91e08b6b34bc2da8d2507660eb46908c9d1a3116d60178c8d05d200d4179821b19e602742e1803f1a5e16d463b8fef0d0516d6174803505e600bc10d8cf3013a170c697803f0c76010c3b686690b6a1a0e8248d328cc7243c06d8904813b34bc04e8663071e415c64446639a52027401f8d2f0206198c31d80410ede3df43d3868301120fac203840d1a423f3c68c4683807e34bc0ec81f30e96336a31dc1030c75198e69781030156198c0098083081a3462331c0ab007e34bc081808315b602041f5840d1a4207640f98d191f9e336c401875d0e9518ee00980111a32336c20681f30111027604e802d19e60274331863b005600fc68e8cbf100a34921e3ccbf108634ea04ec6631a3a02743318849007e34a41d185ad078e00c43db800d00823fac3b7876d05421de47ec886d191a00c4697859d10920144210842710aa332466986050b961a0c332817f02d6076403983eb0c6d21562d681711a5e210c1c18d0b10aa23d46cb88631b3923d60b88d0b0b5a00fc6978d571b0a3634302869b11663622431c6832015215601f858320251ede2d683a3007e31ac63887b70eda3f641c18c808f6f218c90a8c7a878f0f1c31dc00d18ed0f1e1d185ad109200fc020876d1fb23fdc2558669007200dc0828cf310aa40fa0c3c58306c9027633182f305d2480c68e81870402086c0c4803102fe34a41ac8849007e47a4020876d0efa3f642d68ff7078e322c6398cb700a2027407680ef11ea1d221e3c849007e01043b68fd90b5a3fdc1ac877d0ede053c6468c77197e01443a680ed0139061e1e38039037e061c424803f23d2198c9018d290b5a3fac31d803f1a5e1814332866d0d063ecc8f88e72878f47a43318849007e0f1c31dd2031a3a32346948d330b52109c7f543c78072198c1e391e91fe6212401f8d2f0c0a1a0c7ce92031a52346402085830ede3df41b2866507d615bc31d43c7807e0f1a331c039007e00d40178663037e0f1c01a866305d200bc179821b007e34bc5ce8c9d0f6e33ca64ec3bd23bd1ede69991e9109216d43db82a10082322669483af1a3116d62da817904123232331c2e9005e0bcc01a821b007e34bc3318b9d18da34cc68c8cf3191a34a463b83af1fdd31b61de868c973b18142e486830cc9218e020907b1739198e174802f05e600d410d8033007e34bc6798c8d1a5231dc65f8d210b5e00341da90d520f634cc3b7876d054218142e48f7d0cd221b443187b51a3234ec34d8d370b02177c33687290cc520367c387188d1b100c7cd43c7818e47da01fcd2f0d1a0f1c8fd80350d1a0f1c8fd8193101a00b42ce878902da097417785071a3a323401f8427084234cc69086050b963fc434190ea901b34a40d28cda878f0f1c627403f8d1a064c9018d1d1a5206942d68cdb0702142c406884918ee1dd4006803e8f1334a40d38d148d1b16443c485c10d1a) (ReplayFast.packedGroup 6 0x30c25efc72f0e52190c1818a7923f246d41a687f1110648042ea85eb0cee18448614bb197be2ec48018b56a1870c0c8da834d0fda3c9486190eb20a54806181864314f246d41a687eb1f021fb479292010e19482638c86790a321114612520380b22122900c6a90d7e1c5c27384e50a322ef46128093088a10ba8fcc22d053a00c414d4c358d521afc38b8519186947de31a8fe8a00705cc1558e808dab1b5453d900323c547d61b5909ea007400c0a551f394e603bc4e150038e56400a8f8c2ed05be09a2801c33f014e04bc018821e9d8b0f6420183d69a5f1aa435f8d2e9d1308bc3534d2f8e2a1c5c30e8519170d1b5653d8a1f16c6197480187290daa18e42cc85910e19308638c851914d91b5653d8a1f16c61ca436a8b7f8be61fa635e870c8eb31d6424846d594f6287c5b1872916fe197432f864320060cfc387838f14f21fa460c8c2113ea187476391f1032634bc74c8ec51d7e053434a85ab1aa60c5c43388910af61b54117827d05f2085474451f1829a0c5c2bd822f1e8705ac1344c218bf6175418189f50c3a19dc4408889029a3c943b48fef1e8631c45184c198d6e15ea3f4ca790e520cfc116829b042a400c38789f50c3a34bc3f44b7f8c86400c181863d08d6308460c8fb916fe18747584c21984240fc5c651418d521afc38b8f370a322af2842c77921b92ac628e8521156140de3709084a007400c19f81d122823d8a801d003067e1c3c81b863523e140de32e865f206d47c60a6904983a20c54081852d00fe3cfc0fe8251023140de19f870f2092184401f91eaa007197432f81d1062a0cfc38790030c6e16640b2826d206e07d2801c1d1062a42fc0fb900302ca47ae79f822f0af540962948369204a127a8bdcfc7065645ea140c20b050204728f4c30d0a4247e47f551e3a1ba052a8f0c52d02311bc602c81188ddb1bc437651df82fe029c10f47678ece1fca8e9c3e703ad474685082f8a39f2f940488aeca3930c8418e8aeca36b0c7c8da4b6394f6287c3998b62a38740fc52d51b7a16209ba8dac31d173d459611782f8a2bb023c091515181de0472899c2f903a615ea874c31521d12ede8948bb701222b7a897c16503f144a6047809316012b2e5658b5ca23f008c01783d8a22f00943ae50c780461d725b1cb631481427e1ed8be980520f425b1d0c70c220c0c152834f0fda3c9438a87190d52148428c8b630c7a29b47f789a696c7053430882c506060a941a787ed1e4a1c6428787010e2a1aa428c911f007e0c543f587c905721c3c88b807f1fde04640a58be916c62ef4127855106820c740b982f9213e1cc288bc3150c221c6428c851d0a1e307c06f91170231447e387833f222e053418a81030232093c79f5117a15201fc0a6511182320532882c369081d440604885430245402e294900aa1d7074c33250e983ee434e12682f8a18f0c0c15290c7069e1fb479290d2a1c3190c86ec55106821cc27a1cb63163a14647a150d581be0462869ca79215227d430e8d9d0e32269c38385191fde29b2863c2a5218e0534868c3150a5a01fc08c825b03f1431e1a787ed1e4a430e18190a994f23fcc52d50a78cbe15ea84fc643038e0832376c6ed0af54276034909b88720fda7c8c6251f21422e03480b4a103074c86d507b863a3d32839c53f024541be1908122a0b3111433c5053829a414618c807f03f5413e32e90daa0930534820c31900fe3d4a81fc30322e6211c45782d3206b1da41a6502f8f8a44ea816c0ef0a7e0482812c503081d402e0a68ffb862a037c03f81189fe7186c8c24fef81be3f5a7f6c16303893fae29091a29fd30dac2d24fd786d212926cecf450a423d7c8d14c8b86061afc35e86b71b3a30dc45688af0f2e1da47d2834d17820c6c190831d16222fb4082822d1fa21c4c3048f4105f22e3c18b8c8b15893f462bd8f9d03160a6a7e7c1630af53ece12881fc9b3b1aa435f8d9d0e2d3ebe133815703cd3e7636e86e70af53e4603481e88fd341bc0a647c78fd21f1a7c3c22d2151367628c8c369b2f0c540b281d103ed363632b86590af5362619691289b0b0e448534427876e109a174c5bb05d11eb61d687ac9aef16bc9064d71860645426afc39b2059163e2c790c28ff70eac3fd4d5b872a40ba665c6bf1995355e196915c990314ac64043c78b520f1a6a9c58123b534de21a91b69a6715048da4d298a8a447a690c19d2201347618a913288330edc20c4d19873a434a3f2c35d0fc911e61ae847884570554115475382a61d4a0e7c153039d1f8e1ad87e28fa30d6c3e843e586b60f923dec35b0f791efe1ad87be99af0c2c66b4cad8a8a32b2648c3291921212618788489a2b007c8704d0b8a324592682c5c3209d34061d69040892300742484cfd9e9a3f42341c59d0d0533e62cf909e99e70f3444e4ce7a2c23ebc7834ce3823222548d04ce18a26112c2ac4cd78a3e470a669c51f06963d3c8e14ccb845a037c8f54cbb915e32de3b48fa4995b0cbc3914c9d861e14843c98f25021644bc79b4c9982fa403a648c53d2221323617f83469917146c8d14c898a8a3c7c78c812104fe1c8a3d5c51f0f55320e29b85569903037c35f84a298ff31fc2bd8711045e3cfa63fc1810cb23d8a63dc315020601e47a084f702311dbe2fc876e98ef14cc28b855698e7320c640850c89db3c64392872109da)))) (q (q (ReplayFast.packedGroup 6 0x389c012802314161d0439b92832252389470c827b1c41389e0128023005204bc2a78a0b0156013c1c7928d24fa389a946c6ff24fa389470c8e3119ca38aa713ce211c4a38b47138e191c5606741744ffb8a563fea93ac22d24e94a2e5928b3b16de2d74192927aa51303441335287a5062e7a671ca791386338c53d52858a7e0cbc64880ef24614a0e5f58aed17da4a061958ce2a4ff094417c527d8126299292dc6530a82496c7958726a4f7496c79587d4a4f313f409752778f2e212293ad2251f3949b611686e30535491605c8a409917074410d8f630116190c645920ea15305944315049804e086a703ce071bba02b47154fd5871e178279cc1c5004e06f2671c64922ba322e78d9186830703d40c140b9868a02e233ec33f2489143e2478716878f40d445740b986060f1c05c8a791e1e29921e3c3c7058a0f1c15280ab046a075c2878303017249641a787ed0fe23c9433e43c78a1e074405c925902060c541e3815f03ee3d2c03f8fd50b2218dc3898605246e3cfc68e833f19150f1e28792590206338c4578769078e0d3a671c50f24b2040c1e39259017202ac11a81d70a1e0c0c1a787f10cfb220c53c89dd14f642a4527870f067e41242ec84550cf92ede29e8d568a1f02e4287871d0e8d143e05c9259062a08d405581d7176e057c79c822d056e347413380df060602ac93686a90e2e1c54287851d0a32184460f807f19c53ce65db815f01720c0c92c91b524ea0a941a687ed1e4a3ce293acbb7058a46d405c8303068e1fb47928bb702be3ce492c52738c5a15ea8c2c0ab02953ce6854807f0a5a3fec53685190e321c5c30886a923e23ce25dbc0ab046a075c05c9185054a495c1169225045a02ac0278a7913ba29ec527833b0dc600ec2ec8bb70536377c2e585fca30b02ac05c9185057208b43a3814b06761b8c934c0f50539461605c834f0fe21eec055823503ae06a65058a7913ba28c45278173007617640d44d97867a3cfa419c6311b2d02e693480b902be0b142fc8fd4817349a492c810301720a941e3d24b24ad02e69349259020602e47a082b91a2d02e692c926906060d3c3f587ed0fe23c6479287830dbe0c8c0e8831513ba28c46488a73230a059405c80390076293c2fb926314da146438c8611217e414402c837707b60f5c2198035016a299404585411066087a05cc31503a2461405583c704b6478452d851d0e32184485f8059017210e4532518583ea07dc03f8611230a296a1e3ca731baa013c1c785f71d2e299474a92630a8213845368725107e146443683c70e31496e329925aa4e31ba4937c0f9053949a6934815f058a17e490b8027038949b645787691f4a282a934d26914160c0c191834d0fd649ae78c9264a1ab14ac86a526993ba08d405581d724d21ccc5e05269863e0c0c1a687f10f064972933c51d07e61c62932c7d514c9498e23d8c80a4bb293c01d925d14c949868c5803524bf00c4268525d812610fc05b525b8126084a92cc0ab0299492e11692251e821c44925514d8a52453292bca310556277292ac03b149d494e3f68fa4a4a30c0c38b4b01a2722c02927c6c51959493654c8d331571492e1168f41066e1c4c7e852498b8e1bda923c15f03f11f7632f87dca48b197c32e91eaa4871af40b1826ca48318cc0fc4281811e0a0291fd0090f55411682287aaa47b055c13447d58a821f5291dc321220148e61c384d0a46f0b9491ac2ed228548ce65692319e360482883ccad220e0482917c4f30a06105a916c18b1ec5488619192209f2b461c7ca920ea4571c647af8848a453184485f515789e2455a378c50f0de1489e38981d305f1489618a81650d7a09a2140c1011e3e1f2414087e0a2bb15148ae44ed89da0832911c6430d251d9e3b380b6a443228c457921f99121fd290ec61d039207928f0c07f23c1486e3f6834c9ea33d443cf521996e63fac54d52178bf2057c0de521580b23eaa909c2270fc148361958122a403148418790eb0215442e8b9910b0db1478e712802d1d0144ee012812ea25f089c0ab8266a223023c1959072a1d73d7c79b50c3a27642763e28794a0d311748554fb58c6244ba08bc11700fe3ed2829cf2522d540267a7834c9fd314a48824f999e420d325d8c36908252c7685884a48e5b0c5c804472b9e42048a0ebc1d70dbf1ccc53d46d98a3a189484e46d5863e0c8456f43fd8c0a07da1fdc31505da09440fa41d78daa2d8c50f8a7b163a1b7c8f1872d0e561be437f8a79029630c40eb804b0385075e38781050dc630c418191b5069a1fb47928ff317623e641fd814d062e3d0c17c857103ad0fee38781050db21b841fe826d07f6143424080df02990fee1f3877906d63fa41fd909e87fb0b7408290b104a21294240850d213e0ff488846dfa3c61be437f86de986300c4016875c8dbf478c3718c31060646d41a687ed1e4a29e47f986de9863057c02581c48dbf1b8c36f8191176230c4431905302ca074c3bc4c318c6a18b43bc4bb7a1ba0c0c116833b05361cc40b88531176e3c8c56f8b01063e3e9432587eb0f92084a5efc56f20d12efe0b88fa6963b29ec50f8b630daa1cbc394864306062f7c8fc91b5069a1fc44418bbf186217542fd8677228e18745b98b7720062c72618c303236a0d343f68f251a5e1c325dfc303236a0d343f587c9171a2efc0e482110126) (q (ReplayFast.packedGroup 6 0x3b1c7228e7908aa3f340d185851a2109e617691430239018e1998345062e040c11a87951e8e18e46968d311c163a647638ebf05f2018c0e381e5034616140ae87a91f3e0abc13b82790fcd2c3e5f58c3b186a2c3a447c7370e8204cc05c888f15ad410e0c0821e9b6702ac6d9814c9f5f190c38f4fa38da21c9a7a8c22d0d7a1adc7e84f478e26410a6d9c741252e269c6ce8a789a5f11ec2948369093d338e04884451ea22c1a61acf1924620c9c0808f1f1e32483c142808b0fc2071c1104b8d88661a4a5b9c03104352c1e193910095bf14a4794428586521514656828502412b2e3889164911f2e3c5c68f3317051eee294888e8dbf02ac5b19140835336cc56580ad0162381208ec0ab15be2c1c099811d03520adc152823516e61c745b186df069e1fc43c18a0b24ba277236fcadf160e04cc52041a981562b7c5838133023a0b145b9871d054a08d45b18a41060646d41a387f10f761b7c0d44b738172282c4fa925b14f52c1e08e80ab210d2b7e0558f470239211678587cd85fe0d323cac31700b204447d7411d8f2a1f34505811d252e29e430e830d03920c5c58390d505022b7c02c8719108a13a43e087c324a643aa583c7cd1416047494b8a790c3a0c346108adf915e1da47d28a40823b1cdc08e47cd8e660472390cd2f1869047608e8a7a89db0ce4938411d9416496c08e42818d7e1cb2108d29102d6099a08eca0b01722e3c196811d0f2a04cc8c78b7c823b1e5418b80b91f461d1c5b98adf25160c34108822d0662332c1408b11187630dc30e85190e32228c4558f1f0f8a047490e86a924790a06108830d03924a2c3e68b0f160e187432485190e42228c38c42118f2a4a1c0e4928b062e0c341088b1118760a0430e87c1114645dc38c80590a32435461b4211861a07246718b0f0c3a192427692591146084438c87cb09ca22e46ab4ce38202023c8ae8d290f3a1e7c3af87cb0506082a56fcfa317822b7c1978ce29f4702ac7d147cd811e1f32883c545065e3c7c78c9106a523099c2d0826aa4b734cc532518f9f4a4a443f541838672060a8bdc1c922f53f3e13482f902ae071c0f24bbf81be1cb4136822f1f9d1c869458f190f9213b4390820d250e1b145df471b8a3a186c38d411d861a023c0e4915d0246047461d84e501d21874863871b02e2463c4514b73a4b62dca94dc2690b3a3d0a949c0690c4a079a8e9d1d305f149be78c8caca4b318743e0887f252513b619687c909d91e563ca89a6a2df0c8c1a6479581561e540a64a9982ee45ba3caca0b06222a64187929700ca07247f587950f8a078c0ab8269045a03fc187929700ca07247f587910f2a1f140f1815704d2089c3f08325146149362a7812ea4331b8c14e50eb844e08b43f0832517b92a6654c92589b7b3cec79b4ac3845a49ba54cc0b9243249348758a99158636f455c84450c963c4a94cc529081d43ae8759297817227d2926c73b24994a4e42280af0cf1493690c9293158a02e492652958a9e03e40975293a4324a4c875c6a921d54a4e05c8b8f065a02e43548f3711464a4678c87d5170545ee325917a85033c7c140915d17d94a3e3cb88baa4b72e3c56b928117191f3692d915d02e21f32875d0eb1fd5486635480b924314a360d18e86a4332a6c8759218a5170cac1968b108f9b1f3410552898a0a13dc2505283865a3c7c8ae52758d2a1d6289fd2751cee44fc6ef5275a4ea067c0d28e6aa233150488c527d82ae4a2293dc1d124ef008c8244ce399c6282a93acdcf0332374292dc545065e08b414d90c724671b140749232a4ab0cf48c25245861e1eaa918c643230d06461878f3c817302e40c88a40a45711fc36d86b71d1106461a98190a3c71c0486e51cf865e15149189186a2eb0f3c0274191a48a0d540c847898f12313a0c8c1910e6e1d0453d89c314f23ccc5324b6d95da2fac5f291cf1e3906460c88133020a1d0439b924b14f6269c5188a7914ca2db4894c32922e9322e1978c8aa18f08b414c4191817206445204e5d804a431a718c05924ed06461aa81909c4f0c3c290922a9c03228c78c8c90910f0cb492d419181722904443819124aa057c01381c524fa057c01381c51cba02ac0a34dbd81262ae20c8c887062a02ac92a8027028e040c0c8822d244e00c493a829c959736f470080b31c5106460b88191231600b42e2803114162b2c8948e269c33314468b81a71a552b2e59d8acb1c32478c13f8e30a4ab49545054db39b7a36cc0578ddaa4ab221c0b89255005a1d7453d8a65065a49ea92ac031110d450692a89dc9c4f36f48f181a71c59221e055888702be06f48a08e27028d45068a0927d8e0a34728a0c15f1cbb0bb47a581110e0a09b2713c88702be06f4055813302be17b42fa87051a3a21548f8822f1e9649cc04148878156221c116829b1c4e397274dcd1719ea066c6284e5d845a0c5491286e70dba051c2bd8103244d389e1168315020a489c11692750535221e713888714152db6290830f062a1e444518f3d1092450438c80d100b209ac30882ed03f5221e44387410e6e29ec4e1928114f1221e505813316da28c43a0873713ba05cc4d38a7914f637447408e210c92069c05680b10cf621243cb888696db049c51887410e6e2db40b98dd11d02394c0d3827f1d0e1bfc7454b6d96da2dbc324866725163a6c13d8e5c9c4f) (ReplayFast.packedGroup 6 0x1c3c1169026a5bb0bb416f826e9d0f4b747408e87034e374296ed2dd1bbe06746ea52dd833e066c74b52db8aa6053296cc02b005a431a96bc81f0ab14b5679d834e878f0c0c1e39250a5a714e419092d18ab23e3c09152cfa40a048a896c32522594b3603c814aa34b14e419091a4a597207c2ad4f958c4a35c23b3c767069d36ce78c8f1f03a20cdc7ca46b58d6a36ca950ccd71e9e1f32588c32306422c428fec30f0f263c9442491fd00b24a82964cd571eae3fca963cf570e3147ce8f98a30a58b16447b352c3857e05f4841896282df16740b74f2385fa3c8a921c2c524850a4e14986a2a20315040499100a58303fc0808a829e633cc46484f2b9e56083a8f0c31923c14afe07c906aa57b06646f94fa386523e8a8aec32d22b910e679684388fcf0cdc8bb41db860a076c12182370fcd4aee6858c24a5730c0c38c52b78db611fc26552b58db61b948b64fe38b9a3f8a959c327065e2fb2958c1c9060a1d7a919c63320a14406329843885370cdc0be832f0a8a3264919829a8fdf1f0c3af823d03c90a36114831d214e1fbc1465045a08a4402957c2bf053543ae1f392a49e7b43ac79e52ad82c207e2952c529082e4a9420a52ab8b3a18da954c6e120514a9e3718730994346ec65052a586d211b2951c5290a1a100425352a18c2207e2843c30f210d1a96352823284270ccc1898212a53f08c414d529d82fa0cdc64542498452092243fc32310fd46f611491bca52f49bc39251bd854e46f294acf1f1e323e527d1c53d1f4548fe180923ea47b3cf479b80d124794a461848ff2a517146c7af8d0aa50f153c8145271869a3d3c28d526f861e22d445e926b9f9a1fd221cc3df087210ba13ac27504194996196926aa4bb228c3c883071e7a08fc79b525b863a0c8c5f647858f0a0d3a92cc1df0fc1495e2e1857aa4ab192c217423b86724a520f1c23b03c5494e2fd81c2a41f483c4b1523d8d523ca2918c1710116086a907c2ed19313f361878fcca413034c06b875a8fcf1f9c4578714a387062410d51b58b2e05b28d0c231231f1ad42c451779e3e3c6488382ed1f29084e0e88f5d116a1e747ca420f84260b4c10751658ce21c625d8c45d1761450603185031f9144761969264a21711b473946bb8d761ad464650eb848e3cda28dc3070a36036c08550a7863a0d2a7aec30f0a421e4c7928f5c9f2b0cbc7ca5087a48a3d7c7f9502d864e40b27aec8491eba1c6280bc329227140563c9810a9f9b1e4c7928f3d1f17091479b4e33838e1f826d9c6bb0af5361693787ea9a5b0c8c89c4d1185fe0792646c65d214d322607a875c83d30bfc0f44c219c66383c0568df09823038c1084c0b822208425f5c32919121e425b6c545065e04825b1c32f19112c3e197920e960f14a420b8503094d1f0688387ea8dbf495c520438589f604ba0eec38507b1047604281188173077438a401d803a0ae400e87c1058a0a9411a811d0dbe1c7405c411d803a1c2c3e082c5015608d408e871d0e662d8c027846d1bba377c6ed83b118221114605411d803a1f0415280b981720474055814b148227d45188a7b064632343f58f19192229cc447c0f7067a153c423c0a7025d1f061aa801c8f2b190c045821e8e5b11ec031c3691f150076031801d023a02ac0a58721845a075e07a9170803b1e54031811d0156075c176814b003a029c32fc21b00621d7200ec063003a1d1a157c6bd0af5075e00e879500c636cc18b8103023a02e411a80ab1e8e052c52082af0e5a09ac134811104aa1d1c38e81d721f6397405391a108de06a2157c11d062e040c3a382af0cbe1af435b8846855f1be486e41138b3218e200ec11300c61e546d987c10e4202ac0a58a41023a08bc1768d8d0bde029c10d86810d12007408882ae803b09b492185a324ae00d471f8e8f1d223a5c7498e99003a0e542d68d85202d1f0608e8113045e1af46c687218226047417680ab00c6052c3ca8677814e088210bc6890821044e05c80631b6646143ca87c1062e09ac08981110e4204744fa865904d20a0408180ab0d021a24342888f02c6168c2098677042e2c065f4804e911f02e44fa811d1e8e3d0c2bd8acb042a070c02583750826470c520487f9e621c92390c31704d2047405c80a70442087c0e3817f00624a6c858812f09fa105c39089f48f8336cc08e83170f2a040c35e86b70f821964423cf470af51f0635b86bd00c6461408e87951b660c5c0818f470af6029c3d4c18d043d1e5603192550239085e0d48e19042e0be2390c84714b519de5ae910b16ad018e08e8db3062e0ccc0818063045a3d1c3a087370cee15e47b08fd08cef047411686768de316746984677831245c4015821e84f3405438a4253862e037c1084157a30e0cbc2a2911c80c704741998db302661d0439b888f061a018c129864314f218740ab80df04f221fc451920882af29e430e830d062e0474136815704f20c343e088a303ce1bc438c42af8436009c0d44253823a0ccc91a825284f33c7c13c8bed16222c1c61942799e322db41948c351601094e6d98063111e047419983170e82040c05c82811e8e09a453c825304ab167431c42538c3a0c346988fcf0f8a22ac61040639b66223c186811d06661cdc3a0813301721af437c87050e42228c45588af0f8a220c587861d00c6095412982790c863d9c33b86791d32))) (q (ReplayFast.packedGroup 6 0x1433488670f623df49e285af277e064c6a98dad0e0e12469cf8cf90921354e6a98dad8e0e346c6938d011a7136a62c183af2095354e2198d530e0e10626a9c7070b5e36a46a983bd1a3d36a67ea868c9aa7168c17a82e309ee141487d908d094607ec9e14cf98b0234e2248cd23076a4e8c2ef4005a78a00141db8d26883315fc2c08da91b1631b46bd400583264efc9e28005036b16bc68d80130b0606d469c85e10b0621a47be904b0922120c8788ca2836b160c388825d0b421b0c24183671ed24e4a002d3c5277e06d40c987130a120bdc27f84f70b46001420c8fe31a7a354c3838d38883300149cf90ad0402347c83b8d3908321bf49e385d28833168c388825d0d86127465184191a4d00169cf88671fb2001469a85c90b8e347c69e90011a4d00168778c8f0d06348c33980048d0721b415088670b5e1a0c6d68c788d073f642d190ed1a4e347c1c1802b1981001643682a110d221cc2d185af02a21c4c28482f709fe13dc9e5901103b24f340208005001a003c63c8ca30d0634c42bf86011abe189c4008d1f07d63f8c67c8d3d0d2a34e29e6c0b318f21a0c698857f1abe00bc68f53cb84b641d465153c9854221b42b353c78e1e0a8443686670cda159a9e2d3bf036a34aa9e1c25b20214f0638982f505d61c3c2e4802f043619aa9dfc1b3038617b42cb93bd8e261c442bd519d8a8a467292bc7130e22495a637c00d001e31ba9ddc7130e1e06e28e6c57f2399364e6c983a318bd4ee613e82891985344e3688d511a2609ec66c51d9a3b2317c6b783971ab947668ec8c55074235528ecc393075a315a0d9c1b323b24ec601493b0a76b4ed46ae83a71b014ede6a4839f1a854ed61d583b11ab14ece68d83ab1a4d4ec668f839f1a4d4ebe9d78395073e35729d7cd6f075635529d6d08d03f547660db8d2a836706dc69591d9036606ac9d5ccf50cd2345c83193a5804a33028ecc1b3035606dc0c988671a5633d468b93a51a7a349c2d788b31a721c4c6908d1b0ace40c434d8d310b8e47649d4cd35274f19cc69153a58b5e159c2f090310b0634c468d939f23b2349c6919061274719cc68f85c91a694e862e3866aa73f1c4c38885a30af54e762c185811ac94e6e3cc9244a733112c30d880ca72f16fc2e581bea72b094411953938b5e17829c8c5bf0d0a17f23acc2450eb103062d780c0a71f19243c7538d864214e47e0517b813645ea9c5c30d0c3a203233ec70f0cf94e2629c851525a14e1e29c880ca70b0c4c7ae53838122110c96953818fda1fcc9bfc7931e4a207c9bec8531e6d431612e90c4a6f70c5479f92270cc91326264911aa6f301ec209537787ce10529bac07d009d4dce25c84dea6e316ec7fb536f8402229a9b6d0091e094646191853d23224c2a9b5c2ab13bd4c9629b932522d1375e6eb83931bb14da609b89c489eb140c27a849ea6cf151c8984c07980e25e4223897e980f114c2268c06a6cb29bc53c84db14a14d8e05f8412a64714dc99153618a52127a4b8c45108ae25c267ec2fd0c3a33f29afc527023147062918f288c0f470431b87130c0d4d7629b830306461564426884f10ae3c64792876922d21c5c1a586c50d520a94386535b860618748a787cca6b3145c48253578b860e32249cd0b0d62124a9aac30702153a8e75183af07463a7a936c769069d485e15c926ca2a30b1490b4fef8d7e3fba827c32722a1332e0ea904e9563145455847d5865a1f52179c31719950b86179803f0c220b840fd42d9833e0b62635c32f18d5203628a880ca6a728dc26d8a3c97330ca45cc507f860241fa854c59321513ec629b8fb10aad2d0e59f84d916854d4652984d914ed2e86191831f063a2e829a7c9d909b6274a987d30f25c24d366f383a71bf94d2e1349349912a099a9a3c30d0e2d4d16185810ca68748848b9507fa0fe0432741cddb032e3a0a9a0c5370a7214cc586533f8b3e0dda99ec5370a7224e27efc5391fbd4cee01885d2a6733d7c8b953378f26212402c831503f60bb464e4f17993a21241768f169fbb0c847ee520d811e483299ac84f0ab14cce67c91f0a1a7434c2ac53318ba215ea96fc40d25bd4c0e9818914a60f4c1c48a532f89b6111c52b4ea9834a065c7464b558a2614445aa4ea39d460e5c754532d9d7237740d38e94a6234c3c988532b86023f02988cde7262237f2994cddf1bae0e546ec53278a0613d42515325a5ae22ea991c9750ab14c8629b91688f733a4c6ed8e831d6e1ee475a531f8a6e0c8c7e0531da27e095c6958c512637067c67a531986461e3a86ac31721a91ae611786b8a62f0ebc76c47818a2e1e0298ac05926270c04086530fa61e3b741cb8ee8a6230e546f6530f87460ebc76a530d9d2a37740d08e74a6170c0c8b75309a1f6104a983c4db12354c1607484d0a607136448e53018ba218a24bec5130a2225f297fcddb25fb066c74152fb889a114c52352f98b26165c13452f78b2a0dd297aca3d09ae28fa979c323078d2abe28b85130a222aba669c30b19a52b6e29b8ada9d0b39d474281971bb94bc6383826ea5df0bc4117849aa5db14b420752eb8b3a05aa974c32106994b9e17682df04214b9636082688d731ae42c444a1a1621284132849ea2670c5489952e38f260432970cedf1dde0e8c6f852df8b360dda869cf8f024107ae29c81eb0241095e12b90d2a04f) (q (ReplayFast.packedGroup 6 0x1c4c3888d351a4e1724680857b0b4234e20dacd23030e15fc2ea809d0cde16a42f48687036a346c6288d171c32004c2ed85df1efa21b41508d27084e1fdc8eb8d39000a168487c84b28bb716a4337857f013a21a42ed41b58d0e17a40da47ad800a1c447fc41b5813a314401a8cf5033e06d2378cd7719e91a1e0ff8d1e8bd307fc0148d1e8b67190c04e82f509fe0bac013802319fe324c112802504122eac4a8812f01222b62259cd53193d061e0ff8d1f035a34ac389870f030e06ce2e481b2870300d49e04187830e0e043788d52870333d40cf8418830f346c0c38583013a34d42d485e0830f027400288691efa34c42858c790032061c1f582e98d1e16ca0ffc4b30e261c3c0ff87ad1a560e040ff82e907df1c4c17a82eb0e1e198433385cb04350e06695866d1a3602742d6858305d2323c343880b10da176a174c02d19ea0ba40cf802318a107fe69a81ff1ad6346c20f838107de07fc6b58d310b671c4c955438183fe35ac68d85e90fb6346c002850b07020fc61f88c788703346c6958583013a16cc1b28f7d070116ce002850b003231e21c0c41f0b66027440383808fb707fc6b58d1b0d2617a62cb841f0e2617a431b8d3107df0fbc3388c1a8bd3165c04e87130e2219b42f483ef0d1634c22f4cc1b180a17a42bd47ad8b7e1a14330468788422192174cd1b05d212ce0ff8d2285d30ba41f783f1000a123663c850b1a610ba600281ff1ad627520ffc09d000a349c2468c5b0b5a12cc87c82e90b6e1f6c0ff8867188e3f642d68383004a325a174c4b30b421c44693800521f24a24361825d18b616b4246809d0e26329c69f8687198a12e41c182e9101233ec2bd82710b9e417413f8d668d0f12cc2d08d27000a43e404e8687091a329c012837907ae315483a876d1fb2229c8008d668967316c2d6848d1a4e1a1c1bc809d000a1c4427b870f0a0a127c9ce84b31aca1784433886b1fb23e7c1c18cc50f5a123c653802507ae31546c990011fee08d412d8d67095634fc45382b10ade217a3d6c50509ee127c04e8005169600941eb44b398b6123469385b70b5a0274259848b18d200943ed8cd510ce3f641c144b398b64e74693850509ee127c246868706f202740028b4b07ae00943878b670b5a0de427f8505099a2d8425b84b9096612b466a8c3d116621a46ad8f7d06ae14741ef8811116a3d548b48b650e822d02246cd270d0e0de4002848d07ae24046b08c630ffe43e494487ad195d1ffe34389011ac2123463180131a4e02746d2848b1a021fe43ff88031fb220dc3ba900126e6369c66780311a12475c3808d4a9203346c343848d000a1c4470c89011ff3168487c825d25121b0a480c6871a4e12341bc83d71c32001427b8505093e24042ce90e318a21eb465149019a4e141427b849f0d0e12341bc83d70b5a38641ac809d1a7234c4245890118a2160c2138d010c261fe438088590d2a34f2246c0051ff243e468d8ca3013a349c7fc848d107a1be469e4ff99a4e1a1c27b8505093e3fe46b08da51ffa00946674ffd89160de427f850501d212e42668a6a9ff334e40138ff9274a1c04693809d0b5a3ff467d848b215d43c667a8ffd833a345a7fcd3a51a4e4e742d68687013a0e0c405886d0bb619b46ac870c914f3f6433487130e221c3c5a9857b0b9e171c67d8d631ff2194c4534d9396961ac45964d598e1e0d542b2874698b734ac343c6870b2e1c4c38885eb0af51d560cd8ffc8d0f316c6ac80050b2e1a1c01c809d05ea0bac38786910eaa08746c990ef8e163a6a6c9cb5316a219245914d59800a165c3438d3498b73144062800522ea314204ecd59071e316c7cd809d23b11a1e2df86869ad7001428484f70822142c2074c5b9ab202748ec8d6b000a165c0b58d59013a0e3c17a82e318b61a346b9c40503f5316e68f8d7318b60e6462f4d73873a0e846c04d6b9ad6356404e8c631ae60e846c94d6b813a35646b58c57073e317a6b5c09d07460edc6b74d59813a347c6ac8d6b1a460e4468d4d6b9ab202741c7800521624e7c7cd804f05ea008c013802505c6448c68f8d6b10bb330427f82eb05ea086c3878667025e0bc42828d2b191e33d469a85c10546135442e4d6b8736348a6acc38f000a4332636cc6d1ab235bc1c88d809ab30e941c98d6a98db35546ac83991ab9027604e84198052314204ed0ed21de0e3c1da83b7083202740cf8c6d006a33ea636c5a30bbb354c67a409d9a364e7c2e48d99273e169c2d18c6d0bba4734336809c98db3e6c1f5800521620764434887318da1804337862698db348c6368d94883343bc1bc838f1aba001485a90fb0d7e1062877d0ed07560ebc0148c5ea1db34ac0d6c59724ad001600280350359415669c85671a4e415443450918e261c3c336866f0cc234d23acc6950eb141de523862513d506b60d68d1ea097004c8484d538e261c4499841b38d1219820d6c1b3035a3142421c51526b906b600281ad1a5600140c987130e2216b41d18d530b463fc44218f69a062159c3368dad013b1c4c698809d1a4536b63398d34908700146a9939f0b9e1c4c38885a31fe20e8c4338fd91a7a34d4421904d198200ac6474d539a36160c00981930ee533e6388870f0b9e0a5c37b400599ea06cc0028c508f63316c1d88c5e800b4f143d883a3000a19a443393bf03261c1c83b8d388f63) (ReplayFast.packedGroup 6 0x1a3696588ac8d0f3a841cb8ea68d071534286460987260e7c6f446078a720c9c86945e9874a0e4c6f544d389a606422eed33919ad17460a981550ebd0fd629083f5241516ce0488b0e8b4303440c8456b86460d2a2afc30f0f263c94933884889a73d7c90544b38d52034490044998c22124602c8e26891b140c94c44279d7a130472d43f18c0a1824110436f822202fc04043678ad61aca020c0b1076a0102174c5850bbd07fe7519328836b0c3430e85150e3106b67cd807d2161061e75781a31d250276201859906de126424a868f0c0e157c234401f803e0d9a002c1ad1a4600140c3840305d100160028187216a027485882f505c61afc6b990f4836700744a1409d800a061c858809d0b46438c27b8505094643d42028403036902760c3800521620bd4171809d21ea10148ee409d830e06cc1e48d2b030e06cc1e583c91c324e7c0ff85cf0b8e0ef42d385a3013a31447b48d1f10ce3f640c3809d1a6a33d48268683191d07fe0c381b30792109a0d9c005030e0b8c2d190b105ea1a349d641ad8366061c9cf83f103fe173c87883f10366061c0ff939f0b9e171c0d685a70b4602747b493ab10cd07fe1f881ff036617540c38427800a3ea485a441b861e3d3490543f183fe06b40c385a3000a13dc282874f07e1106615c8fa883ff061c2d181ff0e261c447f88d35030e168c0d684d3096606cc0c385a3035a134c87a939f03fe173c38987111fe213fc28284cb1b5a001485890fb0baa41a4616825d9a3e34f425b8d2683ff061c87a85a3035a43ec26981b30baa4e7c00290b105ea0bac0ff8dad043a174c834825d1a3e33d469a8d27033a107c68b8c270e9e438c69c848f1945097636286e50e1e2d945b88b5f164e2da428c85410ca60cb42398d7918821c9c20d911483ff349c0c385a3035a134c9cf85c70366001404e81ff084e328c871825c83ff061c2d181ad09a64e7c2e381b3000a42d411a809d083207fa213c1870b4606b426981b3013a123c69c84198e9e097668f8d1719ea106469e41ff9a72160468f8d3d0d2a40ec7ff86b2836706b40c381b3079a34aa0d9c1ad0052061c9cf800521623e6c68f82f505c600940278023004e448c42e41ad891a16cc2468d1f030e168c6a98cf5030e4e7c2e48dad000a42d462885a31aa617540ff842709fe13dc389850905ee3f8c2d0825d091a06b421985a7013a06cc02082a110da12422d0c48d030e4e7c2d085d11a3d176e08381488b4312342d085b3a1da347a2d0c48d1a3e061c9cf85a3013a1c4c28482f709fe13dc7f185c91b5a345c67a884b1a7912361bc8433030e4e7c00290b50b461c4c38884f70a0a12342e28ff10b420f6487d85b31c3209741f845b3800a061c85884331f3642ac04e85b31b5a2d422d9c1ad000a36846d1850b23de32122d0c37908661c4c0c387110b4612347f8939f0b8a06b400290b1013a31946318c671b5a107c2d0863307b23e6a2d0c3d9181912366288427091a19b40d68187273e001485a809d0e1e34c467a850b18f200342d08d2b1b5a07fc020876d0cd24dbc33345a18b7e34d487791ee891b06b40c3939f000a12346288d311a56142c2df8c791a3234d2246cc510baa061c0d68005216a02740ff93c9084e0104006848c884f06b400280b3091906ce2ea81870b460274002800f0366142c7638cb11096438c6a641b3830e168c04e8005001a31bc8718426835b06b462880291a3e008c0d98421191d06ce0c3939f0366171c2e58029004a13fc28284d505d60bc41518d2719ea34f466084b705122f8a0d9c005030e42c430882f505c607ec2ed843309fe0bac0d986930b66008c11085a1177202fc4c28c8f011e44ec58145b3805235e43088005030e42c417a82e303f616cc1e08d1e8b6700140c390b11f3601f401485b28bb700140c390b10c220bd417181fb035a31441e6937519e51686210841f192910660ce9060835b18440d68418884f321463a8c87109631f20d6c433030e4e7c21381ad0b921a4a213c187273e179c21344b3883e347a213c005030e42c417a82e303f6016401c8433273e42d404e870f07b21a4c7cd85cb0cb241440ff8a8b16922c8c5a98521061e043494787d4883300e42198187273e109c87684b30b420f6420c45a189fe14142df85c1099634d46938d1f1a7a107c25b8c2c896719c469585bf1a69109e01c8433000a061c9cf90b50b46175433a841907b2354c2e485d505ea0bac38781ff043a2dc45af8b270ca634d220cc1870b46027400285051f3643ec5a88e19218a438c44943f1a1c6128a0ffc03905ea0bdc175931d1c3106d617a82e303f506ce33a86711b45061e34380351a36061c0da809d03661a1c0d68d2b0cea412c7be88690de106d669881b5030e001428583f11a3506d60d980390d0e06b40c3843307b6061c2198d6b013a00145a38687035a06cc6958d31033e16742ee41b388321a1a0c3c687035a34ac69181ff036a061c6aa8d630d124eea0c3c1b51a46061c0ff8d1f0e261c3c01481b318cd061e34381b51a46061c2bf84b30f5a16846d584270cda3562213c0351a1a16bc2138d988b431c4c38785c90cd61984100866d006a4c6c04e80c119e912ce0da8d23030e027438987110966169c2bd85a10baa00e470c801321224152259c5d5007238640c3809d09663df443490308967))))) (q (q (q (ReplayFast.packedGroup 6 0x1be41b7802909990dbe00282f105c609a46b582eb053217540de90f10e261c4427b870f0a0a1bdc2b7837506e618e4251836f080a0ba41c08b1486df142427b836f082917162ea870d0a0a13fc2678d6b0baa001438982e305e2225408982670bc600a49db85c505d210146cc45c58e1e2c5c5908b1b162a1b440df4287808205ec01280050baa06f487882870df24ecc2d4c70f16a60bac1788299166a13fc28284cf1a262d32143c04105d60bc40bd8025053200142ea81bd21e20b8c27b850504d2127c1438b351b26353c687827b19a90a1e0bd8029275d0a0e14383b105050a1e6a482431b3509766bd82431a8505ee695817b04b90a0e6a382431b15097602082830e0a13dc282825d0b2a127c6938d390702314468d848b075a2f4212ec7110e260a1c37f82830e0a13fc28292570af6132c2e2838104ba3a6c5974381800a345c66e82431a71091e002824719be33b41228c9a848f32cc121824719490ba60028cdd18f20784698417b9a56009437f80270046141427f84cf008200140bd8193009e031480f8d17032a33d20bdc2eb09fe04bc17a82eb04360b8c002804102f607d401487130a1213dc38782e9018a011c5918c6d0b2a33cc8ea841485d31c4c388804f050f17b48384283800a0b8c178870504d105ee27f82eb0a0a02fc013804f032600a40128023025e133437f817b02220514104c743028d05ee17584ff025e0bc414c800502f608246618cb90482325a104c0051a2e06fc6728cab048233a20dfc00519de090465a417b800a0bc4171826705d60a640bd8d511a9233dc66184bb05122f1a0bdc17b142226cc0778a1c82f732f43d78cd88083010461f40c187423eda020c0410e16030467a817b18a206bc866417b8e0208140bd81a51a7a349c1db91db10ce3f64800814f806a347a060c205029e05ec002870f02e216bc0cc80c118a206fc38387011a7234f46938695076e23dc5a985e110d2219c4008669041242b43278d34818308140cc85af02f64ec42f08867018208267ec871307021a2468f863b26e2171c12e40c182f608149d88d35018234c43478d588183066433780c10046323a102c00519b905ee002817a8083001461f804102f7161466e40419982179438587b5169230fc98d8cf5000a01040bd886d05421c048798cee82f716bc9d485de808330fc2f28b4919824c6c67a804110d24e4a020c20502f630fc2f28cf50b5e05443d38041100108162f2870b169230fc660931b041200140df88f682f7179438587b5169230fc660931b02f633d414182870b5e0a9438786950d9217845a988670e0e0b1c3348c431b562fbc856820506060b667f083488083179438587b5169230fc660931b19ea0824002870f008206fc5a940418b5e00142f0886710da19a415090ad0c9e07346c38ceb188200440ae874b00820b620bdc70b0bca1ed469a8c3f169200140bd85e519e905ee66e85a902f619a443393a705d133066288209987e2d2438585e50f6a008c0028cf51a46337469a8c8f1b5a16140cc80c18412030261fc70b1a552d263858d2b1692348a3dacd2b1a461ed45a4c3b11a4d1ed66918d2b000a33742c28cf5033216bc32187010bc234f443386690f6a3304012886d0542219c33488690f4e34ac0028cdd0b0a33d40cc8c3f18a2004485680410e9605740e482d9861a0b623d8c7b1076a0edc6c045e58e162d246958d771a46349c1d884ff0a0a323c01a80311a3e330426685e496931c2c6d080051a56348c66e8d35006a347c20f8d5f169206940138c509abf001466e85850326357a6d0c0351b3334ac691839b1a3d35e6290907e8bc713dc28285e29a07340c1d88d069aef1c4c38785cb043219aa6b9c035037d35ae00282f505c607d482b8baa96472b3c5a98b231a1a2d226b3c00519ea33740cb8c5086a3110c1a84d6586420c0428b8d63a01204326b0cfa51e4245726adc4571f81355619b81d125b2470a6a9c2ed05be099a4edd0b1217e42d24ecc9d913b627726a6d2f51481352e2ce91e49a7f1a240634d19855a0d3a686c7d51e363f1a684c2fd22bd2d9619185370a2a2d9267fc51719063ef46574cfb814a0cf47c64ccf867a443a662c769066e4714152917699630c0c7064caf860215aa653c5170ab131d61988c7499470ad47d34c9f8a6e355a64ac45719270cb49c74c8786663d8a642c07903e91f6e29b87da98eb0ad486b4c5b86aa07123bfc77f18b606549464c6f865a194c049911898cf1d8438c4bab85ea2eaa631ce831ce5316e74081991d2d30f6052823a8e3f14dc38f4c0d86521e3a603d2c7230d301619087cc97c70c7c1a64bb9a5c6213a5d5c00503ed2da600282f505c607da5b3c3031fe52d961818fca96c3154c5afc73702952d2e28b830127192d1e28a830327192d0629993988feb0c643fa4971980e112c4b84b279f7a0d2a56cc4350ab125464268f1f2059250e29484a68feb01e47a942d182b239b2125c24b115e0b443fa43f7886e0fda480c07b21a922ce296807b0231217e188885e914f08b419d921891270c0c8a9486b86123d3468548659e9e042a42fc22d056a09aa42ec2c502be09b2425c32d1f61202e1918ada900f213c401cf251a151ffe19d92168fb711342ac47ad8d8a4c82227c44f1c25109e2138ea68e9f151c2664727818a11b2378c3331fcd) (ReplayFast.packedGroup 6 0x29c2f486ea89f300fc0c681f304da16643c3833305d213e479f4787866607441888acb106636348a14761a70a213a3a5c01d1316179421e8982816f02dc3c385588c1324cc21a89308bcb00744bb418d862207440fa833305d23cfc85f859d1e962b2c01f92770b1a18ec14c86050d02352c33e80a7014647ac2df8e870e9606341ec85e50c1217a4567474b8aca11ac8f081468c7740140168c868c130ccc0e8858d24ee42fc18881f50b3a3e6c1ec868b09f318dc3029234831b0ccc0e89277062207d417490bf0b3a3d2c31691eb031a1bc464380a70cfa16fc104ce870c7500fe0e882e906220ccc01f83fb05c20be201fc2e9066607441888111007e3c4412882f9020a13e403e82088b1b00bc01a821a89f30ccc0e8803f1e220c44174825105f249dc13284f90a0e355408880830b1a030c10d80e30062182424f46eb8dd62b3a304c483006a14047cd83d922620e3c37f86091a7620f469246099afa35b46a08ce5198d17a6751930f0bd218246f1403f807e0ccc0e891430d021cdc7b046eb96a6084c545403f86660ba4308803f03a20c44565914303e618148f5867d1fe216fc378877f037a029c31dc333135a179664589e085d30c4417882f5000a099c17481f50222038c18882f1000a1afc13442e986220bc4002826704d21c4c17a871106660ba4872822104361af47f842e985e20c44002826904ce1c4c19987410e0a044c35e86bf05d2038c09985e5000a0bd4387863b04361dfc0458b1f16422b2478e8b188c771c4c388818d0af5179600287130e2206f40c0857a8bc7481409045e18a3e019c83f45df8a3220422e2c31f254116de1908f99241916d629d843f0b4f0dec218459f823646122c7c5130642161631283828afb3c847e345498b663e3c1a844f78a660272262c6ef0dd615ea249c51719050ebe29c920c87070c0c8a7834c85ef14dc28887611a150a660e8821b1ea6352c0fa42878602219465742838f263c9491e425d81c2128a123c7931e4a06447a4871683fb3c7c7e341ef83de07c417c41c18a92199a0dfc27f04f63a2a0d1ce5f04fa394a0bdc575057208b42bb856f1fa1057685892eb0825053e30285c90af5037620990111ce5027e18192e8813b14442ab404183220374424401f88e614cc262401b8a2a14dc633401788e614642494011802205ec0208d17000a068c66e4011802200d4693801f013a00440bd85d50082001438985090e2213fc27b8505002e21ec2d6801b029e08d404f85cf0af615f480988671fb23fda04fc5050a12001427f84f710f6006c38987110e1e132c5a68c0f0e1a167c7f8857b0d8633ac0c08483175a137c329809e829f004469380170a0a142400284ff09ee21ec00d804102f6007c04e85d505c60bc40a786c509962f4c9a4870c829f004469380170a0a142400284ff09ee21ec00d8041003e027438982e305e233bc2e7869b04d22f4c01884cc8037001425584b7097233bc67c8cb8802f01040bd8011003e027400287130e220b8c27f870f05e214142c280170b3e22542bd82670b4e173c2f084cb10d21e9c0a78b2d17b22f4c0ae818500362f0c3688cb4829f05ec2c28041002202743888713003e005c2cf857b0b4e17844338fd9112a173c693814f2076350c1208ca8829f06fc6a8401782f60104008801f0baa1c4c38880170b3615ec2e7870c802f01040bd85850022349c04e85d5002e35d42d6901310ce3f64386838319a23fdc2558cf8802f001417882e3008209a40bd85850022349c04e814f04ba091c2d6901310d2219c3d38fd9002e0e0c0e0907918f90706121803119a9053e00282f105c60104134817b013a175438686c5029e2eac5ba414f8e1e02745ec861d17ae1cfc3a08bd5179214dc191884522d1007e693809d002205ec020814f040a346c68b81a32056009c00f85b71a3d007e2c2871118ae31a42c79013046a21a47be87a7003e34542da84830d8616643128c64829f00d4008409d82f60044693839f029d00460bd85d50082001417a82f705c60bc4878828303820a1c3d882990b8a00441d78c4b18be31a41d58c550b3e225404e908d04ce311c6328c4503fa177a1d7c00505ea142417b82e309fe13dc1788505076e0ebc6748d9b1aba167c44a809d211a099c6558d9503fa31cc2efc24103c22c522e2cd49076e314a14ccc4d076e341a008c00505e20b8c35482690baa070487882eb0022312c62f8243073e315c0198299189209ec5944011800a43c41db83a319d235bc00890df0f4a00cc3349063199916a67ab8cac86df14649794287808205ec87885d5000a40e4141c02506de0104002817b0baa06f4878828705c60bac38782f105321cfc1418b3516a616a45a78b3f0d8a1be4990830304d222f459683818ed20a9c8534283850e01040bd836f0e7e00142ea81bd219a010417582f1053200140bd85d5037a43c4171870f1a06171436286f904d20e042ef828316662cac59883290a2a2b6c1d8935c8bbf001466f827b19710e0600282f105c609a41c08b288b8b4ed42ea800505c613fc1788505099e1c3444a82670b8a4ee45948b3b167213646748d49048232aa2e2cd9f0762363a1b7c741050f05ec2ea8041000a0b8c17890f1037a0094143836f0b521be4134838116590dbe17582f1004a0a6400285d5037a43c427f85050b8a)) (q (ReplayFast.packedGroup 6 0x488a031c7890a06018a609c2fd263d302e37090dc97df0cb4797457d8afa3e925e8c61d17a12f6629a8bd788823f025eac4410c96026c27292d297a7207c7834bd1888214547934bc9855a334a5e3c06f2186335a5e1c61b08352ee63128bad8a3a0e0a5d5c30d22e618948904b7588863f025adc61d1e4d2636196851513192d4e226931e96a314e42db4b4f8a2a0d425a6c45727152d2e28a91251a152d2626b8fca8777176401d83ba852b4144308880c85230a5414882f8912b0efc44a4b3f81921d223a8c0510ea12cf62d190e2911b21d444642318dba08c414e49cd848a273259cc30d25aa1c6259bc3230a6e4a5a59ac5350a662d6a599d0b50825061e0c38e7296630c047e54b2f86063e62596c46326f10a3617e828c96370ae458d478188861e023c4c5290f11007e26b801e83df00140f74b2b820a365a33fc67f258906ce19f81b296530cc465148a78572229a3f7c62d2101078618287ee83b707840ed4a99861e48f20a8c15115312c9e4198c7e822f040c08b4b23866e3f42146c2a705192c861838f3c963f0c5c6054b1b866e3d42177c2ef25dd2c6617e91bc962f0c347c84b15861a487257bc2b924952b562c890a884af001412b4ad1a2c2275a567c45308ae2d42566c7e70fd52b260e8923289cb0c7c27284e7085e443441482cd20692b1e593855683fb07f44264abb80fa4902556c33f05f12a9e18c8c84926324c48e24a958a3e41fa547c5351f811cae18083210a722d2c1a680af0e552a2e29b91aa951314dc6c44a8586024db2540c2a5069d29fe17e8d5a8f03024c3c047ab860e1eaa4c6c457271d262e28a83828adb1abc356856c93070c3c4bcc2ab069525de26c8c7690d31aa44344973a5aa3d124b2c2690966099a4a0c769195d24c63f58f1f1e321e5243bc8770ca924ae1538927860641ec38b48f78a2a4942454cdbd06951e565878795230d229629a8556910b10cc063487b8a2a155a434c0d12381219629b8724908b0c5c9af483d8a2a0f1a3dac31f1f951ec66c28cae8f5f14e40dfc30d2731068e3d781bf034639520dfc289037e3a023d7ce9d037e397a3d3c30d0c3a114440647a58ca6026c454478988ba44123c3c7250ce215623a5c0a504351bae7368dd5032e3a022ccc7d51e1622922b4c2a7069d141e15f85fb0e19140628085071c960ea47234507872e0e7472445019b8e37141c88dc887eb148444943c98a9a4aa2174c5390a8a150c61941f3886e44aa0d9c65b0e6106360c68979088225ca0c6c45308a210ec4c240c388d611b41e48416807f0ccc188834503a200fc0c681050a0e0bbc28082e104ce09ac0af8d550e0a49dc2c686f90f1234ec0d9814300fa02ec061821b006213540f982e923e632fa174c9d5086a275a0f9cd831a8a35a462c8cc9074615a20d9c18d0666074418882ef228600fc135826702be1c1493b858d1aaa1be469d878905d21cdc37c8643020614041778507020a0c440d981f315aa2cf45b5902d193a1e72174c5010a0e132a0f9c6f90a02141c08281f3159a1b442658ad083e7190c2808507239e461c07488bb09aa1e840f99207127a16cc59b41f3928216cc5ad41b3952a29fc54491cf250a03a426a8a8e831b0ba419981d106222b2c7a0818d00b206cc0f98f1102ca450c321867d1b1a0fd403e807f0ac61664375874b158e24ac5428aa719c62aea3a5c6eb0a2a30346358a808dd7145c37585370f1e15641658bb88dd7145c3b085590a724cf41a88b048b330ccc0e88643014e086c018812f0a62166428b85e58ec215622ccc515133230344d545638ac6115c22089188ac724842218a6687eb0ccc18881d103e63c440b28acb228636340d983f5080f154c20390f714b9101e220844b14a90fd60e882e91e82063419981f31e220fd418881651596450c6c6867d0c8606cc203813d0a2a158c2cc89c5042629f22ccc599138e297c1878539273116663c78c6b065226d22b1c9a91356263c67389a0880f07441748f41031a0ccc0f98f1107ea0c440b28acb2286363433e86430366016404181070aa611ac20389c514fa13e619785150f1d101e1a28407137a29a428a8c6a880f101c7ba8a3519c6248a203c407120e145467344079e663ac430d89ba87eb04dc0998082841308848f2821a83671e1c0c6833305d23cfc7a081d103e63c4444281652286190c33e81b327221d0c37f84f9027a04dc03e80bf0176030c10d858d00620f4c268835f041230ec6118c33158a186c1ef843707e908268f991cf138506ce0e8818d066606cc20384f9017e030c10444f9803a247a203c1d10666159493b82098b1a0f620d9c1d103e63c440b2818d05d20ccc8a1867d1e7e22143c38f4103663e6c0d6807f0e8600744c58965131a260c4939017270a22d20d9c1d103e63c440b2818d05d20ccc8a1867d1e7e0c4444287871596082427c821b080e009c01a8137036513e605d802f004606ca203c3330622074456582e91e7e06343c381f3110a3c440b291430cfa082410d8027006a06cc09e81ff18262bdc1098aac836700744c581b30e96179423685d9233d08260e883330286050409d85630aca082410d8ff10aba020a104c04f043208220f9c18d066607441888acb05d200fc0f9826d0b3213e403f840d080e18b48a191eb24ee16348f2867d0b7e4e5c1ea86f10efe) (q (ReplayFast.packedGroup 6 0x1c6434a85b10b0e185c42d4afb86062d42395c72b1ac92b867ae884e95bb08b464e48cb856a232a14ac2950e6e29da14ac91d052a2c243a08c391e6630aa14acce9028e247460b8add03a20ccc14a9295109a31d214ac1d10a6e2c2c63a8457109e3c9414a8309162e2b8214acff3052a2bea56ec51515ba31d44268f1f22ba16cc5da4cf594124a0453a4c758a2a14dc5a7855908ae30b256ecadd192a2c2a60bcce9028e247463a81d106662b244e09295109a311c5a78c1699df31345314ce994e61d0429b891d13e62d3453a4c75923a27045049283109a2d3c5314b2998ea00c45944cc99e32493a65cc5430c96026c7e38f2d03e507a6950861f00de335c169909d03d1259618a815f045a259263fc3231e1a355a639c32305fe315678687d491b7145446d4beb8a2a006c3c48fb08f0f1e1c7d24a95863e3f02481c0310de123f621a8653263123ce187931e91df1104323931891cf11049c548e3812a233e3c98f25119d237e195844101364e2246dd1731eee2b6246bd25d2561233e16a830f0a4206440868ff3019200548654285865e040478f8f19050a1f82465c311045a32741ae48c78d521c3214dc22d056e0a6a461c553211113be16a8545065e0bf41a687eb1e321c9439185b11e3e2c3c41e898b0f0e2d1c35686af09dd226e16a8307069a1fb43c98521078e0e0c42481910c020144904856c912f1e1c98544ef8846226a262c51f065e2a545f5931286bb1e7445a8cad16da1b140748c7486b70c0c7dc4359898a330a16ac8c709de0d64465889711860b5444b851701fe0d741ad8c7f2149232e46588ce91a71e4442688a31092499c2ac48cf85aa0c3c44b851701fe0d741ad88e70a66429440a8cb909b21e4442688a301a2235c424855900b210cc933914111b5232e277835985aa225c28b86e121ba1ccc32188ef06b2237a461c533120513be46188970a720b5428b80ff06ba0d6c469830f09de204c62a8799115a213c79b8853119e232c47e48d385aa03fc1ad835d112e145c29c8813115a238c8b588d291c7225c29c80d11971234e16a830f05aa03fc1ad835d112e145c29c8813115a44d416a88970a2e14e41ad835d01fe13bc3cc810d00b24c9c62a884f0ab210cc40988ad1f56482c16a88970a2e14e41ad835d01fe13bc3cc810d18aa213c2ac83f311b5233e16a80ff06b60d7444b85170a7213bc3b492e8918f231c47948cb9992231e44b82d5118e234c28b80ff0e8223bc63988de918f234c674879905aa225c28b835d06b603fc29b90a505960cbc19683291186231c46782bd19de238c63f851b01f21ba44654cef85aa225c28b8ce90f32043402c810b01a214dc1ae835b2372213c2ac843301fe204c4568f370e32499c3548611229a236a676c6bf1a5d234e469889705aa0d741ad91b90fda0c048b74ceb8d7e217a674c2d5112e145c07f835d06b614dc2774ce38dca1b6c2bd4cdf856a00fa65cc2d501fe0d741ad8cb899bb1bcc0d94cd9863e48fa66ac31900f2046216ac2d5112d33462a788c181ee04ba16ac2d511810d66220835898ff31fc4714ccd86d2117c27a841099931cdc4794c7f89ae239a59cc61d16710b5663f82d484970c0c28a824b11ed0d66783882306b122fe1818fc085ab332447988c3026604c446988bf11be0c0c28a835d06b614d41a8884d102a0b546ad8ccc999314541ae835b020214e440a87eb013e3322666c73311dd332629c851502020d6c1ae8815109a332445f8b4f11bd332609e88d2998f17dc4214c7f8a6e14541ae835b198e332445f8131027a230c469810118fd332622188de998f14dc28a835d06b615644268857102a1da408088c302664c2c4694cc381ee4a1a561c31d158d23ae1a086f31585225e44b88ea920714d4481435986b20d6c29a8428998311042aa4cbfa30e108c5874cbd87ce15ea65cc1910a423e22434cf250f2606444348f36996b151c8144cb3864243f2465d0c1119532ae25d8cac992f004428648a98a4222a263cc38d0ade0dca639c35d06b6150464b489798f21cfc44b8c7299531e4c901489791de0c0c78788de89db08b4276449186d2225c354902509ea18442488fc8994b01648a048a986460c0c14388691151328e35487190c224092639c8d3027631cc4614c9b8606471264cc61b0705325e88a9138991f186c9054c858fd64c2a639c73f11de1d0c469873511e615140808c850a42230409f8c73117d32161ae835b18ff13bc63ec769261531e639a88f298e73ccc46f4c6d8f3a3f1a634c54f2261094e049831f088614d42728fc106a20b348bc884c83db435406f831704a607b41334c67820e3dd216cc32303920bfc16c4c65989a139c6374c5f988e1eae7bd87aa84170c940b9820a98af057c79c4c5586b60d744084c53866e465a60cc30f1019225e29492011e6e03444568e31112d2b562fb845d07b5218e2f6815f1e222b5443181d3183108761988c99233205f417686c51f5e0872628c2d303be358a626c32d0886312e329878e989318cc7b84c478a261f6a58bc355007d1f1e17f931e8db3072436c87c7162d31161558a368f0f1fcc40f87eb1e320c8c29b85150f0e262a621c0a5043d3106368880a975b186c5d64899907e226261fd139088a3d6261dc45723591626353858909e6140c20a90f4986707bc0b547898c22) (ReplayFast.packedGroup 6 0x46618c82731b1204640888553029614542a78847020e08ec09782e51b16057c0b2850b06360e1c26886c51796357218dc5530296153c423823b24c204bc18d82e70a2a48ac97d804f006e0e2c2bd8d9517961e3c3628643234e183a6cac5531aba052a6c5c26f0e0e099a60dc4570886113460d468f86ee165488f411986321a3c08c84f30aa6052c6c4854f099a00bc6ca4bcb9b162f2a6cac54f0632046427984cf0d8a1454083812f06362f2c6ae4d7b8df21c04135468f8aa6052c2a78d8904e648ac347812d005e134426686e50a0a040c3808d7b05da364e91291329af70c6408181f51ac7001493f4d5d82362e8e5d18f748d1f09cc6c485530296153c09782e70632363c6b183770e8e07d40af868f1af63572347c68f03f52f2e29b89751795363e173816503e9362e1918b989b13154c07b814a97330cb45cc4d63a4c609ce6b18d6d04e5361e51a82a71445358e6b182729b0b342c5384d7d8bd617cc2bd4d5d809e06a260ec443089a30725d1c54f108e357411d802f20d5211e19e884684e709cc6be8ba31b0314d45344d7d8aa6052c295847b0a9e0c643a38d7d01ee4a1c63486f90946044401790b3025d35f62a792b501ee40a26bdc38707a235de37f84d09aeb1fcc40f8d6f86a229a26b4c12f05ce48cc3a342739ad209cc6b6c0e723c133a6674846c9ad733a43a34d6984e6358e08185530296153c296847b182a357e07b8d59a50e31a42e68b52982b46ec3f74b5388f61ad467188f986da4d82139c5150aa6052c07b85530296153c47c812f067a0c6c139847b0a6e133c36287231176207c6238d6291f3154c0a58273005e31a2139c51504e51f6e23f84ce84e7154c0a580f7095609cc2a9814b067a153c6ac812e84e72f2c42b8769109e3c944268f190a6e1f6c60a832326422d4c39285b104e60c0c38c88f71f4a161c300869511f220c26acc553014e052a5e5cc4706a229523edc7db179622346858bf296a72d4c6ac4ba588fe1a9a5d1c51514be288c538844d1abd2e5678c8cad1e3e3c0c47b92b919361a542c38b6300111f6e28a8b95174a1f6c5d14d65889a29526aecba10a2a29a429a8443117d35666ae8a1698fb0c0c98f4baf98fa215a5a9c515175e2d4c6ac8a28982b14546b24baf96a62ebc4468c149acb2d4c6b1ca55189a280a5a9c2fd16a5357e40385589abb0c0c5a947db9a163ddc3ed4d59854e1ac44934d5188822d2a6a7c02909a1352e2238fba9a93196c81b4bcd870e0f4a5e5cbcb172a2d445e64d478ca63cac3ea4d4588b60da41e9443990b2219a138c0910a8616cc323843883c70c046b140f38f860bf418f81c903c64ac2005c0f304e2002a0c1c2b7045a060a6a1c2fd18fd0e0617e83809a8315e41194d3d86063f348e24d3b8c2234e691092b89283213c42b8fcd128134d69228f7b188d34c6183810c9a4f18449174d259eae458268fc81f06a1208629c88209a2f1ef441747578eae20ba68acc8d2109239628a85591eee45ca43ac7931e2d208629a8afe839f073c40b476b8a721dac1d74739923a0a54410873514ee1ce44e08c851e3e16cc531473986461ce44f987cd0fda1e4c68a47398e72076409a89a50a420c8c472930b07060f1c3f585871e3221d45314d159fd6345239ccd1713820c844728d1f175a29d439c8a771a4715141908bad0a3a0c0c1c183c7069a188430a87eb1e3e3c642d99169230e16c434a88789a3f345c4e08d1b8afa298a68bc135134a421c39f8a749a2b04d44d248758a8244e439291690c9a194482f869510e921e632a8879102d1c463888fac9a27057c78848318dae20c440c4b3f8c4e21d643a881685ab0b5459f475185aa1d422b6c2d50ad9010616a804099eb0b54904415185aa0542005c2d500151d6e16a875a8e930b543a4400985aa002240bc2d5102d20be16a882e90030b54400481985aa206242cc2d510b11d5e16a87568e9b0b543a64821852a247451f8cf51042344c0a087390276269453b89c114c616cc3ce879310923fac02c8c4913e5344e53a8141134a344c6ce89f29a2705044d2813b1382084c6894821947e0a5448e8a59104205044d2830f0e7229dc09d89c1065e3452410ca59147e0a5448e8a750c3605044d280670a3a298c84d939b104133d651f82950e8a33d268ad04514c533d648e8295147e04ec4e08cf51a271cf453b4d0787ba1052677c33d020a0c540e88cee852b0a545394ad586d22b5267ec6331761078679292b903c23f6a651c303063e0d1c3f6935b0c3a072467e81e189d2078214ac295123a328c28a8a3f0606341c53a8a6308861ccc98f8a769a0f0c0c22b8d071412298c29a88e7273220344f98a591a1f18448204d0784a6298a681ca4d19f3136c5354cf783a20c6419e810519df20cc5658d8d0ced075e11682b903ad33a603f924084a7192c1294ca3852a053263ac84f10ae3f349364c658bf23ea214ac29514e5305e114912c96a3440441387d48ec314d4531429596a20a543b0891c97a30c345e84761982e298c8d78b4f0ec227ca5a8c73716a130e61ee8059254930ae5a78093109a1f241074b51923a28245a88a76982f04cc4d24b518a2a33ba585c309273122362218c64852b0a540a546b3a0be22343594b0999461c5a42dc2d5061a0cbc28a85590f1e21344278f1f1e323c942d98cad268e)))) (q (q (ReplayFast.packedGroup 6 0x9c42a98dc719bb1d0439b8da70dfe17d42f68cdd08ff11fc0a3812720312e8e6cf81468107045c3a08271062636ac2fa8ba3036e020c88481f89b8f045c2a982711b4336840a34dc582be47c47a54dbd828e049c9434ba38aa6045c138874108de36ac6de86ff1746051a6dec083035136ae08b855304e2051c6d080231b4f0b1c6d2c02d0385368e266906b0a09368619a8cd09b3f0cd42a7812f058e363e01881c284e3045c3a082709a83023c04989bc89f3281c26d8a0087f70ccc18990050de20fec2bc8f611e8e3fc21fdcd41200909c608b87370aa613e458b922b0586199c138813300fe47843f780a907f64894671857b162611b458281a896270e2c6be933b09a12c161c5802509a109c62a9846b09f2045c58b87370cce04cc13846a383f616740fa44f98206045c39b831309f201fc8f0835306aa1a8c0e88f7103ea07bc572863b0af24e52351c11706aa1a8c07d84a9160700d483546a389f2045c39b86670fde04cc054835323c201fc08183130aa6039c4bf8cc309fa4a9431a86a3035211b42018d2f070e1c141eb4afd8e220c6a27cc1171606363c39b835509f22b960c480fb095113e660d863b0c862b9427c853915cf29f45118b0b14bd2b96572851505952b9657e8b1315ca2c1429a8b0a8d4b14dc4e345058a0a1a9417c42cb8a6e1e3c60682cb14664e645734b03822e363c39b855308d6199c138c0a904e2306c6cf8b031c6e3acc3248b049b3f023c7144b03960622345894d9b88fe1a94913857a84e3283450789b1140a09c450146a3804a00a42688ce30d46489a6a7c0251a9d366664989e09b2f00d46cac6ff24bd363e09981169b170edc1d58de497330de45cc4d8994763ccc4db4d4b861e352a6b5cf7b248935a604d892e9abb112c6494d4b916a4dfc45d41fd83fa3c1a674c303025131961628c6499bb15ec4c0c6670fdd17364c08435130d17062e685c107b123e636088f8998711ec265803320512bbe191831d15dd31a618e89fc98af0c8c18f8bba9513115c5444bcb9e163e925ccc53507be10d42154b538fda2f8a556cd2f09661cb2547c47b237d26262a68cdc92ff1b945a9497b86062a3a4bac84f10ae1da469e495d92ba26249458928822f045c96d496d86022a52331c663123525a64b48441086a25fa4b4c985089625ea499c5390a6a24ca4b0c70f03a22ab24afc24f0e19256e1e486e10a9a11ec49ac033099524be29c92d0852738546fd80ad1c71045e2a9814b022e1b8407b829309a11d6637092388c1f115c2298fe48a5737e46f28dfb0eb23722149c02f0eb909ce6f98df70cde37d20fbc02d0c1d04662118558822f04644918553022e052a094c323109a487c42b411784e6046408b847b03ed045e09481190a2a24bc149811706060c8c29b9307158e14ac4b082f712b114ae153890e8527154c0a58119125e14dc139851512d2045c4b384470ab2213c7928c6908f614ac4ad83090e2e1aa425187190c220c648df81111ea60a4a497c11912461ecc08b9263023213b44978515260e320c42b8769109e3c94191830324a24ae41a586a90c222154674492f8a6e045c13992630232154c4b6896712d2352c4268f19125d13b615c84ec925f25ac3ea874719ee253a0e7c20700aa073a361c9351a1624ba08bc1191246154c0a5811708f6046413981f7a37e07dc3628cc2852725a44b58b99129e10d462541f78a6e14540fb93211176207c096855883ef14dc4b4895f12d60ca44ba8ad8822f04642a98923022e052a096d0b9122d045e08b81299ad208ea08bcbcb0232244c28a8553025a045c3a385f7108610cc09483230a6e1fac3f68f191e4a1c943c492b88253210c21985530e8e0c8c29b854f060614541a582a50e1a1aa492888a31e321c9432186930c621b0c07b87da822f2f2c08c8913064614dc13985150aa61b1439188b511763c9440f92b90ab2184421987470dfe1a4c5b486e5022e0a4c0948c56822f1a4c5b4854f063204bc17381fb03ee045c87a84c707a104b65d18bcb0232244c19185370a2a154c36286e50e4622d445d8f25103e4ae42ac861108661d1c37f869316d204b43518c578632040c17c922703a219aa5e5c1191226357411d8c57179535766ae8d698dd22e8a6aec11912262e8c62bc3230a6e0c0c3628723117a1da438086ff0696315c674c91105562422634c96d1a16256a5e5c0f724712e8e093802f09a11ede1768fb28c1f08b415142738aa609cc0a5431b8c6a49ca139c2730aa603dc2a78d6884e700bc2a98273024e052a139c2730aa6052c8f08c6901cd09ce01785530296049c096860f0aa635aa08cc5530296153c08c807f04e603dc7fd852d063248ac18d812f1b1e1edc1c3838b06ea15ec316841787ce105a3dbc11904e601fc18d85530296153c07b812f05ce0c644238d8f04763fec29681f502be1edc26884cd24c2338c28180370c5a10541e584168f6f013c87d80372316135491786330e8d0c6e0178553029609cc08c812d01ee0c6c307d1e10632040c0b28251244e338c268431b8aa6052c1398119025a48ac2a780f709a2133437285030a0a183c18d83190206489c8998d7d0d7a47da307d1e100fe14b4081855319d2104620887b708290c6e8f0807f07f504666c48553029614542a788470236041c08c802f09a241ac3628bcb1745) (q (ReplayFast.packedGroup 6 0x29744fb85c513510f0e47291730c4a13ac40e42cb947223944f440cd819a280c06683c3063e295428a897a819b033416589e305222812165c0cd07860c7c16589ef06b718944c542cb8a2614d456c8117996e215a066c3c3022e0b2c255835b0a2626544628a05141e03fc29a83df26324c9456c864d0ca2213442788150f263c9434c8f0525724944066862109120fea295c31504a10d6e289852b063e144c4bd42cb86b61ccc60582cb14cd0d6e289853515b2213c792873306b61b0e4ca8c8f14190d6e289896d06b518ee15282508ba70c7c3e6452b934223cc534450594ce324c534447f941a34b450743fb8fca20ba1e1ca39078628ec29a88e513d2045e0988116878728ec29a8a390a2627fc4cd830f2732290c3998a45065a312a1adc733181626a4165c64306b50b1e28a8c7c855f1f1c53442918a6a239210cd22b055d07be38084d08153045c3a0811701522c5c08b80a903de0af457241ef822e1cdc054855304320a4419981d1062647b40a391e100fe414431d81f50af24e540f742918432045c39b80a9010624cc28a89690ab2213419981d10c76190c16589228433153c082821908f6045c05482910a523054460897f099d0a4608b808302664d6439b89691242244414889190c8e303210cc11701522c5c08b80a90666074404187370a2a248c48c8219058e3c1c49042198106045c48c8737124602a4199855307860af407c82310dd204cc37a821912ba198c07284410c8e393c235831b1b7a3dc21e1c54f020a045c054833303a20c4c28288c1005600bc26642c7909a213c94a8f250d8509c642782519e4a0942054c1170e8202a2128d13510e906362898d5c815302a42e9818d022e0d5404180a90e6e0f0c1288553058e008c6d0818d04a2045c39b8667010604cc2958e1904e225fc58242c78aa63a1c3828d2f08d625a416343c3928a24ec4a38515127e324a128c0a90aa609440a383c3006a4afc93043c3831a154c12881470a9e045c1aa83c3004603dc6cf43c3810602a408b87371212199c2a98e8707f60b1c23583c30fde4adc6be43fb810602a408b873712123a1c33389690fde35f4915866301ca0fea0c6c11706aa020c05489090aa6013c0c6846d0ba60b1a128c55323da045c1a98355010602a439b89090cce0c4c099852b1c32478403f847f125a09442e9c03524c203ec83542518efe039c0028251070e48ac91285d3226524b637f8d7d12e248ac8da447f8a2a25544999307031a156c23f884d1e3e3c647e389851aae261a425c649109514ae4c08e1888ff24dc4968c93127102a6054802308fd02a608b847f1bf2154c0548cdc88ff11fc013847f1b2e385423f8df9022e316c0b080350cce1fbc671925e88ff045c23f82bb12ae070c37f80fb053d11fe6cc8df9022e154c23f852b0bda154c08b8df91b3211fc29587370cce00a42e9452b862638a40db87050dfe14ac5d24e298e6e199c3f781bd02be36848f080e712fe1ad4386447f9b32070c2f681171b32070c0dd81610dfe057c041847f1c43241c486892111be24624abc6e9004a0a7a4aac955125a254c67389568ba71b942e94e1992d214544998559109a3c7c483892322062c3a70ac737022d384e65c89189bf3045c04187370a2a25a44908923192624326fbcb6921d10b2e94a82ca9beb38ac0588ddc9b9314d48954dc79c3a38b40cc8e2087fb074c1fe4dbd8a56029c0a346f583161bd26d3cf331491369618d905091830ccc4604219847603e410c829e9b4706243784d9b8c8e2812341c70f0d053566278903298c73a1c626c03507b12e8e87a933296b3114c5244b0383f61a4c0e993a095cf48bc9b046f58dea0a7a567c15f1aa63d2a054c133015124d644689bc8d1f26c40488a048a5701fc6d044cf8056133a23fc313020a153c19a8d9b126a133a1fdcdc31c7e066c71e42c7a5fe3a4a138cd2f0fde1ad2119ca6f14424a2c4d4408384e2154c0a38083014e08ca148cd8115cd08ce082811701060ccc58b87410e6e0c4c80286f10476172c2bc82330cc1020e6e380231b8e045c3a087370cce09c404185150522154c1fd87ef06aa0b1c29586ff08fe35f2295c02d1d0d0fee6e38271022e020c28a8291071e1d0439b855308d6306c1aa83fb0e0a1bfc0168dbd0d1e038c1638e9325fa14aa1fdc1170e6e0f6401a83fa92e31c142f58ba487f73a1c163c9cb13c231344eb4291822e020c148804b058e17ec6d242918106045c1388553009617ec5d14083822e020c1998b17002209c418985531b462c5c0e887410e6e0c4c37891ed1b3e0a441fd460f8f3a3c7c3c98f25109a4df2041c1170e82154c2368083009e371c08b874104e2154c6cc8971159e183c5814acf824e051a4b8c9710106371c08b8741159e09c408b87370aa6051c09386670fde35649a78eac92e3020c0278dc7022e1d0413887370aa611bc4b88d99028e049c5ac8b0398c62c0c9304c639d0e318c37f859721b213426ccc355022d2dc691784ca96b314545ac8d9913952d665498b591a6a2dc2041c11704e20c4c2a98083162e0ccc6d18da6846708cc7a34da383a247b40a3854f024e00bc6d14dab866607441898f710d460fc431b4da782fe1bc2041c0830046369a5d2c1f903ea0c6c1768ba49b4f020c08b82710aa600946cfc14706a64932041c083022e) (ReplayFast.packedGroup 6 0x271c29b85130ab2239442789af027a0c4c7ae898e8c3f10d44de40718c3e154c0a5873700e1187e30f881d080e251428985390ab2213c79282cb12da31f24a2c0cd00e2187c40e8553206e197431b8148903b101c29c881d0a2615644278f25172920760668407027a2c5c28985390ab2213c1898f5d13522c2c4cb461f819a3524038c5530c3e052c30f80710a72144c40e8a4514fa33844278f2512d92076038840700e220744268f1910ae1da4197861f128a391c8b08e5b1e3245844f74e5b8f9a28ea725c2a50fce279a723c8570ed20cbc4fb87cd148534f64fb8cd713512516038861f103a213478f8b0f0116033478c91870c863e3416d8db3195a213c79285130956251403c8f530c2232dc8b08e8a996f4ae4521461f80e214e42898cb70152306c2ac8d3d109e29f449189f91036187c0348e5a9a7b01c465b80a9019a14e428985530ab22134427846b1e4a3c6431e8c7d22c2186c72583551d9e2d8c5154cb78a7232dc53e8ce1109e3c9409e8c8f135532de203881d109a03344278f2506664a540e88539172b31f409e895791ca32da40ec5390a26101c2ac40718e821ecc3a080cd00e2291440e843514d1207629c85130ab22394427885713f23c943b492b91936184415287f5135634f499b8a2280e301c421a8b9513de45cc18688a3103a255c9108a2a972b0334038851321261fd430892b51c92228c95c881c92af03340388435065e1f9c152881d1f2a27ba038c32f019a14e428984ab0ab21e3c426884f10ae3c943b48e4700e22e5416540718956144c29c8559065e1e3c991892f109a3c7c5b68945020e215c3b4884f1e4a206c0ec87f50c222e5405588d1144a03ac0388a3a928b213478f8b6d109e3c943c985b10a26255c4cd88d1144a03ac4a24e8b865e14e42ac884d10ae1da44278f250f1e2e5451d4e478a7236cc3f382cb0606391a741cc351099396e84d8a689ca711344724e4f8cb2410a725c3550fcd392678c8f1f16da358c3ca4e47854a15aa71ec3371fe918de18c80791ea618dc71cc31903a201e43514aa783a22a9a71bc33702060c640e880791ea61a8c388916d1b1a48b2038c513012e34dc8a480190e9201c2718c2bf02fa01349294e2d8312322a715c8a322e538a619b81030632074403c87f50e221a8c1044c7b8312087a130cc7b04c22a9a70ccf1f1e3206243ca4e15857243026aac2b91aa937e618e87cc91a70c3c28988d29b93112c7e24da18c962f425a5ca6713420c3c964473b89b62d2a282c535170903362828a030a2a0332346c4570d1a06d2066c73b01521414066897b14aa245c4f6876b0f02368239dc5051406145439d8505019a372409b89ba9b930cac2038dc89b4326ec099899e8e7714145018da1019a141439d8a5e9b9324bc04d8a549b43033409b85051b4136f6329843b0f1d368649d89ba9b3f113409646c3886a2812282c6c3080e367c28283c380d2144c1e145059b3e14146d080cc9b3f367c28280a913c5367e06685050d86367c8c08d9f0152144c3b58dbd026626ba6dec993210e27da6cfcd9f1b4317744728539120e04cc4824d9f8152242a6b4d17313dd1b0e3a080cc8a0b033428286c31ad136666cd8a0c8d8703342828741027a144c29c8559109e3c943614d69826e26c2282c0cd0e6e144c3a085051ad2324c9b445058a26046c29c8559109a3c7c2828c329ad304dc4e34d63806a4c126aed173135d337678c8ccd8faa26f265bcc8f132531f68b989f69297111c4a54c5b94a6136c5384505865a1e3c329850498ab268466b89ee989727e48d78a68986729a45078fc7138d307629a8ad89837112c226892091fb144c47e4beb8a523332431c2c510c50eee22a83ba8b3b16746194ad98a262b625d9c4351b912e9660d896884c309846b147b7862a1eda27bc4d709ed239e29a88e683db0bb40f64aef86422bba041c0ab01052c16054873895e307444b1417b866e05ea141c30f0505178e19085e2930f0c3c9c04983863a260a4c0c33d0ced25fe18e8a328abf157c52a40cd819a25fa2afc43b148d033606684470abe252e21a8a488abf157c52a894b019a157c2038733130124b628a892c9303280c6868a5e9297157c4a589ba925b0c0c563455f925a252c06684350a2611342198407140a26f4096835b0a720c0c4f785f70e6629a465d92b924a2184435486930c86461c43f88b5054a157c38689a100f20c64581494b929625fe49680cd14aa25fc4ae8a0314be0c0c62a497f8e66101a2e6cc1d0b9925ee52a8443122d257618f83231765254e28b8301158d252e0668435089a24b44ae80a912a60d6c4a5495d819a24b4098895c92e30c0c5f5495d886a28144d0831f0606157c90d4939a2e627a2496c0cd103b28e421a8a3a819b0334255892d1272207428a895c92db186c95c495d941e26c429b93190ab2255e426884f10ae3c943b48b9492ab11fc50249459e6e1a5449fc849241601b402f86150c421d5a49dcd0d14a924e6066892d103a2d1c4dd89c7126f144c47e89bc925b20745a3892c926703243a8492d819a26ec06689b1103a0334399892c86b70c7c1ad492d863e2714460c61b131521d629a89bc80e31ddc038481d93fe033440e482f8a6a14e4578481d947228ec4db85130fcb0cac6b443fb8a2a0fec18f86f5a6b6262c30d89ec87f7))) (q (ReplayFast.packedGroup 6 0x178642a85e11786218630d851d06460e0a2f0ca43124226a4519832319b240fc03385e1141a27dc713936b054e07443088d1314412156454885510c204e44d3486190c204e451848619932323c457876910c2186c71380590bba32bc7d2813913ea1b7c7b58a0a90c3218464cc139148121862b488609153215409c8a7890ab22a442a4bc39226421c4cd48a9978622a45e1851d193228cc51a8a250c360cbc1c14c99993229dc4d58a7d205a1e6c6474c99a50a28fc7198a74978727144db89c7131e186c1918c98915322a45e18a33146a2664512861b065e326628f8382978714741938bc3148a326453e4bc3978638cc51d899b22c23d5c6474bc38a3a290c4d48a67060617742628d0d244227dc02c8a0d245232da454cbc3065e22a4519899914562894508926f22c122a64548a791c662902454c8a91c66284c51d8d25252138ce28e8303244225b2454ca431352288411982a7115138b653c8b6714812f0e52289ab14fa2bbc6c38bc290ab296c52e8a3914be267c51489bb0a42222c18783230a8a4a144f68c7f2442296450192b924a218443548e2d142e42fc42a805913aa0aac83f4e2da5160a9c4548a569bf3145495c437d86fa1d5a6cfc6e321ba1ffc2e5822d020a0cec387937a9a7714dc3c887930f323c6442788af230e45942ac4cc5864614dc7e54add85722b7263dc08b1c51314609e873895170c540828339057208b491392251f3a2a2a5fdc7a111763e8a5f0c8a700621ffa578c44b27190a5e96690d4836715440d9865b014a310c14b875c8cbf0d0432f4ad9868224fe0e880a50cbd11d623a84289033196c67d47e583a24512376c4350fc907de07a80a10eb9059618a833b045a041491381650dda03d40fb875c88eb0df423a893e845708ac40c4a8b81ea3e1a4c4c2bf014e03d4907497b814e2bc233ec1d106720624053821a878707ec1769268859f012406342cb95963632066c5330a6a30ba04ec2b50a5501c6038809d015227b41e182cf14b9027628a809d0786101c03882cb147203344bd899f020604c44dd853906424b4c2ac808b10ae1da43e689ed1c7238a48b18a290cfa15a450b497b8786101c03882cb14720334180938d1376029411d8a29063a3f0429a8a54878703346a4809c86cf3c3c52a409d80e2297c03882cb147225ec03882cb147214544c48071059628e428a83c314520c0c29b80cd1516295c1b3899f026226ec0949221013a156495c8d0b265e10cc3088a17148e48ac2fb86930c86363443f82a5055627540268fec86cf01c45458a5706ce27b406683c314520b2c51c83030a2a0c8c29b80ff130e352c439888b195e4c8439289bb04ee190c7198cce951701c41658a3911b203341008ad9133e04c49318a8a95b301c41658a390a2a0d9c4f680cd078628a4191853710e63c6499087250d8a190c44589bb250e00c4621488b864621cc1819221050a314490548738fd61f321b3c071059628e428a83c314520c0c29b80cd06ce295c439899f02621fd469d89ba90e703340e88071059628e44c3928b1306285c4ea922b22a2344c0c0916c86cf01c41658a39078628a419180cd06ce267c93187f5142e18441538d7086cf01c406681d906ce31544dd436780e20b2c51c851514aa120c33683c314520c0c29b84ab02524884641855924161c5c219843b0c22161c52384df0bee20ec34988731116190c3138b3706cd0f0e03882cb14720f0c4bdc97b058d0f0e0388515059628e41e1898994ba23bc52a43c380e20b2c51c88d9019a08044c489ed0786295c56c899f02621354545ca8b13752e565238e3113a92b6603882cb14720c8c29b89870f990f0e03880cd059628e428a86e9060614dc46c820108f646fc52a89bb0786156421d8a470bee1064545c4ef142d262606680711c6e267c4c48a572516355450b4989819a0cdc038847b237e38b44dd495786460c745f0481d8a2a4d6a26ac2b915c911c60518c7a87872134662885685971d040388a5d059602a44f682cf91ce2952165c741080e04f403882cb13da04dc4dd85390e824e2c52e42cb80e214544cf80cd026e26ec29c87410626101c5708558855f27b448b91ad133d01c67238d9f00e10a466fc891080e301c414880711c8e0f0c48c40719c8e0abc05480710a2627dc4f78f070a6a213c7928957026625b44f442af8e660b3c28982cb08e20bfc15785350f8e2e5451a447185960b3c72380a91216279c4fc8c4710ae1da463889c90bf2210a165ce47015211c440e82ca88e301c472380a908e204cc5fd447193d227bc0998e5a859f391c0388513019a08ec4c4808b15160b3c157853515b221443c187c72116248a167c0f901520cf4289890b13f227bc6238537264a0f7c42686c51f0213542388815059e4c7a545c0710476022c06689891c8e02a45458913148a27a4623806923512a2e03880cd1312391c0548133151614d44728e5b8a6a2b644278793121649144c94e4780e2033462ac33d014a33425fdc2911517144c5348a8b18a92e6618e8bac972b0c747e044d58a9e04bc26a808b173125162388814903b14d429b8bfa843b0aec10e461f809a031a038c0710c3e271440e89b7137a14d418193988c3f187c6a480cc8c3f01c440e89c7136e187c163481d8e6e01c44e38537103a02a44838e53135d207606680710c3e) (q (ReplayFast.packedGroup 6 0x71221bcbfb0af50fde026845f018d0b36052817d12c64b0c62182a383aa3d92084c43d0b4d03ce3c980f30211002e06a800a83e7419415141e385da08bc10441e186060a9c0f091fe839b0c8c79841258a3e078a067ccc91c910066325843707be186c28e81010a860cac0f9910d104a20a416681cb039a206c79288110f461f3c1fb91490e36049410780190b161a5c06781750ead1d3619d92a6807b1d3401e4245861e08a406986ad048a1abc3af828b039a05423cdc79b20592ac61908ab126b505560a981550fc11a3e6a0868e9b57191c6034d9b931e03bc4cc4d89861e0c344c94d618a7a15045314d5386120c3c4cb4d258c4a45cc81788aa9a4714ec8cd4cd98c92301a669ca2b0da2298a65bc9990da226925fdc33702fa0afc7ce929e978f26441568996939f273c1558f96939f273c1568a10978726641558990893312646894b518ca632e43ea436786ce2912215c42b1489091e187824694b704d44d547538afa246236cc9951a1a2682259c15f1e9637142598d528cef0c8c80445858fd63c7c91d8a68810f021c1c6405f94be31cc52a405580be1cfc02f874114b6017c520858516a228c436c873303a229ec02a89c3020a0cf453285410cee287c4198315003a2b2c48f8d8d19f519de02a89c3067a0c0c0e882a710fe190c33b4055860614740ec88e924424ae492886110c2a015450f801d217e247c02c8079098a269a02ac30304020a9c2b489310fd605c478f8285051a2c3c02a86cf0ea615b236ccb511462290452d89f50db22f0c50f801d123e17745fd4bc3a2e63cec2b44bb985fe4d0a5a8c5851482296c02f8b510cfa1ccc53d832313ea2ee450f801d123e04c495089a6977326244ee82ff0e6629ec19182ad02b2334c1a389a70fda04c43e19293123d2d4602f85850e6629ec19b8a4113861b640e88d550606287c94e929513ba1fac15691c48db3270c5208a5b13ea0c845dc45859482296c02f8a0b06062f0c2c28a310db227d43998a7b16a2287c18a801d123e04c466c89a696a332dc2b446d98c4a2f1c4d38a650db204c448f4585948216144fa8b511516287a5a8c73314f6348c48f8b5114c9348e520873314f60c7c09889a724de44722c2c51d0b092f0e4e18a0b0e662f0c53d42d9854e08a416c4cd994ca194c3ea8541197321fc31d88b4996f49943f54bfb8262269a5e1cd0d14c92e66816864917f522a63248d9a8c7b0a9c4cc44bd9a1a299a227c2fd24e110ae4ff83679a1a28ea1a9cd891225090676d8eef075a37ca043c02f010d08ce0348d9b141d079e4cd811f947a036c50940878b9201b601a821e80d3192c3248a6880bf08cc0438a7914b6186c02f863d13ea17748b989a711561f1409e8355123e00740348a1f1c16079c74c81110482391202fc08714b629e4119805f00da247c00e8a1f2522228c08f8a7b02660d4c4e192811416074494a411f8e6e08ca036c05f027a08ca02fc087134e021c1198a7914b6421c48f813713860d9c043823314b629e4843891f026e270c1aa8c8f115a1e5c0c888a31f023c7c30d8e2700da017c02c80ff0a3a23a46d5803f14ca022c50f83df086e150c08f842b01a6205409184bd064e002a1b3ca0b19722992043c23306ce021c52e89ed0c3a050c48b91e91151021e119836717320d9c31e81430282186c04380671c4e15942278904926727e42ee89aa80cf24cc034806713252e664fb85dd028226a2499c90500de242a1b3c14306ce24cc09d89ba9267245c52e873d14be4a045018213115305044cf436782860d9c0a08921135249143c88f1f115204ec4e248a992421cf453e821322ba28321b3c143126622a40a1814117320d9c4ca928112090d9e843836697332e6439e89aa9733421c709890c9153050c4548933868a04ec1b19087120d22a60e883331152084c94a88a32522050458b89969153050c39e8923210e05044d543678a8a186c1878c8f1c4e4b2445188ad00da231478f8f190f2e2db4587916112660642119c23306ce0c0c4548a7914b638b445787691f4a282c5cc8a65086e2f0c48f809f138604c405289a70bba27d48b186431f712f0e71688a31e3e29e4181923b224e270c37190e097332e645184bad819201022c2c31f0b0922a639a82329137040c18c896090c304d44d445e18afa299a1b3c2330e6a2902119c23306ce29ec5228a5f14fa2eb41908135138d0d9e2f08233020e21841b38a4106c6244c7998a3a86cf0d9c2f048618466218409f8a4090c317841198861027e296a2f0c23314ba29e409f89210bc204d44e245e1948623b46b08d22846708cc53d8a4514be26ac53e8c8f210e22bc49187690272027c4e342338bc208cc44d8367178628e21b3c30310c20d9a44dc89b148228e44cd8c8f0bba228c4f488a9193304e44db48a99e3236cc8c489fe91370c8c4308a5b133e14849ad89ed113604e44dd489b8606151463f8a031b661fac04f42338bc229745218a7913520c8c119923f124108ce1198139138908ce4d485dd13ee290c191823314ea226c4548a2091370c8c476926f195a461c366930b0fd63c7c44d8b0e96970ab464d42338a8a26a42ee89f7046635545068d0d169522a618a830315ba486a119c9a9046621a43ce86e916da21560748cb48bc3178452e8a3914be0c0c1b345e18bc2291451a8b9914f9) (ReplayFast.packedGroup 6 0x124c5028535181e1564068829513c6283c5038873090e352c40a841d10c92eee5d08301109a213c3c4c8571e323c943b487888927145c24985570a6a2eea60dc43b2669303e5d083011e0a1e443c987991e321fb44578789869627f41558a0f139637e443285f90f112e4e66b89f287f730bc21d8c0e80bf020c1fd805e8a5f14bc83e43fb8e660fec038851502620c0c5c9899f134a2d044d44b93863e2cc47d288c10fe6207c7838a54966301c418f8a7516622972259c2c522b602fc25943fb87f61ccc5c98515026226a45eccfa50fe62f1640f8f0713412e4e28a8d9f00fa0c7c2598b9117263e94542883d0fe60344354881f1e0e2f14367898714c12f167eb8a6312ee29225c9c31f146629d44ef936b0a6631c41fa8987125a2a143548a6f09b203447eb8a5089670b1425943fb8e662e4c09883fa972704c45c9831f0a2a26a49ad899297270c7c28b8b9117b22f145c94bd98a6614d45c0935b18592f1635f83010a2e0c7c1c18a85069a3f0430880d10fda10cc9938793262a3eaa5d7c45f09212e4e1808517063e0f1c5428fcb091e27c49ad8a6e972302843b0c0f70eb91b3e2998760822f0c7c08b405f81061b3c02f813113550b9e03e82e680bf1b3c18f805f00e2297c53b8b318a6604961808517024a0e0c1f98fc080bf1b3c02f808317220c0428b831f14fa2f6453442e7862a07ec1738b30972301f418a863308c6448c8ab82e716a3028489d80c69663028466846cf80be020c36781311662267c47e89a096631e1c18f89a915bf01f41818537062a448c7da82ed03a62cc4321866b10ca21fc2e385bf116a0a9479288c711ed1b3e29b805f062a0c043678b5115bd1b3e041805f0a6e0c0463f8315063e2e4c3678b90972f14a454c4b9380fa0c0429b831522463ed417681d31662190c5c8ccb910c92cc603e84630c66104c55d90ab0bce1bfc38285890af52b7e038853714aa234c78c93211516334a367c65314cd141628a84d709b2268c584899c80bf020c098808300be264c4d58c731341017e181851700be1b3c2828adf18fe27da56fc505170a23ac5c846cf863e2b7c3678a7c95bf174c3f58f1918e6171664f8a6680bf2b7c02f89ed13de23f44fc405f8b8a017a56fc517063e118c56f850513de27e43ea86531a961e3c4f8843b092227aa56fc517063e174c54287ed01a21e4c989805915be29a429a83c70706261c3548611229a29c256fc5170fda1e4c98980590fd63c6418f8a8501a214dc3ea92f30706261c3548611229a29824acc4af1029253650c888d1445249e29a88eb88822a52282c5370a091b46368932284a70c8c28a8b65058e135c22682528d671b748d04253860614cc1a683c713161fac78c858723221c9436386b28107020c1a2855304a62434487831f0a2a3e949ad88c10fe6242c48b881f160a13dc805891a84a7020c336845704a627ec44b8a0f11d6278c5828d9f18d23f0a475c897141e14549ad8b4d16720c7429982a513fa23ac39c4253863e115c1298fc31609094e12989ef0f5b174c3f68f2503691b3e40e89f8852b1afc56f41178a2e2cc2041c083060614542a981171442248450684ed1f4a0c7c14a8fc30fda1fcc2198c1b08a63c9440f8a5d14a213dc5848a6e822f154c399811713f6243450784ed052a2ebc29b8515188e320c2ac84f7140613642198a0714020bcc2488994822f1b3c48781170aa613b414a82b90e66248c28a8c8309ee4c0c48d85f70d7e1c3436291908d9f0c7c28a8fa50fd61fb43f98f191e4a207c1a88a190e660ce418185150aa60ae4276829509ee3f0c2198453089a1b3c99086c523f11b3e5388a531612297a041c083124228347d287f304fb207c28a835114cd020e399808313fa244451a888d1455020e399808304fa0c741818fbe84fb243428a8351140909de29b831d060614546b890a7124e21fc2c387eb0fe6180478c881f26420d4434a86cf10f1020e18e8083129a0a9415589590f5a20f4354827704f91eb658286d1232109f64e48fa50bf21fac3868f190f5909de152831d0606154c2e981c90fd63c646489321052a1b1413e82770e1a1f846cb8cf092b314544918d751f49253618e83030a2a154c6b890a7124e18443f587f30d523c6440f894d0a6e1c9464885590c860a54582843300e248ac34985ef0bce17e42bd90db05da0b7c3858f42929b14546b7892281071454041895917263e943f9881f06a22f12041ccc90aa625346c389fb121e3e943f58f19192235040418294929b0c0c85387eb0fe63c6440f85151b162c146a0894d06a22e5a6c5cc911445350651189e518e62862664c73314412cce231807d0c662ccc55d4cbd946229ec3688a7297f70c1419581da8fa71b8c05192c28493484c88340b984520c143f680b90fa6092246bc52110e6106c92c907e81731fac3f687e11e4a02e20b4ce7302d203720cfc19f1c3507961b481e51f91227e1908fa50fd61fb478f812311c60482414c321046f14849ad41e587ce104c0898bea83b7072430e81e5046e076c87f48258c22485213cc097119d08e645a8f1911ad07968be823904f207923e7c4131f560db465e45a78e36169a16ec2dd113d1e8e37f90dc8e371c6c6c582408e370e941d883b31bd11a5e6f992e1073e37aa2d3d34d1be1162e1808c7e8a3f3e647e3451da022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52256fc51503fa28ea54ec61d061a33624afc4570ed5006604d8018929b145c195853903d6471c2ab8095109e3c947a288ce90c7237c5fa4859a38e026c51d47a397aa298a3acc79300151b2e56e835c84e30c54138887a8cf70c0c28a84d71c19002619083030a72145443d81eb0036202c7d8884f0252188c79280090d5623da284c5390a2a006c2ab884d109e0a143c981df1091023628a85490a72394c197810109ae11cc00d8adb238e429431186170d8e1b340468d16898b145c1908539109a213c78f879302463c1498980d901aa1d421a1c06f09890b9e0918287975a042a075c5391e3e3c645b18f030246461c83f828701d6108c1a1400b86164d1402e810b002a002a147c9fb05ce017c3a08515141a26c439b828f141d13e64f188e714090b9e02f855305ce05221a1c0150ea10b9e02f89b113fe19ec3658733141e1e8c4ff86cb13620c842a9847f05ce13e42fb834305721ba438686a910790d0e4ff86cb0aa611fc17384f90e66283c4d883210a2a28149c1890d15be0c5c459807b08ba17dc296830302060d0c4fe92211bf223dc30886a9165a10541b583e70a12338c4af46cb8606145470689b08cf7017c4d8867b0d96283c3ac87a380e22824173928505e627f23acc05f0d96283c50689ff0aa611fc503851111de2812365c67b141a26c429c89ff0642154c1818b2f27323c0c50180e908fe0b9c3ac84f88cf726c403489fe88ff24040a5428f99ce2812034c5151961017e02f8069051e04dc4ff428f80d227ec147867b00d21b2c188890d141e283428a853708ae04cc4ca8d9d0ab2278c426884f160a3c6456e847e8d971cdc147467b8e820a3e034805f13fd01a6147813700d2017c509428f80d2017c14787371425175e8d78a18864b0dec76f416f82de06f2147c069129a243a034c06900be0a3c43142d79342264c6d089a8851f04dc098899b0a2e23440558a3b0a6a2e4451f8a9d03b20c3c3998a431b3e1e8c78384410c9628944e8884d109e214460c832502e61f243eb879311061864309820f041a042c086867b01320b5c00a85d7119e0a3c36588592732432254ec137153930ae2ec867a8be317c48fa4c0f8a2a115c60c85590c22213c654922e97f34e644f64bbb82c64b925dac849241601646934ba193e236745374b7993261a344d4486380d21cdc4314b3f8886024c2174aa19cba3a1a4e5cd3d14b9218e034805f13962a743d1cc3102be0b140de87a3208e218a54ec733147627a46d08a42939701a45f0805f144a017c0348733147627440b989131486192c61545c192d62fe45a68b78895b170437b406980be01a4256813713952a266b48a548b8b1f542e249cb8262266a256c06900be12b45228913111a28ea256cf73026612b2494c61d151112b625689258e8226a22aac4d7134512b628a8c9512090d4649481b5124901a61a8853500d2145c02f8137148a194c3ea88b5117222ec3b2881f139601c451c8a3f086a0f7c2aa91b9095a10a24e5c05f00d20d444b48137148a118c18785170faa22d479288bb103e14d4653843b146e2c246a58a3c92d304dc493c5530e8d214e5848a508a1314248e9478195161dce6488a2486a301a402f8335826e28ea160c9e9036a290a105c137148902de7928b0880d3017c4938069016e25a449140b78a2e22341a88d6b14bd01a628b806912460cb432987d5116a22ec3c98f25103e0c3c38b830f0a6a145c429878f123610cc21d8491122901a628b8781012622341a8884d109e1f24034810513f229143198335266e0ad41608df7146a27840e3820a80d3145c1a888511106213c7928793109a3e043e4888d0126110c3c0853513f229f418a830f15ba212438c861900d228d403080b7041e10c433d81730ee525a64b489cb0e82244a4e5cd3513071d0451c49698a2e260c64a89691925260e52e8d351241249e02f892712ab1d0451d49278a2e29a4452c5631926299a259c4d714e1124e26c849114a5020e2c38b3e80bf020c02f89fa86b30db41ac44878a2e0c0449340838926121c02f80830e6614541818131153a249c550449380be121c180851714321ccc29a88eb1441121e243805f010604c44cb448780be121c5118a1711fa2862243c05f090e286451185170ca64c64219843b09222852243ca19144614d43ea8d4b14350a5603e863326122aea02fc05f01060a5424381311329121e0388301140628242998487141e1ccc9cc8a0c890f282429985dd11a6278c78c8a8b08ff32444fe4295810604c402f899500be020c14a847f090e124c17388a510ae1da450284b31b3e283447389e2896730c425944938926229e07a88a6892730c424988a510ae1da450284b393fa28344c188e7139612cc4f148a58a2e155c63b85351769124e4aa845f114a2822243c73308ff121c28b847f140a3c1c506448788c6121c24982e716ca283a249c3010a2e2554249884f0f263c94086805901420ce46fc861122ae1e2607a812e890f0c045d08bbb05ce124c243878910992eee5d0830112aa3efc249495594121244452c4d914010b9e50384d714110a5602f808305ce2e4414a44878a2e213c4528a0488ff121c426429592aa3c140688a05052a14d423f8d4b140d25563c884879e322552173c0830e66121c31982e6890f13b4041805f08c6145c07f8ba11776) (ReplayFast.packedGroup 6 0x323486e4555843615e47b085c921410a66052833d020a074418a8cfb00fa2b2c14c411387e2044a128ca5904a226921add1f1043509c653e844114d1089e1388741044d0b9e2b9856f0ded089e02f828f044e09c439b82c3062214cc17380ab06b60cc4116813d0a2a155424187590656216436585330ab210cc2ab831103fa3384452835d15ba2682452ca5f092626aa2aac515062222942aa86cb94fa1b2c4d44555862225341ae884b15ba15524a6c8f1135612cc4a648a58a6627144e3898f137e352c5db468f8a66297c2598dc913f10d6e299813d0a2a1a3c3ac835b114a13641878929175e1efc46993991e3e26368168a329253294c9428a268eb314544e289c7131e063464989bb0866114424889b88d1f0fcc27b84d7109a0d6c78c89c5176e271a173c737058624a41738331045a1a3c3c8884d09ee1d6467582f301a214540c8890512be26a2173c9290a660b9c78f8515109a158c2ac4929938a241c4c689c6918327142f0c5e1135d2166426884f1e3e441c3c9812120e623c44d580ed00811d66537891b250229c2347cf1f220e444449146778d1e440a31dcc7d14b90fce3ac89be86b70cac299855703d621340778f1914662edc51a42e7a05a0ebc488427190b209c4113828f00be154c4948a9705ce0bcc0a442e7844e0a3c42c89291182017c1388a9700d2136457d83030a2a14cc2a982e7052e0d6c51a8911144e266465d86770bee2ebc95c931310860fcc3df435b862a0c0c942902d01de26ac3ce863b0bc50b9e147822710b224a402f8271152e230428a835b156a4a1446689e705ce266255ac51511e227e417389aa86b714542a9847f0f7e1bb41ad89ee952f1ccc03484d70966254e6868a6092530a3c42c831f04e2089c299805f0aa623044e38929137e2d9426c89b90bee210c2198953135e0a5c4c78491024a26ea4a9c3030a2a174c1ad87ed016e26ea494c4d716c92306399827090b30a3c02f89b70656234413882270a6612ac2a9851510b2135c26c8d4d146e17dc3998a45250a289420c82f30d8a266c391901b1a520c3c947828690b30cac28a88588deb28949428a4484e3089c299828f00be1bd4494831f152e254c46089a90e5609c449084d709b229bc5288baf16612306080831f0a6601a426b851506063e945978b4711821fb4839812108661e4c79285d1050e14144cf4953863e14cc4c78515138a254c1808fa504e22a549cc87ed09b210cc4dd8f25161226e254bc9290aa60a5c4a98a970cf629ba54bcbd500d2135c5304953863e14cc28a89bf06062d22494cadf14851eb64db902d14491bd6113828f00be424c3d6832b0a6612ac2a988bf0cf6207423f90d500b21bd44fb8d2514b91bd628a86f4903b29bc40e89f0917f154c52189e92716115c2258515036a244c51c88ad1202207c6a685568f5b26dc4d787ad138922964d589a9173226623dfca29250a297a16bc51109ae0b5a3acca2d250a29c23a9ca6f19c2295a16bc5330aae07ac42b80ef0ed2289460289e684cb01f467e422784ca1d0411342518bba27ca113c28f00be099416b822714ea27041888c510a2a07f439b8ab7058630bc64f82511169089e02f828f04ca0b5c4e087530a2e1d6418882c314ea145c18581c9065604047a288a3115622b43f087c50f2e089c58a927d02151d665c581fd17011d4e39c813d15822a5c8bd8ab685af09943a987590e820a3c038813d0e6e14543df82d7114a11ec29489291341229629c88a506220b0c45f48a5914a268245fcab5184e30a412888b523110b5e3df851500e222fc23d852905ae24a63d18247116922fe29c82d714c222966a587a28f7f343446f8a7c8f471714534475984ca0a3c3a087370a2a1d644918d0d11491d662b1876a8ea70994147805f0e821d4c39b813d0586271c4e28c9f116a3c940da8311135e09444c747538e6e02a44e389c5135e24a448345e191ce26f2173c3010a720c7c2e988730fda261c78f879305ce3c0a132c5e1051e017c13289c10a261bb453142658bc2099452c460f861e14e48e381eb0aae3dec143427192a60a9413845e180e2099614787a304ca346c51f45098a720c3c28a85570a121d644274485861e183a132c8630bc2099493188bf0f460fac336828f0e6612142be8a60890b1d4c055851515e60cac29c810109b60c0c2be89ef14d2174c98f92f30fd61fcc4c58459090a3c7c40986171056048c02b87be8ea72bec3a94265a4c609945824af38a7246942ab809b10ae1da42e98b65170922fe2f0828f0f461ccc1b347a38bc20a3c02f87a315e63e943f58f1915fe1f543998b0c8f47017c2a987a324c605223d1c7a30bc121d64dc84db137d1e8e02f87a3051d218e02f90928f47424c4db87b304ca1ccc4d785d30fd63c7c78c8ccd1865099603d83171166118c31991231f6a0a540fc81d321a217dc1328ce30e1917862f08a750bc20a3c02f88750f46218a43ac51515e63e943f9881f1e0e2bfa2f0c05f051e21d452185e1138921d6147805f175a01c443a88bf17aa1e1c53448bf97aa0c7c4ad88bf160a01f45308bd50a7230c47d28987134130c629c8101063e14b47d28069168e20f44c587ed086612143088d070bbd22fe28a935b13dd21d643a8441137921d628a831f10ea22fa616d2f90e192eb602f828f15bf2b7c4db4b9188fe)) (q (ReplayFast.packedGroup 6 0x17c4317870d05ce0dd40628ccf0d024d8a062c0a523e206ac10f8681018918be35e86b72142363466745f1846a089c10b82c5007e17e42f8455b9c4e26721fdc2c50bf201342f8421783ae04c401f8463046a089c0528cef067a085c1fd870720920bb416f80e3161a09ba1fdc0e325ce49da10bc55b0e1608d4113803f03ae118c2ad8707026233bc10b8ccf0d260bb416f862f15f5085e11a8227007e190c2ad82a503ae118c0528c55042e021c09887410e660cf4380869f006204bc29883fb0eb2109a3f4c39d1dd10fee2a98a4d07f6353453b830310fd0fee970843b07f62fd467f8ab68d3f08d4113803f03ae118c2ad8707014a315410b8087026233bc19e821b05da0b7c34f90b116711a7e2f480e3149a1d64419455b846a089c01f81d7067a33bc052846302621a7c2ad8ccf04361a04018812f1ab242c4071826c8d3f08d411381d7007e118c05280c718aa085c043805902621af435b8f351b1a1c142f486930c221a7c5c289d28d3f389c555421788c602940988cef067a17dc10b83db07b242c401a8b790435156e17682df1821085e2fb84630d7a1adc6c6821f0d264c041ec41d7807e08d4113833d020a075c2fc82c50ab600445c083170a5a1a7c05387a902fe477c93b8025037a0bb4423816321f6098c13584fd0222085a34fc2c50be305fc0e142638d6e098c34f455b846a089c0eb804b058a05fc92944058aa6353425984d70606073451641d797020c5c11a8227007e33bc0eb85ef0e161a1438292371e85075e11a8227111e1ce401f87410e66154c3f482a50e0e1c042f8840503ae156c6a684b309ae210c48d844314c1156e11a8227111e33bc2ad8087014e229c48a92e1087624622adc3d907b600d48588e8483af08d4113888f0e7200fc22e8759046a089c447803f0866075c39c87410e66156c4ecc84d10ae3c643b4834f05f1101611a8227111e1ce429981d7007e1ccc2a9851513b2155c2028a928be30cf40278025004611740978027043e13ec2f88e891b19101611a8227111e2ad420280a7114f37d4756440588ba101404388a6956b029c70347e9846a089c5c0888f0e7200fc0538b1f0fd22ad46318b84956b11743ac8ab48fd308d4113803f1702075c58f8cef014e223c39c85330e660cf42a9851513b2155c3f48a939526213258fccef014e14b419e804f004a4124013845d025e0bb410f84fd163e1a0420a47e9971606a458f82ed045e08846c692490fd12e2e34482211c0e0bb458f44f389e6452a5c2c75926592e0601f874125b52c3605f815c818b070c0de80c5017e013498446cb85ce3d0c176822f249208822b9c21f043616fc85043f185da0b7c5794299a17609b2089c6bd0d6e1be42b9403f8d9608d4113803f014a2c343ae829902620cf408983f104aa2dcc5bcc2ed05be2ce6071826e914f4c444e946cb846a089c5868ccb007e04c436582c5114e1c142f685f50af608bc071822304d5229e16288a70ef2437464686b70e19229e07192428d9708d4113803f014a2c343ae829902620cf45b982df0d960bb43858c108d9708d4113833d007e0294586875d16e60b7c0988515053204dc3b080330cbe038c5bc86cb054a1c1c012826f2162229a419c8331c85229e4538a3713d62ce45284b7988be01241ec4b4988a22cc621d8a66962b274c6228a26961b154c01f8aff826e1d1a57dc0e302d609ba453d31109b233e242fc99d146e33fc52948339d423aec93a8ebc807f08d41138553007e229c061822d020a0cf40a683111e8e2c6c071885e8ee7279c64889f885f31dcc522403f846a089c01f870f014e197c5958235044e154c01f8737029a223c39c85330cbe1d740198563117e0be4419846d15431d6475642f9846a089c19e8317020a1c3c17c911715420a9438591e30c860854560913f069e42c43f983d703fe207c27b8a4a95431d7418b8031043e190c5608aa10e0a2bce85d8268958327244eb8bd113bd20ce3ae833d062e0414387865f05f23d1c01285fb058a494c7f68215210900fe2a980c3007d1d6626b84d9149500fe01f8553106608d4113814d162e1d642b1846d1d590d6e01381b706b500fe2a9803f018704cc3a3403f906614cc11a82270aa6053458b831105861d6443d884d109e3c6406180a705da0cf401f8a8d82fe086a061c0c3193a2412061cc9d16f100fe0a680c3007d1d6626b89a31742246a061c6ff05860c4419e85550eb2038c82482ed1af500fe0a682c306222c5c19e803f025e15545bf80c30eb2038c82482ed0421030e27e84f10e0a3d0c91b8f670102030c8ab4759a65a0f5c1ec8759080a381a419c235044e029c11a82270e720cf4668469f8d3e4742165c33d020a07444198315059633ea360ce4f062e2a3410d82210cae3fc43608bbe825b04b45608d6495bf075411044c19cc6130476f47a98cb21ea2560c44302592ad63488689265a2a5e013821e95273c643ac4a8d85da2eec85049919322275466b89c8950f0c2c28b810a86a3158c2ad8351109d155601a8555043d25366c48515080e156442787931e4a272c5448ff311ce27b21a8c351128e2de21a8cf250f2621241a84947909e1e4c424465f85da197a3acc93d1922251a37bca93151a239c543403f807e0c4419e81330d973044341c2ed16e50d6623d81050a521a0c1f383588ae7) (q (ReplayFast.packedGroup 6 0x213a061c0c30e16030c380803f010208d411380a507fa1d7462a8033018610dc19e82c50d7e00945b991e3042a04c435c8c8d06da129412d85a50c2207fc23580c700b2156a235c433227e1bdc59a8c18886f0da422f83d087fb25a404043858a52093412d859d216212342534351870a129a066c537019909562ac884d1e320ff43b940c3846a089c01f808118aa04c405286bf067a154c57f875d0cbe030c11191df17763234394918e818708d41138b7305be47c41f8826b253642c4012803101a23a1c28a86f7166a0c3c0858793109e156421984f5253102060408071174a145439c85330ab2213c792825501862a2212ac08103d300fc04290d4810308d411380a70aa608d4113803f01023fbc23681e9058a004406f90d502660c5c29486bf020a249c2a891e30cbe4a8c32e826f0a060954858840e83d304cc14080a703ab197c3a340818aa6053401f8311046a089c1618553111e1ce429981d50e6e14a435f808103d20bb427d84fd13023d847b392a500b2158c28a83510ab2136424f8369128e26720f4c33d014e0204062c683108d020619e810517763d1c31c8081254a477c27e8661108e009406241d58aa600fc1618235044e0cf439b872103aa0bb40f480a713023d840f141e9845e0bb419e80a71302086c7b08ff1010243aa0eac235044e00fc1618311111e1cdc35f8f4315e60b9c386411d80e2296453a8a3f134a07a44f940c38a2a1564427881b0f260abc4e580670c3634da01fc235044e030c08e82cb0e6600fc0ea8ccf0c86196431784370a2a0b142f686c508d604c42cd82628bdb17e43864437846a089c19e811d03aa030c667803f00e2029432186cf05961d043998131155e098c202859b08d610dc237c6c51c2911ae03886cf08de11aa2cdc4f714ae268c2ee89f088df21344278f191e4a1c7c544843514bd11ae2ac884d1e321c7c0c0c18113f110de11a82270186075419e80a516e510168248257011222120eac0c3026200fc11a822700e2030c08e82cb0a2a1b3c3a0873304c6075415282b9080a27642ab42578ab221344278f190f261dcc1fe899083ab00fc061811d046a089c0ea82cb04c6095c16f82ed01c609aa1f7c071046a089c19e83778d961c3212bc235044e0b2c05286bd0d6e18bc12b863f1b1a179c5c6426380e2094208ec235044e030c08e8ad9162e249a10bc027018d071642788510f263c9444189cb036e186c33c41b793da3d144cf41ab82fe494c234411d818600fc03886cf02622532061c235044e0cf408280c3023a06ac0e88d130c562c9a0d5c03f00e208d4113811d0e821ce429980c313121ccc09685150ab2213478c82f90ee61f1c0c0c8e514bd047611a8227067a047493d811d046a089c19e9277023a08d411380a71cba08d411381d5007e030c1628ba500e21b3c0c091f1023a06ac0db821f0cc2171c3864181846a089c0ea86a9163614542ac884d1e32044c01f80710e720fbc3b9411d846a089c08e81d10301047611a8227023a06060538235044e0cf454680c2823b08d4113803f0aa611ac0538235044e030c16280c503aa041419e803f00e204748f88163086e02140d48217122e247448d813300ce135c1a8411d858a031435e86b70af61c4c1318705038903160c085ed0385030e0628235044e030c399803f067a04b408e82b924f611ba08ec0c3023a031411a8227067a0ddc93b40c5807e08d411380c30e821ccc2a980c5057204b4237855599ee0532237c071046a1d0439c866d08de14541fe8290818b08d411380a7018911be5aa89c913c21f1c4e843fd8a66156442b8769109a3c6417c8c710f8e28d208ec03f00e208d411387410e7214cc399866d020a1aa428a8559109a213c78c8f2507de0a4457b811c87df01c439c85330a2a15644278f25268d0a4648589e904a627e2062c03f025a00fc06183ef052201c411a82270e7214cc19e83770442086c3428681006a031487a81871e220d844e440c587aa03121f7c0710e7204b412b4291807e01c411a822701861ce419e843304ae0a441bbc03f00e208d411387410e7214cc399833d020a0bb416f82f503a21c8428a8559109a213c42b8f190f861da43b982f905fe0d347e7862512ad0d8647289d485231a2411042578a6608d411387410e660cf435486bd0d6e14546c685590442213442781d51e323c9458d811d91ee0be2061c03f00e2154c5d28739018611bc55040c3807e08d411385530186029c012846b067a41243ae81d50aaa009c10f85791ec235f41bb83d0818708d411380a701860ae4161803f046a089c19e81050aa611ac10b82210436095c5b985cb0eba04bc0a6866107de13c418b825907fa047210bc0710e7214cc5d281d1010a06a44be8913121623d414840c3807e2e940388553018611bc5508738818b01c402787390eb2229c76c891712360d8448a40c3846a089c0538235044e0cf42a980c5222e49dc17682df03a2084406180e2818b00fc5d28235044e0cf42a9846b018a085c110821b006a166c2f9837707a5166e321855308d62e941ea90f506ee061c2cd8f111581085e0e883f123e2021487a81a907aa24240ebc0351d0d031635e86b7267e031410d803507a503160e881d502d602146be81a9030e242201fc235044e00fc39981d7014a118c10b89890bf20b147278c5507f6) (ReplayFast.packedGroup 6 0xdc2558d49049e135413481df00d229120efc5390aae213c79281ab238e213408084ab1f62077c1818df911ee04a42e8822a83bf27a45128a3b061a0a142a484230e32077c489846300f63812134c9c716ca26da127c5151b1209a429c824f148a0c847e5424f8a2a14e42ab884d1e3e213c0808d89065e093c5b685d113d228f4284899a84d336244e38cc5136d058e03d80a302c5096628a8a4511e226ac190860e849f145429c8557109a3c7c5b6832f109e1e4c1818ac702520a943f38999145a233400589e683d31d040f4422b8b0e202c7d885b10d2a180441841b7806e052205ec5b11e4a3cdc34a8f25061e482c79b85d10fc2161c300822a801300dc00480bd036e093c52e89c5148627dc63e85dd0cf6228c4d48a6f1e3e0bcc4c6424f806e002405e81b70a661454038824f04b222fc190830326b62fe212cc5531b124e644f68ab1147106fe2258fc0817b002401b80bd037e29744e289f70a7204f45d288e4837f1cdc0048037036e14cc12780bd0a2a01c412c813d05e62e941488607037d09660048037036e14cc1278235044e0ccc161868f250a06fc1169107109a13dc3a941bf8a661efc0df89e6849f26ec0df89ae817b002412c8a5d011b26a42ee89f6801309a401b8553050214e4046847f001222fc190881d017a19ec53a40bd850214e4134808d001222fc2a9803708fe0c8440e8511046a089c9ad8b2f13e63c0c16b80e9045a0ae48b8400984d2154c01b808d08fe0a0429c852d046a089c91584d50a2a06ac1278a4313ee28cc18182cf124201ec0048a7d067e1b8481b8c8d017a178c49680e924724d9205ec2a5017a4daa004c30314de12ac2a99221001237e49b2861108be01241c3841507b20b9e1f38d7c859f4e0c533424f8502023428a8539049e27a44f7830317ad093e28a88e726b628ea05ec17f017902361408269027a093c6288515059e24844fb808d14de0bcc7f78a3314a203bc2298606811b0c34476808d0e6e29f2167c2690502093c628813d006e0b3c11a8227058614e4116873716521b148b880e9203627e45a68922859f145429c82910ac64e2c30389e6852314e40778fd3169a279a127c269027a0a0429c8235044e080439b9263049e248447689f714fa158c42d4085865e0212127c5150a72158c9c5855913f2213c79281b5049d0a0601b89c5006e1782134c0370aa6052401b8235044e1cdc12c8515138a27dc4d48a7d0a720c344658a33250a29d413486bf0a5234bc1418a51109e2cc42ac426994fa271429c89a9066629bc2428d4b161e461c53384231d06156212cc0370e6e14542f0825913f2339c4f74259806e178412c88e714d1096628a8235044e0ccc6738d89036a228c792835d186a28aa12bc0710f7e296212accd30e45093e4f889ef0a22339a117c6f5147d07b66738a3a83d300dc84941e3945245cc4f341d59aba26ea0dbc0711382296453a87af13e506ae19083271449061e0388a59172626920b1c45f059d047605181e2818714cc41040bd82c606f40dd8593017a0d6a042c327146902062ae8660807f08b471e800504d100de01b8235044e00fc2a9808115b20b2c58b87468103029c58b810503a20cf42a9821b0442172c0408df7006215543ae8f9281032c5c2a9814d19ee07541404037810a0b1415c8081006e145411a82270e821ccc06180a50262098c29982570866022406380491296157a042c03f010200dc11a82270e820474052808521aa4b6a08ec235044e1c8401b8081007e04740388235044e1ccc35f833d030e17e40d5812f09f613c4632849f05ce0dcc232804d189a494a0d5c0810356061e01b8081007e047409882630a66145411a82270e821ccc35f833d080a0b7c1f883ee823b02043a080370aa607a40a640c380e21ce429985150cda04b4148825506c100de0408235044e00fc29486bf067a041401b80c3014a047409784fb09fe1ea425188f9049e09648508701231d0476082833d0d7e0b140528463070a2dcc17a92dd004a1ea4063812b01be100424b40df8a524d8427a811d081d030e11a8227014e00fc11a822701021d0419e8553018604bc0a684fb1901030e11a822701021d0401f86bf006e0b1419e8b7325b6037c58e92dc806f020411a82270186223c0c380a507f6021c0d5804702fe00da0d5c5f9004a363a0c3c235044e029c0618235044e02043a0803f067a04142a9814d062e0a0436082ed1595030e0408235044e00fc29487410e661afc19e81050aa6030c0528c5508c61c840d5812f09f623e49b084a106d247c404382212092190c6c6822f231e2b2c17d81870dfe03340db932d038a10ec26c8a62838b2c5451b887f14a506de4e9843b13ad061e36286ff030e274c28a92e1168613649928b6a835708d4113803f0aa60204061833d0d7e0294390873318aa2dcc16f83f106ed030e3a080c2823b11f431440c38a521afc19e814d01be07b4053826d16e642c41a840818186020409b8131023a14cc1fe8407035614548f185590c8607120d5c1b7018602040988235044e02941fe875d01120cf42a88553004a06ac5a841b7818608d4113803f0d7e020409880a507fa1d7428a8551026e04742998553080e00cc2ac884f0f26206c79289cb151206dc30d8d37229201641af80a5067a2dcc5a8802507e20f5c234425ba02a)))) (q (q (ReplayFast.packedGroup 6 0x36f21fdcf1f1e3232fa1f9c4d903bd0c9628986ec861732fc2ac41ab85061fb2064c43b064901ae29c85170aae212c4268f1f16da213c3c9851706162a1c9a2806b01923c7c080832f02aa06aa1f8c2d31a210fbe195809b087624ba1f6cf1f1e320e166558b6c81d70c042b480eb0fd50b4615682d0859f0c0411482ce823b0a9c08e4007864214e4781812308b220ac3be878b000d0dde28e8f6e86c314d4660416982b205a21aec4bb1cb10d6e37c86bb21b907a60f4894886a31eac2ac43439f9a15aa193c45705f7145c47942f39cb23ab425c8ea485ab39a477a84b91dcd0b3e15388d685870c0c3da429b8c922fba14bcc911e1615a2143d1291145005e26b80168503136451f4269861a2d6a0efc01b0c46077a131c43b0ab1098645188ad1e3e1e5c09082599e3e04040918155050d08be7908c0482a70bfc70640eb8a72145c09485590e560c840758153050907ae18787931e4a143c08540d986420c3c29c81010aae46940f5884f0f263c942e8810b021a0a1c38b8719098a0364028858709120b5446785df10e20f841ef8626845732b45b687950d8a358a0f4c96f11ce25aa0f1cbff11ce2fca0e2caef069906de91586e1206e2dfc64641ab99ce1d44587417b88860244497411d81de178a034c247109d00de29c86a48013002411a8227018600dc2a9806919be052419b81d102060982034c0c300120c5411a822703a200dc2a98069023a448c3f280710a2a4d040db82970fea18440bd81ab045e35c41818719114622b478f8f19103e3c0c2ab8ce5195a0b0a0bdc071138226dc0f4817a823b01a40048235044e030c18a803704b200fc0388515080e1b3c2ac884d109e3c7c08e86371136197491b411d9e4a145403881e3023a0714781902d0456366a12cc55300d21d1a0dbc55300d206da127c0ef250a181c2258a7c845728cc6478a2883c73d744d241c5937625b44e2417b938e31044da411d8f5a266c7ae879c818700dc2a9814b00d3002411a8b17044d00fe19f831500fa00fc1708960807f0c540e8807d03f61a8c08e400980121ccc01f4041927228e201fc03f00d205ec17980411266297a020c00900d200fc0bd82f304c6030c26c8037038a040415c822d046a089c19b851500e24d04241832f220e21643c888a30ab2362438c90770bee1064362901b195a34a425880ed116a22ec40985d107da01044cf40c3806e01a4004803f02f60bcc0e28515046a1d0424180c304b107164dd89af0bba263a0bdc0090e8201a40388037038a05ec26c81e304ae08bc494822b13f228d43cd9172845700242fb8843250a10d451541e383aa271c70089b482f701c44e08a5914ee05ec51f41c580d2145403880372682030c2ab89c714ee254451a403f80121ccc01f416380e21b3c52c89f311b6298a01fc069001201c401b8741007e093c4e3403f801208d4113874100d201c401b93410a2a154c0618d4d03d2058c0818317038a0cdc11682b905363d1c8838b1b109a228c8ac803f15e615646fc8ba308664cbc84f9076838b01c40f48257050205ee4f98bb9145d058e01b800900d201c428a80c303d208d411387410aa635340b18337045a0ae48838263109a166a0b1c07103d2095c14089a513e60d0c51740c3801208d4113874100d201c401b93410aae21344278f191e4a075419781eb195a03a43628e15045e33a40f1406980121ccc03480090e820fac01b855302c611fc0e280c314ee229426c845d14a5030e004806902c61afc2a98037046a089c3a0847f038a030c28a82cf05ae08ac19b822d057205ec883884d0ab210cc06f836d05f61b748c7422b845e09a426c822a85af270426c89b8859f1afc22e83690922037c4d2898f02f64a144cc41c58012154c01b8235044e1d040b1847f0a2a14a4915847b19da23e417d81c5138e26ac5348a530a720a420e2c47b0a2a14dc0e282d7059d0bee6c6822d057205ec59186292142436a16bcd890a6e09a416b855908762684515888b13dd0b5e427812905062662167c99b146e28ec148c2831835071628a89b9131e26f41238c1a82c701a411a8227038a0b0c14882cf02c61d6468142cf80d20714161803703d2002411a82270e82154c6a6873909ae0fcc19b822d05721f0498542c3896629da148c009046a089c3a080690aa607146a6803703d20c84181851505220cdc11682b9220e43f2148c1e904560a0626b83f2845726944f9888b145d07a64df84d7138107160348009006e08d4113855303d20a0462d8009046a089c3a080690aa600dc0f4828126a60c0c26a822b0a7214540e284db145a04a42ac843b14c1071618185390cda080446a8a27244204a438c85590c2210cc148891526f201ec1ba859501461a4c69f8643008e0712148d30b04ee2d8c3f542818e82058c0a541e983d20022134c9eb144e222c4ce422b80d2002411a82270e8200dc4d78875137e271c4db830d0bee14dc1918843137a110c4838163131e261c1a640698012154c01b874117220024399803700121d0403480c30a2a0fac134822b049f29c4522867b14ed08ae2ab884f1e4a213478f8235044e0cbc56d8b6d0d8a03a470a822f060637e447b81290b0e28bc0efc1010aae213478f884f065e3ec456d8b0f16da174430085b10d8e12fc40b90a5084a015c3f140698012145411a82270e82) (q (ReplayFast.packedGroup 6 0x14e41819399199106062ef805105fa03ac203938c81d71ccc026c051001201340758a5f148a288c28982fd03022bc453e418180a2297c0c0858f13f10606028853900e229dc0048a2305fa047451a8a5f1c6e26ac2448a6881d701440758a390a2606040f68a42830300240758a130c0628e40288309064a03ac0288603250a289451c804d0a7236cc71b88d3133503ae026800900a214e403885df01d6285c52c825705fa10643f5884d238a155c15684d9172903ae00480eb030210d644b8a20830303ac2ef804d00a214e417e847506ee060444b8c7d037e228a1bbd28504b3225c519418185fa014429c929d1b661fac42691c519c2058e15689de81d7177c026800900a201c40758a1d250a0c0c5088259083238ac4f240eb8bbe01340c0816300a201c407589a51c6e1fd451786110c4503ae10080510a7201c4075837711a506060c0804c88330fb43f382a50941060617e820100a2060421a840f91ba13ba12cc5df009a014412c87f50c22103c95c43df99ce28621bbcdb3145d06fe94283ed0942054c7254181a50a144c197853902021564991884d1e3e0fb478184a1097e0a9485287e707be28aa026c051037e014424680090a720604028804d08550c964f4841900810136028855b00a2123403883251a1a298c028848d064a34340048a190bbe0144246832509e2002417e938d1c1a10cc22383ed0fd6228c8e28627054a17b44f589c90bee01341bb45ed8bbe096403c83190866252c38c87170bee184435484bd8b4a1c32192c5df00a201c45048539020218fc502855926460f7c42688151e3e12fc78141bf94be283c1928a68830306040df8a03142e350c52e41bf80a206fc0c684bc837f144c0288539051e283417e81be8ab724ec5014259a12a014603880090ab626ec4e089b30a6609643a080508ab704dc028447788ee297a23ac07114ea2c2c2f64051801201c423a89bb138226cc299805104b32c2c4e2405188ea188423a8259136200244d989b700e227044dd8051052e26d471b89af03aa22bc2ad87691372346471889ac84b3002423a89b3136e0bf403889c10a6626ec289825908ea1854310c733138d185623a89bb126e26da23ac13100a1112e2528a3c80a3154c028814884b309644e24051801201c4028844b1426265c5108a17143a0c045a0444b88ea1454038844b0d9e101c63a855888ef2c2c53e444b80e2267c4d2844b135111d651c86031486112e2998b0a84b3112c54a425194062c2c50641b385fa2a520c0ca3913fe0634521410b933e26544d5818d1351014628a80090c5e01445098997142e042c2ee89e48217002467d88191432190c511843526310146052810b00a2196c0d9875d188618e407481711632279c4cc85dd1451014608583090c7201c412885330a2a096402880ff030211d452f8a5513da0c8c20e887324de02643918815095e21ea0c0c1811282156223ac655086a29a44f78297064628ac5e4898913ad096628a8993135609643e3410b80e233ec40c86cf0c860c240288a3911a2180c4cd8a45147610d460e83df11a6213c8dc8f810f263c9423b847480a314543478051021610d459b8a5e82172cdc534405180e21b3c2ac9319109a213c52f8a7711e229a47c087931e4a0f7c5d9810d02161c6479b842900a2005406986150c421ab41be468f8a2a26ac12c93188c5f18bc1114639947227a42ee899a8c5f1ccc28a80710d9e0d0c2ac82590c7e18e452f8a3912ba18bc52a4639983a28ec62b81248687213442788571e321da43448343148a18e44d5434386121f544d0834314751a2642b8769109e0c244ff89950686283a32fc5510e9919560388a63086a17b231fc6c3140509664cf84351341088e113805f1365036642787931e0a213478f8f031e4a0c8418085390a2e026479b80d9091e096206cc3210a2e026406c41f18a5201f43c98f251eba47f412381f1176a088c4ed4639863e0262317d26f0fa918ae3218b3681330c1c427926b10ad00f604c803c88f31d442128097102a1d6c25f869908f118a6152826a8c4f0bf48b34623860634e2307c6331576178403e90be81931364064449f8a6a127a2adc5330ab507ae29081ea8c0f14d459f460380e228fa2bbc3372329083618f820c821314ec08445758aea15da2f8cba500a917b60388a58852b118c14a45e19666059a096c12d00a9101e2038054891b0c8424645df8a2a0152113c235044d172e2a2885a8b4b3d4c581459b864625c22bbc577162501de093890280eb191c61f400180ee000403a455f8866156442787931e4a157a034cc0f00d1157e5da824680d706d42af806a8b2710ec2354587860e144406d825a8abf0fb4451425b8a72096c2ab401781b6005a2adc44709b23f122aac4a517fd152619791c7097634a228ec539169a1dac42d450f8fce228a284c035227d128629b84a089ff110c57c44f185fe174c70683ed0fd5135630186550f7a21f2262c32105fe1f349c683fb0fd5129640384f689471ac497944a186462b1a24fc43b0e751236197832b1751078e0f18b7a86a311341a84385916a1e7442783850aad12264ba8c1c88ff0c74167446b865e145c07f878f0ab224bc426884f084a251412344698f221e4c1fd93348847145c3e3422f845e48ea20cc625081f228c1f6801a880b0a0c42743fd865a) (ReplayFast.packedGroup 6 0x288c3098619106a1e4c792875d1092064492880e9002a07c450d80d51a46007c35583e306f9042609b8a12807b04c428a805d009a045c01e81371476266c521801711ce3c1c51e89e903e2213a01ec11703be00f400b8137147900f60ef817d022e0cd418485150a66013405584411e0e203442788510c221e4c792880f110621240c8871700b2005406880d30d522c1c1af8369026e23444ff8a370c9613641bd8c2b021200f41dc410989b20424411836083bf045c10b417d83be045e05e851500ba045c2528207049205f40b08a6082fb02f408b804d00ba081c124823502fa0d6c11c80e114563f5c18e8a49013225da124c0a50eba14544d08f0710ae1da42b480f51331081e4d480ff040e27dc11c8a3312fe0b3a11cc0a51911081e052875d01d20d040e8821b02e22c6407a8a32822f14cc08b8207002e135c6a889a0840f045c103823914c2121c50342398a2a058418485150a66013450281b31f4a10cc22882390fd9081e08b83090a2a14cc4d088eb1329045e28a805d0a66013453389a9141a4a2c0d98a6f0876037205ec13100ba02f41038117042e04dc25283090a2a08d402e8533009a291451d8a3d0c8e11044738f070a52203460689e9109e1844512807d0f263c9416681f903221c5c85a80d10d522ed42534217826e266a103c0bd0a2a081c09b821684733c945848a48842f28ec1a18f06840f02f40efc05d022f04dc52140bd8a2a017405e811702fa225c534417d8a2a058663a8f06822f129402e804d14fa29bc191809912ee03765d78a508197145405e8345068615641388323166e49bc2e28d98817b26a44d588ef134101763a0805c811b03fc11c405d80ba0024046873314450236004805d14260134231853307d6023405e8ac913ca0bfc09889b3250a284428a83f3083219ec50a88a31612286a05ec00904460a3c6868a18811b002402e8a13064601344cb85170602023405e89b3250a28440b7841910e6279205ec05d001201345098323132e023418080ff0a6603cc4f288731e3245a43928c910c86333c0e387e126162a1406580bd0fd90236431805d8e660174004804d08c614cc1f580dd148a26dc9428515061212945128a3d011a045c4f483f3030228dc1f688a31611023606e84a5147a01744db8a45250a289418485150a6601341f5899b02c205bc4f483f3011905be94e860e82c3037402e810b885626da06ec05d001214cc02682fd01ba042c564816f138e27e408e8a3502c217844f0815905a20ab438088a10bc505be25282fd009a12ac1f5829702de05f40c083ed1909060628a853303bd05f614b8515009a2b2417e800913ce058420c89c90fd62d2a0b7c04d159201ec00489bf136a26bc0b085e1135a0b445b2870717d60b5a0b0cac90bf205f415f81bd02de4044596410b8216271c507857d14d1045e03d84630c662ccc85e91e1063217e415f849d0979042e25284ab0216045c4a98a06822f0a5c28a82fd009a118c08b8161197638342788b0909b227aa0b0c8c509dd045e026807b0012118c3198abb166642f48f08319246609940b088050bf2127417681d32156166c2d285891fe213649578a26821726c44df810b135e31cc4de410b801201342318b3304ca17e416b859a81d72ebc16b40dd8aa6052402ec733009a0174079813108c614cc28a830901d6266c4f48a451476129451e80dd09b2023206ec009009a155c00d884f0c221e4c7928fcd268a2c84584885f00b210ec06e40eb809a1454231853301d6042c2528a71092631d42ab410b81fe013407985330646045c26c810b09ae292c4f88a610bee21cc59b926f108610744ac9320821714cc026811709b20c8c07f80f30216108c4398b3724de2ebc9908a49095e107440a4117864602642ab410b809a02644bb8baf13d503ae02685150012118c29989ab06460a5c4cc8989178e0d2c56380eb0fd903ce052833d08c6074403e8217043501763998131009a01744cd84a5147a0d0c4bb808d975e28da02ec131011a0134231853305fa042c0c0805d094a045c2498a7080bb03fc18f82fd0cda14cc02683eb0156081c2e98c73022e108c3f587ed01e6136478c805c840f2cdc32989ee83030c7c28a85331326174c3f68fcb01d73c94075410b809a265434484f712ee281c5d78a00811b0024026846309562ccc2fc8515061242ac321808d13fe29141968fb109b24bd41328a36811b145402684630a66023418f810b1356129404c8a710926155a085c515009a118c7d88865116a3c9459b80eb8a0a0132046ca0f166e265202ec45926421c9402e882d095e193c3e891b8809b014439b804c80a30134028808d0a7201c40048a1d0e8211d2046c0090bbe0134028853901d6042c199808d142e288c510824f19c2284442682bd22ed023607580510a7211dc026810b01d604f402680510156023452e899f00d6084c4f6408d8a720604585808c83030ccc29c81d1252a213467082131351042e07580090216285c5118a21031a0a3a085c0eb00a214e423b804d01d6014429c8251030204f4085418180a24a142ef804d01560c1c0c088d914ba19248c48a9d239e22d4471854883030cac29c8101031a28cc4698331057a3c7c78c82490246081c8c340eb8e82013602885390012013451c8a1301d62c2c521404d809a06040048a1700a2))) (q (ReplayFast.packedGroup 6 0xc2429c8101109a213c78c83ed02aa3c94392872300361c5c36686c70c021abc43c40418e820102010c0210e821eca0bac0a90a2e144455f40ed851e280c62f89948043388401080ed126a26c2076c021011f02a44e3404585fa2f8a010c045141a00840478f33008a281204ac793060e4d542e88cf4811f0364022c021008a0ebc3d088bb111a02a43d14045815229f401083af0f3e1d94047853912be115c2739255015229a2010c90d02c234344c285390656355c45d87a10cee048a000c515094a0c24686832b0a7204046ab8649153a324c42588b5116e22ec78c91cf180e114425d84b909623c942e880ed0a921864309867510261c5c04a83e50fc61ab446787750ef61d6c3fe881700020d5c2de820302ea1d7c022823f047a00820b0c0a9124503660548a0e818b02a44918921031a245a054c733001202a451080a9059e078c0b0833f127e078c0b081d9015602a40628515035608044d989971432036478341e385fe03160548161018a01340c782ce818b02a416781610e6e154c062814a83571cdc0548a1282c302a4111822701520a3c0b08a2117aa28620b0c0a90e6e089c50941098f760f9c83385c9203902a63998109015207a40d585150496013400f81e32516081c0b08551020a1c3c5318a6106b61eec1ac84f483c7092c0d581e9021202a412489a8835707a4084824b009a007c127928b04ae14a40d581e314e906ae28a81ab140a28242028f068357121c7d281ab14c5095e5038a6f090e2982127c51503d202a44d48bd91329092e05482fe83d302a439b8553029a02a439b899b0212007c51f928b03c628f20efc6d30ead076e1e4860881bb145402681db1e0e03720edca61175e292206ec0dd14dd042605482d0819320a444f40a98e66032409880c9009a02a411a810903b6256c166818f03bd076e084851501920134296807b015208d412888c1059a14e419086e1103a342c45188ad1e3e207c090906f0ab203a4045843309a2058e01480c682131454064804d00f602a417e82350a6609f4084818f03ca2304190811d03b64d6c5288a3309b21f4c0b1892c83b714cc06480a913ce27ac3e984d913920ab4496418f867e01ec18c8aa703a23d4c0518a8d226d042613e80a905fa063c08488c1049e0404190825703b6328a0c7c9c514ce15f450641098a66145405482fd021226f447589b082130324026852d19aa034403d853301520c84597810902420cec37180e904960a9414f829d03d2063c1768da484970c842998515009a0bf4125892d238a1aa426c87f317d62f4c524427d894a0324026852d015208d44df836104a3039c66a41df94c629d44e08bd5141103263998b6104fa03240f18738819309f45b080c90152094428a82fd0aa614cc0ef89f7207e29741548a0d06b6158c7e18559063a213c5198f250dc6197c8518719191a18441b68406855327dc81f8a5d0a6614547d2831f05861fb47e184d91e4a10cc42941df84fa2d8406480a904a2145417e845716162d346ad8a9513da0c744f181df13cd09f65b080c904a20aa439c8c0b0c860f8c1f98a6f1a1609f445643f38a2a115c13443e393e2342c456881f169e27ba154c533094a27c45a68a6e84a30324154890a83bf0d6c2a986e30cbe428c3218c8d06da101c30885910cf222243b48a810e19032639983e3160a14cc5b080a905fa154c28a825100fe158c2ac884f10ae3c943b487170e322f8c3548611254a077c1f3836d06d20fe43bc90dd208228143328a010b920322128cb050a2a14cc17e85f10ab2215c3b4856917c609441f98a3312f634644ef43f38ad22c2c514834f12f60ab44ea43e38e662c1429984a507c6295c5858a6e8793113427f4361864220720f4c33b046102a605481310e661cdc1b087370152013403d8319105e0c240f441e588be07921b0ca3b13d2239c52141e9936e28ec52188df088220347ad89fe81532d841b080a903c703dc1e440a986c21ccc054873703d214540f18d0b115a347c51d43618e661cdc52187370e7214cc5b0836107e60314214cb4d13d1101e1ad81df0222250c7eb850308da4bb2062c3410aa2226c05380c487e70d8439b87390a660ee433681e912d60c242208d0f10190d8639b87390a6619b41b085c103d2110c9c589e886c31cdc5b087390a660ee433683f30aa601fc1b084570a2a0c242ac880d109a213c3088f811e4a4a9438b83dd07ce1aa40ef836d0ef243743218a3b0c0e27fa1b0c66d0a66154c4a7896b0a2a0c2432584411e0e2034426884f0c223e0479292a50e2e0f74354842903be0dec1b043f38e6e1ce41f987330aa90fce39b866d07e612940f143f38e6e14cc1dc83e3846a35b21dccb0b14710d861b48966866b27a48d8899a86630da40248bcc864b028c71442ff8e6e4b6a168c73721250b3e00489e51442239c50c42cd93e629d44738a6285532484473891884e307441898f7105c22bf2132c9a50922293212bc9f711be27ba127c4f91419030e061890e830b0614373829e847317dc22e8ad506d22fa210bd1a30a362e220f8c7931a61077e27a92a482fb0aa460b411781b62982084d02d14563f1c4fe403d8bee2b540148436803f04c401e8009021200f40048a19007a017c00489971aa6145c07f805d144223240528533009a11044738f0711de20344f2884d109e) (q (ReplayFast.packedGroup 6 0x14544da935b064a26ba05bc05100ba017c026807b000203140658377064a0c0c0f280eb09b2145405b40eb912e2942065c05100ba017c09e8a430a2a07b2062c05100be01342968009027a145406c82510606031406540d98012112c50940b7800202dc64140cb865e27c40a983ed10e5031600084f7016f06fc426405f80a20024026813d0152288c522805f14ee04c44e38a69016e1ac453881e314a610ec5a340b780a202a409e8a450262271c190883c80bf02a40288009144604f452282fd000214cc00f805d138e29f408e8321146a1454597935b20de31ec4fc40518152248c0288133120e145448c8ce700bd028621d8f7880c706d402fc74112410146054892312260c8c28a8051160a2474485807126b6248448c805f0472245421d82c680bf145405489230186128c48d40518a2a02a44918913064614dc061800109560a5c02889111236017c485935b1242018c483898912120ab44968d712606189411c891680c7244c28a80a912460c8c02f890b26b62484028891b0956030c17e81ab1e4a45cc48b82270301017e48980a91246030c14b89110002017c33e890680bf02a449180c3052e244428a82fd00024a7448482ad08321fac2b540518152248c061829712220c8c17e80010a22135c250880b1f620a9415686c50c86314c48440218d520972000c0210002017c0548051141e2814504853700e2018c09989950a2e4a2c5038529155a0a44500406380a2008450480710152283c50289ff0142265403189e3084610ec50080b7155a281a05bc02101422654000928b00bd018e0108051141201c403180a113fe02a450780cb0042000402f80a1132a4a2c50340a1800204c4031405181421d0405b80a10002007c299802100be02a42a98667141e2654028890d1b32158c28b830701da30342ac89fd057a213c3c98f251f9a1c5c9aa8ed10d5203447eb846c816f000409980a18002007c031c0210152283c502890d13fe110c16340518042000402f8995002e281a022c537064629fa010c021008a0144031888d1342145c4468c950e82299a031c051008a0084000805f00c604dc19693591232241432987d507fa0c1c050878f116a245421980b680c70144022800100be04dc03140a18e820312031c9052516246a028c04500420cb429b800100be08d4028888d147626840f4851718be3c249958a8514aa27bc22980d1022e18cc0318a4880a30114010800100be02a406c8051014203ac05e80cb021203fc59b865314c627bc23d91bf05b228aa084c9a118e6264a065c00100be02a405e85150a6e0d0c2ac8433019608d4082807d0c662ccc8ab8fab16d20f9c2fc86930c8619ac59b85c702122692075c91901d62412050c515004214dc05480450002017c06c80cb00a208d4092823d052a01f459980a107ed0496022800100be00841058905002e246a075c653166d036619682351476244c4cd86530faa013428b878f116a0ff42198793146e4d5469880d1194a079a028c32d0a6e02a40288917120a04944894045800204cc01080d9111a000402f80eb14760bf402287ed1e4a342c53085150e2e1c6416386a90c2210cc2299025149103ae01080d9111a02ac29b800100be28ec0968a550a2606ca06cc0d9000204c4075423d820e1f5463988b5100627c2083c4a314c103ae28a80210002017c07581070416129411e807f0c66246448d8bb107fa245211ec0211226246447e8916844f08e4981420b960a041e485891318e62462075c0210a6e000402f89131a86248206cc133000100860548021135603ac083892301b207f65828c4a81b302a40758a450e8214cc05480d9004226ac075810712462914000805f251629c418485150aa629f422b880d0ab2184442788510f263c947e6880f1092064438b805901a21aa47eb8b0714a60d7c26c83bb1f0611b474941078152082c00040eb81b202a4000805f004226ac9458a710a52145418f809901d629dc0668c770ab210cc24940eb8002017c1848235015211ec14187ed237e361c1a540d98042000402f803d807a02a402880711356297c49180cd06a100f605485170a262aca010c00100be0c2401081310a2a02a44918a690a6a0c7c5ba4021820e046c0548f74800300044d880d900020084113804d03fa145401e898f01d62ab411e40eb8a2a01344e0805d138a03ac425403d8042000406c822703fa1454026813d136e1e1c4e2803d047b26e41fe89bc83fb26cc4df8d0b19ba228a06cc08f0003008400081fd01b1088e1fd92d683fb145429c804d044626540fe8529140a339c2348a0d032201740688a090e5a164c5004223918a0a3c09e84ef13fd081e1fd8cc683fb145c1478539140e146c2348a0481b30364000c02103fa081c6868227009a02a450c928b14c214a4000805d14c60a0c3f6930b0e820d9a000c04d1a1a28649458a610a520c3c28a83eb015602a43d18a67116a324c0008d3b1e4a10cc54c81070a2a013453a8c9308a20992103c1fd0042343428a8539044e013405489a1143204f403d830906ce32ec0f487191a16118c02e861114c2298c5968fab22ae0db41f38ce3198507f601081fd044e145402680a9144629a47e383ef0f3a294c792803d1b0907f628a80a914fa07f45344203815226aa0f4ca671a8628620f1c45f066106ae29c8384831b) (ReplayFast.packedGroup 6 0x3f5c80889eb08a61d0488540639e4a018c485408f80a2017c0928517028e042439c807108f614a48df82471fbe023a0a3c001160a0c4c5708c76824b017c08e80b7000e264c3468924823b001c0008553020d0466489856912210286050899a821302a42998923236227e2083c0f9028d014600385150002014429b8557109e215c3c98769020e0c1c69893550a360164331801b1f9a3fac3088caf13e23dc40f34107800e014417b89a281f3029c6d14051808e005c0288799115e02a46c240ed9e3203666488998816f001c48240a186460bf40038001101612847d886c5054a2f1c3218c52802f02a400b405f800e4b6a028cb05000e05d405482171245011e0038202802f005c5384041800e2c140c3403d807a001e00080070012014402f80410a2a011c50980b71592279405087c6816f01440048041008e284c02f866d000e02ac0388a170e7240fc12940a188862862020c05f0cda014400380010082028428a80b7159203642218001040228ac46e82a704ed036629b85590f8e215c1c089e6816f01440508041000e02ac0388739052e28a422682c68143001c02f80a108862552050c3090a2a017c0288537000e02ac000855901422c1439c80b70e82223c4db40cb81ee211a05bc5150a6e1564426866d00020804080832f02f605542e589ee8143213478c85150082017c3368051000e000410080a919220be409989b5065e05ec0c640478e82017a020c051000e02ac02085151826110c02387390dd202844de854f01f240a408340a1868a02ac4614047800e014402380410a2a304c2298443089a017c33684a50142298411c8a488143145419185370002080446c89ed0f9a4bcc4c591910fd61abc35686170d9a3c6440088770e49010602f8741000e01042218a3a8083011c4f488d1000e02ac020873900be19b402880010402172c4db80a70475010602f80070082113422989830e82017c06c8239146d010602f8741008e145402885370ab2213c792804100be19b400480070156000410088d113d203642e58239136e28dc4c489d102ce013c0ac803b1b9d0106020805e808f000419b805f00a214dc00380ab03a22b2433e85df025a15644269295008e1d044db405f80a2001c00082010142017c0628259054e03b4476827680bf001c05581090ac6017c4fb88ed000e014429b80cb016d042602f80a100a214dc00384570a2a2d344f38c0d0c8e27ba02fc0a100a2002400380ab160a017c22b81091422145419486d080bf001c0558b05014201445218a33250a017a084c00701562c140288537000202a422b810900fe1454184880d0ab218444268f711e320be2084c5370bbe15644268f1919222c2c51440ed912e0142062c0090869028600380ab0ac6028416380508143001c0558563000e014429b80a1016e031447689f70197145428e805e818b001c0288537014202dc09988c11e662d344f740b78852290a050c0a10012000406280b71425031619b831902060744388807f1ee209c40fa86a3031608240b68c8700560aec8f39198816f028403f800701562c14000833700a214dc2a980d91486052c1848457014e203430880f524f24a92050c0510a6e002400380ab0bbe17c42ac884f1e4a028460980b68143177c0288537000e02ac2f88559109e3c94050863b058202842ef80510a6e001c05585f10ab2213c79280c50bbe14dc05585f10ab2213c7928f331511028600380ab0be2177c02880090002032c5098c6b0141032e00081d10bbe014429b8007015617c42ac884d066e032c94a8133138a2c2c4dd40cb8772290a062c13303a902de5108b67142d028609989b280bf04cc4e240518012001c00080a9144601444e385150612017c534853508862d3c7e08857063a1da451a8d191312278202fc0a918ce014600380ab0aa6046c0a580070a7202a402889f9169a1d0453e405181520024511830900a2001c00081d11592414453e861108ae4e1a028c53901520024511800714be2c2c53e80510e822912023c323000202ac0ed878f0c86011a028c0ab015217345a34047866e06247b140078a2a00040288007009a02dc062805f001201ec47780cb08c62b2409889af13664bcc35889bf047226e4051843b018e028402389ac819704c44e240b7826226f2003c515000d02860c98168800f014400480c5009a02dc18180070472017c29b80cb014204a4084855908762852050c0cb018a017c26280cb000e014402680b704720004564805f0a6e27ac05089e681970004004805f018a08042078a18816f145400380c5016e017c29b8051001201340008897144229d453382fd0212078c51980eb01433864050400780be031405b8051009a0fac00480010a2a225c0658ac90606001c07684c513c903b6028804d07d6017c05b80c5112e000428a80cb15920c0c00384c501d904261918537054e04a443f8119259d03b64f88d0b093e228c10389ea800f145429b8009000208045308a1905ee342c26d88a3115a488478f881f000e1562065c5150a6e00245108a6f14ce342c45182231159031605b805f0a6e0144026813d000228fc28a8131136e03140f18a37147610ec2ac80cf1099031628a8009142614dc51e8d0b114622b478f8f19103e0c2c51d40b780be0144004813d0002007c02e80b7136626dc4e282970646))))) (q (q (q (ReplayFast.packedGroup 6 0x1f46244037800e00dc01e80170bae279201ec05f002e2c1429980070036051c26b84d90186286c50a8d3500d2285a01bc0170185007e00d8017018a284a003c017000e265a00dc0a91446005e00b801b006e007c01e80410a6e01345d785290002145c022847b048e22d43ce87ed109e15641158047087626e461e8137144e15a451b4047800226f461e8137145615a451d40458a6e01345d7852900ba0c1c28b8a4d14c610ec2ac846b109e215c4e08fcd0ed204dc2b582808083006c0268037007a2ebc00f804d0a52017428b80a914a629dc1418a69109e14d4131403d803e006c0268037251602a45388a61007a0a5452589f10876108c3a08a3c807b006c0548037251629c429b8001003e013400b8a6100ba145c07f80070aa60e3c01e8a3d06462cdc93793210132137c3288559008220e420e89f1112221cc23f86d70d32205201ec741003f00dc94585170036013400b803d0a522ebc00f847b048e213c06e80450a6e2d242ac4045815229f47838a68803f013400080a9019a011400f84d914ea11443d38c1905f627cc30881190501007e02280ab00022944526801f05ae03ac0358a37042627aa022c0a926a100f601b928b003629bc53080a914e214dc28b804d0002110447388ef183227c401e8a3c80831d040798148807b184408c403780360c2428a804d000e00f44d4805d134a268401b87171a161aa408489a2806f02a400389ab0a6e000445188ad115e207c3b4855907f600dc4c7899b187a023a01ec0a9000e26ac29b83090a2a01340008041007a267422887a7101a264c30889a1023223bc4cd403d86121454026800708be00f458440418a2a001c4d18d0b007b2f14456401b802e00f429b80470082145c022801b0e7201442948aad0506213c5a78b590ab1014600d8b05251601c200dd28b0a6e136400d805100e201a44f591af149101c64f891af14c1014626c853700a201a40388b4f149101c61838001109e215c7e68f5d0ed215ac1898a3680a312ac2a987590bee1d04834862b1a99006e26c853700a2006c03489eb1b3a2942028c4d90a2e14dc000805100d2294419384570bca28da034c5290a2e0da42af849080a312ac28b85370002154c537832708ae17946a640458082005c01e8047251614dc02287390a2e246c2948aad0506245460d8918808b145c25593031236124429483690abd0106023803d0a6e005c18480b7008a2c1439c80510082145429b8007133a136c22989a30ab214a423d884f1e4a008438b40418bee001c4d08443008101460038993169a26a2022c309000e13644ce80451352117428288ad103e2d3c4d040458a2a14dc0038b4d08ae01144c985591336213408e80ec808f00f400b80710e721364023805118be291c03485f7130604b4421406998be177c29b8007000217c452e82af0ab20c9c42793850771014601e801700e214dc48b9303161624842fb8741025a210c48940478a6e001c482899f133a113458589a90bee01064218741133500f600b80a9007a011c0b081fd0a2e02a429984d90966124c5298529086611741b4855900d229f200dc4d713e229bc61d891a802f0004020801700a2028429b80d901fe145c1838557109a213c3c9851b017a04a419482291f621f8432181c7199e006a05ec5370a2e155c42787930a363c9402680a9024a3f3405e8cff147a2e5c51f4129826e26d206cc051008200dc00b80a10a6e04a4194800701b2266a094c537000e2a8c19180d98c7a24b2050c041002e014402383070a2e02a451a89c714d204dc29a8a451b0e2b0a028c0170082014405580a1065e14e40038001133214542ab8fb1238e0c2442681290c86022c142899b038e444a050c539020200041008517060e161c12d855701ae034c426884f01b207c2028c5390082013400380a90406145c2c38557109e29c40288529050629da00bc0410156000410080170a6e028407f8517060e155c426884f0f2634c49aa851b01ae034c06c814b026e006e29b85170aae213c7928793009a00044df852900362a6430889c102320174460414b80020804055853701fe145c183884d109e1e4c698851b26aa035c06980d90152049405e8c3d128228fa092c941136d036678c8f1f065e2c3c5b69187195a055423c40a18082028406c8036823301f47b84037800e00da06cc0010142005c29b82bd0fce213443d40a1802e001c28a80a080cf001c84940639f42268201bc137131d005e0208047002e01342948517000202a40288a77187a00dc202855680a3145c00080a900ba31dc00f8a7d109e271c3c98f2512ea34c49058f45148a01643088f7113f1005e02380410002005c0548a7114ee161c61e89c68083014403180670a6e036428b8557109a213c78c87930232051c0928739008214a41414125815232443b991b31221046629b85170aae213c42b8769109a3c6400380a902323f3467f833505f22c1206cc0670a6e014400385150612155c42787931e4a1c5c35480d90e720104084c52901c23ca206cc06300ce145429b8557109a3c6400380d8811f001c31e856a80cf0144054805f008e145c0a381090e7201c423d8529048e213c6c0855680c70144003855300be049428b8307011e14dc2ab884f0f263c94698935500b203440a3801b16423cdc03386110d52018c8d889ed160e) (q (ReplayFast.packedGroup 6 0x14a02bc5430642015c83742d985b20bc452942b7856e2592178c18d05e20c0c7878a4886770fac02a40db8356079406d8226812b02542b64335a1f64d2a183cbcb0fa90bf61f4860b15bd0bc639f8a5085b31cd40c6419da0c6067443742d788c60152169c4650c3d0a8e180925124161aa4308885d1a3a034408787b6853b1484180834d078e1fb435487930b422172138ca9d02ad00fe01f8054848b04c4160423f86060c340ba423d847a078c1808124847b0bf4183812c84371f5406b4215862e040c116833b204e1bcc84180310539083e74884b91ca907c60f88343066a0d646f640a182860282106ce7b1ced07de10d82a3043d02863a0813d014207440fb40a1826e028410786c504ae08340d9420f8dc60282106c1ab04a606d42d48f4483e73afc3388ec081430d54050418b935a2b444f040bba33a4582050c741028604dc0f98577014202ec12981b304ae187439b81b50a1e482a05dc18b066e401405d827100a902860a1813d035501be03780a083e707cc0fbc337227907ce10a908282cb0cdc0f94099813202f419680a881330c8c18f809882a303a48144113992219247ac40d38bf60da41eb401586be0d8429080d3063e00549ad825281a7044c128401580aa04dc0fe81310356148407f830300fa044c12880b9063e3e941e3864b1e1e0e0c3f587ed036a184430986190f921e4c8fe8849032200540b281e50d5a08fc06981f70fc2022c0e5820f05e205440df4165822609440b28315248e06fc0fd8169038e05cc10641f78eba03a43c98849032200543eb80ff047e1f8464481cb048a06fa089c11305ad06960f282ad02d1044e052811305b2094a089c1f706be02943ae80e902620cf430e811305a608f4092831d03c2069458c42d38a424d6c18e81be82270d7c30e830306c214847a2897309a64d6c45582a501a20b4c3e28113231a09b21b0c13103550d7e09b81fc834b071c0b8874a82af19248c491cf02ae238c45a419f94fa28345338d0d1389065e0cf8dc11c46065c70f419f833e36ec0cc8db8833f06940cf435986860e6c6fe43519ce63aa495e8dd2868707c419a83b1073237ba19ac3b507661fa2198c0d90c9628ca145c1fd05160942194d15700a907c634b92e1076e0e8477041e98522052200cc14701ae07a40f880bd003208020a9c9cf1c12284a077ca130d6228f202ec30300b9006600c81ec8087054c0a3816101de010c0664327863a25e2192c9a9027e06ca185c32323250bfe7c58fdc85f71d0c52142f79baa3a541d083ad076e3a447478d051d2d0bc60fb82d685b31d741a081d116e50b5e09b866d0e8d0b4632380b8859f10f405c42cd859a375c6ee42cd8d0e0eb41d08e9e850f0a1c7a242c7959a4c2a161c1b31b3a06aa160c009018902067c9808084cf0bc400282668577094405c81b51a66094a04dc20701360902157c2510136095a154c00903c90a560f681750bba04b2148c31711650a3e05e817304750a2e2be80b8831f00fc0c742838e6606d2140c3cd06e900060008cbc84fb000436a40c18002030213cc00123e509de0008b1084cb0004960426380024aca130c00124b5097600086de84b700048e4425980021fea12bc0011385094e00089f484a30004505424f80021372125c00109c1092600084e2848300045cf423d80022a9211dc00117b908e60008bec8457000460f4227800229b2111c00117f9085e0008bbc8417000461b420980022a0a103c00115d9080e0008ae28403000457a41fd800229020f8c00111fd07b60008bf083d3000460041e7800223ea0f2c001143d078e0008bce83b7000447441d5800229ca0dfc001146106d60008a7a8367000453c41ab8002269a0c6c001149d061e0008b768303000456b417b80022e0a0bac00116f905b60008b8682d300044ee416180022c920a9c00115a5052e0008b3a828f00045a2412d80022aa2094c001158904960008a9e823b000455e410980022dba077c001152103b60008b5681d7000455c40dd8002309206cc00117c9035e0008bf6819b00045ae40c58002247a061c001153502f60008ba68173000453240b780022f6a054c001180502860008c22813300045e0408f80022e3a039c32f0a8a21a445a879d195a0484362885480e318c4956406b864635e2034c6ef0fb9019e6c690a104410156000805480bf0b6c859405d88923ee200dc0ef1e3e1f5c00d40538a420c0c7ee907f07ea106c3f587ed0c3605543c9819101a6035c11f87e100a601cc3a4877680af09e409040519d0200d4748404d8a7a0c8c07f852110e6177478f8f1916da2c3c65691870d9a12fc40a8057084a1352023cf571a5901160808bfa80870c84180851e8083000495d8bda807b0ba483740378b4e1c6c01b824107523b7201bc3b5262d007e0588e24803b14649ad4017863a005a00dd04f24620a2a00bc3090692224c27480b88017380438b400980020072003c38f008500060048037008204dc00d8537000e0c3c01b801f00ba145c0268017136628741978a1908d2000450d8261172d000601b80171366006c29b80070a2e000400f804d00ba28642348041007a2794464830f0666352c2428cbf16da15644268c350015010601b800100ce007c02e801718aa287200fc037008204dc00f40418036005c51089b3002e001c28b83de807b) (ReplayFast.packedGroup 6 0x1e619c83c280d30c740f040538a42222a020c9cf02a6274200bc735002d00661d2818c802f256c029876100a6010c00c8127002e0a940d6802d0951005e02981270116010c00b80c50e6606cc605864300321b841a787eb0fda3e047928041088a13441bc805d886213ac216405396be005e39b81fd00ae095c19080190156015c02e8d490366005c03487d300f21b8439b823d04ca15340298d0902d1014e19087eb0fda05547928d0b00f603ac11b805280f71fac78f83210a860d0c0908151023901e610181e7016e027c09240698e6e006400b823d00ba35240d98057015607f40d6826504b60d2c3f5815504ae02e41a181aa802f017481b8d490cba006439b806912b607f400b818f0c6d005e0d681e504a6089c0df86b1002d01a602e86e101f6028c0c4816480bb015c12b8251008600647d2857d0fda3c944ad8040808b01140d94057802a00fe39981b280331ccc01f801905721cd402b805d24c606cc00a825b06060a941a587ed1e4a01a495c935b0c22094c868805480d31464113405d8e6e1cd402e803e80af1cd4021c73703f900fe39a82c080331cd416086e10086153439882db00d20b9413586a9007e006439a873300ad017605281b280af06cc00a827d00ba026c29083c6808700fc00c87350e6606cc00a80ab00d2010c02e827d06060d343f68f250fd63c7c3f6830304fa06cc132809b053a05547a2817b00ae060202ec29100a9010e39a87330366005400c803f04fa01a439b8be1228e0974740830306921fb47928b67002a0944021817300f5010e00a8043052203b201fc0190e6a1ccc0d980690a9a1cdc37081b7206e00fc0c68cc30c86094c02e801500f207a411540798a320b3c13440198e6a1ccc0d9854d0e6e1b8400c81b7206e00fc06b818d1986190c0ba823f087a088c30e85191e4d006639a8737017a01a40d980150402040419580c3025a0c5c14881ed0032053c03c8ace829f05d411f91730392228c5d5912f0fc1030e39b8735036600542ed409b818608242be80ea80d31cd403487330e6e0b040db81b3002a0a2c12b407b81b215f4103406980f640dc9158c8d0dc201a401a809b031a16546a782cc813701ec03487370e6a1ccc0d9818d15ca05fc0a7406980f61cd42a68069206e197410c922b191a1b8439b87330ffe026c386414f84ba3a5c2ec8168813706342fa8d4f044101ee39a873303661cdc160801502921cd439981b300aa0b0400a818d0a9a1b843878103042a0c5c931852d00f6053c172872f02c61c9c04d83350599026e2198317036648ac01a8033071607fc2bd87ef0346090406c809b06623c4c0c341ff8d7a30b20b1c4110a06133c0b19066829f015439a82c100f614b49318733020648ac2a686e10e1e1cc45ef837503fe104c208814f20cd07fe5ef807b0a5a0634915872704c207fc8238b7084c317245ce84170af5088612e82f684233a4c74c86751d2d07ce36d87da83e3109c25c84b71cbd070e72b842709763aaa0d2c025006605762b2812a825316d40c640dfa00e037c0f940f38fde338a06fd0070ce619d4761401f9d26007c6ea40c788f6419c2864037806e0f6c0c640a5802a0522047c37b0319022609e80c4810f0b04033c33d014a334409c801503660b5c033406b83fa06d403581aa80df06940fe4067867a029406f812f0a6213f43ae8131026e04e400a81b302ba019c152870b00de02fc0958035010e310c3a5868105da0b7c0e880f301120b141aa8fe901c501be03382a5027200540ae833d014a037c09785310eba04c409b81b3018e070c165823f004e310c32186810252455c290829504c221fc83f806f011d070e1528139067a029409785310eba04c409b80f2835b06fc15381e480cf06b40bf806682570f6409540f3847a07f40da80010615019e19e80a501be04bc27d8139002a06cc07985e70bde1a1438286ff00ce088417686a681e701540ae81ad067a029409c8015036604c401380c701be00d416c81c30c8604dc12e812f0a621d74079823f03fa21fc0da4129825a21fc09441c39f1a2bac34941ad8272005419e80a501be04bc0d98c430d0a1a040d680bf065106b674381c302d1057606f80a5067a06243a5816505da1c04807412b83e2063206fc031067a04e400a81b3014a05740958131020a310c3a586570cb20bd40e881ad031a00cc35a8025018e02240f885ef0ae611f420580de835b04e400a81b30bee0094108415d804a06b4019818d03e204c40718139002a06cc019818d0bf217bc0ae837501b614020d6c139002a06cc2fb80f5035a02fc108c03307b106b609880e3026e04e400a81b3014a0b4c12e815d01b60b2471f415d867a0294341815d05be2dca0aec131002a06cc16580a50422057400a81b3014a0cf45b982f505be1a0c1658033004a06b423182fd002a06cc231818d020a04c4095835904de3e6c85d81fe86b31afc29741ad831a031c0d6826f0e1207c20d6c1ad21760b620aec46502ba022401280c682bb11941aa815d25e10d562fb8465017e1c1c8db83da85b30f542f4818c848f1f5405c410d8a52148418787931e4a091c086920b0a0620920c6c2d9146e063409d818d13720d641aa8915031a369c3a28a5086b31cf452943558286063204fc09f06870c8411b87eb0fda3c7c02b42f189323d2a029c0ff1f9a))) (q (ReplayFast.packedGroup 6 0x120c96f8e790afe19d407d80968183049405984b5034e20e4420878b0eea1f7c07891cb05660ac40588f22816741b410a4085801e39b404a8dcf0202394473a86ff1cfe22840608e71010a085441c86690eaa025e01a8e6a810b39d404a8dcf0202394437f8e7f018239c40078e6d04fe06040c68e731cde439c0178e031c3a02b401a8e6b03760a7c0cd8d050296119c49e400f812a373c73a800f024a1c2c73b400f8e1602546e780851c76003c0aa8e710202394473a8e7704b239bc1de8e730166228428480070ee20a8441b886d040607a42478675041a39f404b8e78816702546e780851c76003c0aa8e711cea085442087750a12001a042c1551ce202546e781011ca239d40428e77024a02cc1de8e6f0026160c06788a1042a20ec7be833b040d033e0428e771cea02546e781551ce2049405983bd1cde033c37e8e7c816739cc380816f090602546e78e75010a39dc09281551ce2040472888a1042a21043ba81cf1cfa097c07281111c0600340599210839f02546e78e751cee04940808e511142085441f886d1cfe16ac2c085091fa905be04a8dcf1cea021473b812502aa39c40808e51040620ec7be8da91cde0ef438087071cee39f42c080951b9e39d409280551efa36a47378369044e1cd44708e731cfe228439f85ab0d2a29ac537880103ba08342ff8660810b05547388e75012a373c0808e51040a336c0b78181031a02147398e6f0b2a22541fc8e7d006a0dd47358483092e132473f88a10d2a16e4144824f11321b5a0b7c1551ce202546e78e75077e39bc067909882ab02546e781011ca239d40bd84b90182085473f88391fb207fc2d687031ced040604a8dcf006639c473a81011cee030437f8e7e820302542ea816f02aa01540f6886d0202073a0f6c1ed012a373c73a812500aa17547ea857f1cf200cc76241ed8b5e00c47354101812a373c73a812506d2003c00681011c75073e15080951b9e39d4003812482df00c489f41558baa02546e78e75024a00cc1eb4101a07a380a04ac09502aa39d40148e71039e04040b78808820302540808e7302aa39d485b81ed1ca210840158e1c839f00a473885bb03e905be41b8214820305541e28e71020239d40aa83cf1cee05bc73683cb1cde073c69081f5804e39aa0e7c155079e39dc1e28e710b5a219c7ec81fe8203040473a416f80aa0fac0b787f91fb205541e28e711cea04040aa83cf1cee0f1473885ad03fd05be0aa83cf1cee0f2c73785831cea08243fb8483091638ec73e825f01cd055673a80291ce205cc73b81531ce61a4473a80291ce205540a987271ce5055673a80291ce205cc73b812d1cde33cc04d81531ce60fe41028cdb08c2048c04a87388247151c3dd4095812a086473a410189720252068c5ad042a408c0ff40cf891634047b68202812f18141104095804a3942042c125031a39dc44e8e6e80bf015408d832f00be08d40428095028608dc9379187012e2ccc0678db30f221fac45182ff0321033e38e88a9033d025e02f832f012a050c11b926f230e021408d871d253a034204ac05f010a0c2409f8143046e268402a8d0d132a05bc78789a880bf04fc04a80cf027e02544cb805500fa017c36c929d012d025602a830f012a017c0808a191a1a27ec0b78f0f14410406187832f0a8a046c15b810110fe1c94152852b1169040602a807d012e1c74068c8a90e7e067a04bc22d062a0b840e890bf066e16740fa40958a420c3c0a1811b0e3a015403e810b142628ec0e890bf062a448c3088dab148502162a2871d010a046c02a8461027e025c4668999251628b40a1810d00e608dc45a879d01fa025409140978612151408081d9012e14840a182370ad24884153892b0fd6482c43f87b10d5a1abc78f8155050a18042d881cf0245025e09f8097019f050c4cd4097827e15a43f5873f1e3226a48b089a080bf1514181805500fa118409f8097250a017c4d289970e7e26a463f899503a23d2c5e180cf0fd6326a02fc30324424a1417080550a4a482c30884f322ae017c0fc8413182a168c0688a19143a343467184cb13f600d464540d18606488490586111e6e1aa418a81fb038e0bb414287910fd6064464d80d10c51025e02a813f1332284418a8a2b1a1a27f40e88f5d224622d48b08a32812b461c656832300aa118409f80950fda15a451591610e7e28ca04ac5b102023c94685823d14c2268c04b864d0a42025479b423d8d8a01540868cb5196d08de64c813f1336046c02a8461251628f40868735116a1e745229187161e01cc321808b021628fc7c683370f5908ae5808036844742c4604850b1efd086e0ac8252807700ec0b4408f811e3a9210bc21b0151037610b87d501b908862e3869a843312e484b4215871e092a104c38f06ad081e1c7836484070e3c12441ff871e3fda0f6c38f06fd07a61c78566831b0eb40c641e78756063201dc03b0319078621f818c836f10f40c6419d88aa06320c4c3a90319061e1d3818c83030ecc0c6417f874606320bdc3a1031905ce1cf818c82cb0e740c64163873606320a9c399031905461cb818c829f0e540c6412d87260632093c391031904961db818c82430ed40c6411d87620632026c829009903ee2d7819c81db0bec0d940eb85ca1a0a061c3b7049102de3728574814b0b8c133409b8b2a0a0203dc1390029) (q (ReplayFast.packedGroup 6 0xfc0da8001027a01f40d580ff061e002c0df80a104a21f5419688b51e323c94905861103f6071c3af809d24ba0792005c055027a06ac0da8c91116a3c949058611023209443d2813704ad0006062800903aa02e401f81b5009a04cc06287410072000415e80f90172010c0da864703ca015412887d50126351c45a88b902e23c943b2829f1a1604a437c822701c23f5a000c0c5007e07540da81e50e8202e402184450612013409981ab0a42076c0df8001202e002c45a88b70d5e1ab479287d92416184c9c28251008a05f4443811302ee10e47ea404d818a095c79987410365011632980931f46209c094403980ae00e40a1813b0282010c39c804d134226f448c8a05008a367410989ee80af00e40a1813b0e72013402189bd12324a04022403983aa00e405c404d8e8600e601c8043009a015c03b8133018a0b0c129403980860944325804d018a024c02b8133035611140ed853b00aa0c3c2908f270c22184c01c81b5176e0a6c1968c6f1a8e01d445a81cb07ba16bc3c98f251e6e0b040f28d0b0ada089c67a810f254900e602180c5088a0944049803880af010c06280e904ae024402b404d81d2005407e804d04ad015e05d801c809b006c05082af0175010e00e804312420164519805714860c8c0d9804d14ce23b402a83eb00e627dc3e6805310c101ce53380431242015c5218307141a0164519804d11da06cc02a83eb026a07444d480530ad201cc51040538a820c8c3f587ed1e321e4c79291690e4a1b242d8864d00a501ce02b8a4306060c9c17889de80b3015c5218323009a06cc02c84ed151e04d45108a6f089e26a202cc04d14ce150402b8a43064606cc476805507d629d40218921261646443f587ed0d9a1b1c78c87931e4a1c94326886100a73cdc9058feb0105010e021804d80a6299c4e2804d003a1c742a1805714860c0c0cf8059124216cc78f8cb280b306cc02f89f7064a015c5218321036601cc4398a6f1e3e3c649458b6d22d22884074846e80a7299c4e2801d0366015c5218a3300b2248409f805f1352014c4fb405980ae290c181871d138a16cc78f87eb0389013600e8a75138a299c02b8a431a1a013449085b31e3e3212026c057148606cc09f89a900be01344fb4057868a03b2022c73d00b9010e09c81b2807f1c7400e403b86063c3a00ec05d0e6a006e01d805d00ae094c00d825704a20074062830d0085007639b825104ae07f400e81e50e6606cc0228ca2803b094412b801703aa14fc01f80ab0656076c02a80c9003a06aa00dc25304ae015402c873303661cdc0fe8321105206ac00d801d92020074113401b84a61ccc0d9861d067e005c0ea81e5003606fc3e9806982d2059c04a401b864208a415380690ad2071c00d87ea80b31cdc062825703fa08bc05c405780ba00ec0598b5f00ae015412b81db0156063c39b81ab03fa027c05c405784ae1cdc1454043802e075429f85b7008500ee02e873500ba015c03380a7017202cc06284450e6e00e4045875d029a03ac44d403980aa015c3998067018a1cdc04381e5014e07f405c80170e7207441a0803b12f606fc0d6858d063a1d9c4358039044e034c236808e8077015403380c50e6e021c0f280a703fa05a4156834f0ece1e143f6803b00b23c94685822706d20d6c9b08ae708fa18b431a8d1480af1ccc39a805500ae031405c82510126005c0ea853b03661114325873703fa00247d2831f09ca07943f587f107060f1c7c087830c221ac421780b51872089a053c0a70e6a094a053c7350e66015c06282c103ca06cc30e873703fa029c32180c10cf2111405c40c183661874182888111121f0c79287691fb60d341a7824307e1029e02b873703fa06cc30e82c103ca15441a0874d21ba06fc0d686c500d2328c14681c704a205c4053822480bb03044e381b514b6030c52280f11246033c53e80e51446040404580c1138e01540da928b1b3a29c44fc80fb0fd61fb43f88f811f9a0434441843308b61d9c053805c81f7030c52280e5144603ec06089c71f4a0d3c50782ad12f62782072c0c3148a06d407d80c1138e04d44d58301020a03944fc8af7062a283c56e8b5281cb06d406089c7026a26ac07889231b3a039202ec0f1124606745078101011629a41198f0102fe0172080c0fb036a03044e3854b06721e2207dc0c1138e06d409a89ab018629140788923019e29f407d8a351b0e0c7415589e11b3a0a744fc40fb818629140788923036a03044e38055026a26ac0678a7d069e1fb42b2810d14d229c422281eb1d5903c606089c7027206d2060c1b50182039639f8a7c818306d407280ab018103960618a4512460c0c2c292e8819f1cfc0da40c38e8606d2060c923028604fc52289ab14d223c404f40b3850606ca04bc0971379018e031899a812f26dc4d78fa1138d02560ac800280f307ec0e982bf1f3a01e2042c2d5098212ec25b8e6080272cac0a2400f9c1e36d40928e10801b00346ed817b1d4900360a981811bb1001e39481b8800702546e78e75020239440078e6d010a39dc092800304f639ac01a8e7109720342001c0951b9e003c73680851cee069c73a81250202394400180070eda1dc4334883720c6085473584b9006a39c2001c0951b9e003c73680851cee39d409281011ca2000c00680131c0639bc05984b91ce20ef473980c10186) (ReplayFast.packedGroup 6 0x15041818c7e80cb000409c8143136228144ff8fa100be278a029c9a1140a162c51d405182720002022c13f000100e639f8000805b01dc000401b82ba000200bcd45000100560a08000801300a401281ee800300b40488039002a06ac01681b30012000406281db04ae0074290801b014209c41284015802e0074005871d0029005e0d5801d037e011400b8252808b00b40d982870171005e290830f003a002412b802d0366005c30882d1180d005e02a8001018a005c00a81d9023200b40d980090002076c12b801d02ae094201ec70b00061bac0ca81a11ba100b63a0873303fa00b40da403980020222016c00904ae00b41288d0d017100b600a802d00720ba41818001018a21fc32184708073005415282c6805b002412b400d801a37740b28ea68043376c7568125001a4d5c757401581720004062801505ae1d1a00ac021000203143a3801506060c2411f876f03c500560fe81b50a8200b401087470bf206d400a80390fd61fb478c8f250e4a1c8c32186c5011618444638714807300240e2402d802a0a9401681fd036a0c0c1a487eb1e320004062854100ea1c9412886430146087a016c021035e06c401a812a804300540048001018a0974010803503fa095c0df80f101720c0c01681cd03aa00e407481ee8073150401c803d083e10848bf9186807b00c472c403980121c0401884d104f2395a016c1711d260144210802d1c4900860fe825d0606005400483470fd6095c78f830300120004062803d01e202e449882ae803700240a4401580ca002600080c5026e00040628015001200fc03380990036008400080c5012606ac00a82a5061e01ba010c001018a019c10b80bc8037000406280150012024c0d5830f007e019c04c82a5117a1da41a581fc80130b1400440158002031400a81b305ae00840298045004200040628009026e06f40af8095003600fc0da8001018a08fc0338099026206ac07f80a7017a08ec0ba80d7007207243ea88b511721d7c3e58274814f0004062806704a202e46398252812b011400080c5004200240de815f026e0004062823f007e019c04c81fd00020314037c03f00ce029a022c0210002031400a81b305ae014c0228001018a006c04981ab061e04dc01f806700de08ec11c82410b320362037c001018a01bc09b801b00ce02541478e80812b0004062806720060942037c001018a006c04981ab061e04dc01f8067029605840a38109214e1fac78c87d50199014e01a80270255011600080c5026e006c12e40218002031409b801b0042097402980451d29014e00080c5002a06cc16b8e92808b00040628015036617dc0a981810032375400080c5002a06cc16b80090d161bfc2f380450d72014c67980bf0f9d014e0148ec8808b1754014806e8043000406280150bf206ca004c001018a04c40d58015036604dc0338733013207f412880f103ca49bc12340018042011412b801b007e06d40df80ab03fa000416081e5052e1ce42a780cb05750006000866d008a095c00d803f036a07f40df805507d6076c04a80090356079405c80530ad101162cf80218e82000605c800104ae06cc0108f330369008639b8090800300fc048800102660aa411a801b037e02e40d981b5202e22d4792804508f6015429481ab00423cda052c53b06fa077c261409f9c5e02c475a409d9c2e02c4720407b824a04746ed40799bbe3abc0c08eb880e306040a980191bc501be765809b1d9101ae035806f1b06049462c406f83020474630406b80f63172032c26304ee080201cc0a901ae194c05e401b807e006c547800b007201c40338989018a0b04049806f0356094c032806a80e300e403882bb018901c605c81fd0072094c1288c7301e100e63a3801b0072031402a8a8b0d66118c319807d16661f3c15f80f5030900e63a380ab00aa05343198093063201fc0388078803700fc00d80390e8d013629e83231e1a45a201cc133003606cc00a81ab0e6e013416080db018a36740c8816d0f22041c78c809e8037006c05980448037006c01c809d00ce026405981ab061e029415280a703f9029607a80390306027411680b30672041486390d7046200d42e7802701c602946c980b50df60a6205ac2d7025502ce09981310139029e1a587eb1e3206d405c87d504a1027e06e820a813b0b040f281fd044e006c0da86b106dd006e38e801a812704d41228135013a059c001809302d1027609a8055012b04cc0fe803f00ba1d1c5648251060e02e2049c21b03c9024601f8746811f1c04046c1f10385022e34980df0365021e0438ed91bca05ec7694087810e06340a88ede810f37ac0968df081071bfc661407b9afe04846c840778aca00da03ac3030b3101ce09f899280d33bc477b81731dc501662b8836d07d101160d58045044d015e0ce8918809b0b04022d28b03c9002e3a18001801606fc0008253017207543a080430c3a011412b804d018a04f40d5879b2415013612b8253008618741868f150039011630e813300f606ac8f480c4807304dc160400b8172002c18882b5045a0b0409e80a1026e06ac1288257193a31b2005c01d03ca02e40008253001622e4441803904a20284062874100861874323905880730cb469980c5027a02340d5400b80020794129806901721f5412881d50a7608743a0803880030c4c05c81d500aa)))) (q (q (ReplayFast.packedGroup 6 0x1c02980090255001e02980990e1600a401b8007002e007400587390066423c017911b005a184420680390086015c04d89191162244a016c0390132010c02b900d04e6036425d81251cc9005e385802900b1001e01480530e1600dc0038701002e43ec6b94021805200da00bc0a11985001e029803900ce02840038017013e000a00bc043003a274401d89d6800f0264385804f00b1001604c81448007008c0558007000a0084039812b00e2165403385eb0006004c0138145000e001401080730256008c055805f0006004c6be8017020a025460a802d0e7203dc6bb402d89561202009c12b00e2064c858803c8007001c002802100e604ac01180ab0006365439c40038062001401c8021000e01cc095807100461c2c6be80ab007e00b43f78667025601c40c980030026355485a402d832642c4001402780fe0372011c039008e019c01c8919003a244c01d89208043014c003800500e204ac97b8007000a04ac03a8007000a0032003c039004202540c9802d009e001c0118025025e009c175875d010e04140028667008a0f441b4836b01ca102424084d1016e1c0403c877e808b35dc37f8064805b0144010c039032600840458007010e001401683d106d2010c02380250902032c02f8103008a0234179804901663282024c0df00ee10246d68d2a805b008400286ff004a011c0324021800a00840128d768043064c0458067009200b40028193010e0f441b5802509a2030c27991e701e600140c98087004e001c011802107a100b60028193010e0f440038023017e416c0a2802723c2008685886771b8d001e01c804700de029c0c98005005a021c027802700460dac10f80251b1a3234003873900420232003c21f06d63634002805f032602842688007108e05148f3841500fe42c40f7877e80430084924406f80de0ccc0538193000a013c013802306d6024410f8025191a07dc268800a814f064c0028087005a0f440c9808a805b021c053802c810f021c039804e814f0f34045c099009d00b6045802d00462a5a045c591082617cc8674065811a1ce2016cd8d191a0192009cd770e7212b4046400380064c3410781a11bb212e46e54005805a001400983bf05ce029a03ec07708110016016807d000a14240c98073078202fc115407d800a00d4014803c802700a4009407b80ee034a009c509000b064c06490b101d601f4206802d017601ec85a824d167a0dac01a800501d201e4017808b23c200e401f80130ccd022e04886f10116199a074c0730b9203a2075c193019242c4016836b00e60e2406ec05f0af60c6c9bb40c9832600b4039909f017701cc02f85c3077e165c2bd83e70aba142c05d407b8052075a03cc57b0fde05aa016c1930132013c03c802d006a064c01485c30192165c01e4079832601ec01480dd080601e206ec0dd00a603a634980e581be010a06ec035005203742d1913e81bb423c05080350052359c1ba80dd0f7647ec62740e19d5a0d7475b407b8072341203cc07b00f1035e9de836b002101c61e98070813b02746e1407b80f637740908eac81a7017c9de857b07ce126a067c0330255032e005814480b300dc02c812a813f00cc0f9409b801e0a4c61080cd097602b46e64069813e3782000c029007202640008057819e015c02140018132009402a803f01ae12ac00080c309a20074027804301360dd48aa84f30e02064c0138f6100d240f4065866f0c8a034a06bc0990e72021406b85c70b9e008c07040d781321ce401f804f0046009c0708f9301ad03860708ee51de612e473340e18086007410f88a881af010c04c8739010a1bfc06b86612042199c306896281af01a4065866f01ae3b8425c8e64808b011439c40dd87ce0e2c2bd40db871a15bc1ba40d981b23bec0928dfa81b304740c08dfe80430cdc0fb400d801a0082064c0390bf9026601c8046810f0b5c0234059913a0dc463c801108f6028404c806b0a1a01641b9401980320322038c08700e2021c06c8de7024e37b206cc08702ca062476a40078142140c8d3860b000e133206bd00d0ce619c477e40198032047406b401981b2054c00c8ed681b33b6c0968ee081af03240b981e71da5034e7468e4d1d9a1e3473240cf836e078449040b186a2065c05780b11b6e36bc0cc8db0819b38d40928dbe8197032c0668ef302e63b92066c11d02c63baa065ceff1dda054c77c40c981923b6476a81631db903260648edf029e3bba064c127030e3ba2000d36700010316111800081871d3c00040c18246000205ec1a5000102ee7bf8000817332d400040b5908a0002059c1c1000102a69af8000814f3e1400040a386c60002050c547000102662918000812b152c0004093826a0002048c7450001022e39e8000811304ec000407388b60002033c7430001018e293800080bf14940004047808e010a029c5650001011e01f800102860004023805300ce03c4039805f027e018a039c001027e022202fc00100e6011e000805300ce03c40378047137a28ec02f882913dd011e037830f01e2014c03380470c3a3c3c00089b700be27a2023c647061e1484603920b008e26da044c00100be263a041cd612272095203bc561000101b6017806c80eb00042a3808280df050c0004065800214942df808080a70004078813f028604e4032806f137a1514029406f8216) (q (ReplayFast.packedGroup 5 0x14c0318013000200a4007847b008a3cd4386400180a60002009c011007e014c009911b0003000400d4013800e027c009870d0052036c24a800e8017040c03180270016007c011802106d60ffc1c4838701ae01ec02b806f0d421c32010c0530042009a00fc027003e008e0148046803f008c152834f0fd63c641a2800d00a6002438087070016009c01f801f0592039c016840d007100b6054803505b9008e152834f0fd63c64006805300121c1c0138345058a3fbc01c802906d600cc05a90e3006a00fc01780230059002e0298031001500ce18b8063013201fc20090b1011609ba018c03f00ce037a00fc50715de020c02e400b804e00fc029801f0ade0dac00580de803f007c081857b007a0da41c3807a804f00340298345025600641b58031001241ac061808709a2140c37c86e5004e00cc04c840d00960314108826d008100ce26886c5018612ac01f84f3009e190401980651d5e3ab40248ea480670d1400e8d29012d00c6006809100661b14181804d0039009600a8043000a003437f802500621344019c08d012100c61c38091001a1bfc385803f00a6038400e830300a20c8c29e916f0fd63c64392864300b1009600a8043000a003437f8053013e004c01480150086001400680530dfe027c01284ab00261c1438580350f7100969ab8013810a1344048400d8026014c019800d004a006a006c025006601c437f80110206018c006809b25ed0036019800c80270d14009401f8b92037a009c0730026007a015c073003f0094067401380e61c2c37f87050bf6017c1df83cd002612ac043800300621ee402889d6802717ec07e805f079a0efc382870b00e600ac018808100d2007c08a809900fe456404e80131399017e039802500660f4a02cc035053e01b40d18b9b17ce01e4574400f806e01ac04f807700fa023c1f3802f001e0254066805904e6172402f407780ee325a011c0b1004501a603480228133026482d409d813a008a04fc19d0045026e03b80c680730264115400b8072002a00fc01f0045025661080228123026439c408f80ee102a045c07705dd021e03b92b6810306a40114079a502008a03acd9d004501be03b869c80b7016c011406180c2008a033c0390af10196057802280bf00e43304059815a008a02bc0770a1901462228022808700e402140158072010c002801501320d4c00e400580ce0012027c0390cfe056c00c4017858a005a016c18b005901260688172808f01cc0bc4045898e460a00cc3d1003100f602f855c805b00e44ef40178a420a8a005c05f01010026003838703dd001e04c870b000e014c09580090e72009404740098e16) (ReplayFast.packedGroup 3 0x25ec4e8400d8002002c08d80a30086000404480910016041400688490322018402d811f0a4201d407f853b11a227a451e831508e6035400988b5116e3c9456e881103d61d8c9058f37144a0f8430c86ab0149004e00e871d0faa0be457b89fe801b010c03a80010112024400587910f323c644578f37003a27a43c080ee80170034005400f9a5e02e438280bc801b007401d8042801700040498055003a010c4d08323060245bc3f587ed1e321e4c792807513de002c50c80171516275c041922b0005002e3c98191022e0016029810c800301540028043002a014c0128001006e00a400c40018016001c008800d007e))) (q (ReplayFast.packedGroup 2 0x3041f38d5e800f001c02a800f012602240718013808628f49458075142627a4276922b0026000c0af89d0802700740218a3d144a4a2c80b8a13116a414c136400f8236028a006c00f0df234ba002c00b0002046c051800d008600040058089012201d402a801d007e27a400288b505f21f5435989ff0006) (q (ReplayFast.packedGroup 1 0x38c008811f2456000c00485fb13a100260158009002500460068001011248040c887911e320074021801301de405c15c8a24800f01540828011000e) (ReplayFast.packedGroup 0 0x1600040448a3b001600040498089000a003c02a8007001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37538 : (runProg 6 (evenMask 217) (s37538,get4 s37538 0) p37538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h24 h62 h64 h67 h76 h80 h88 h103 h108 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37538 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1148,(R (R Z4969 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1957,Z5743,Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R (R Z6889 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3827,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1374,Z5061,Z1374,Z1374⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6074 u108 108),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u128 Z2868 128),(R (R Z7567 u24 24) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4561,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5287 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z6418,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z969,Z4875,Z969,Z969⟩,⟨(R Z1788 u3 3),(R Z5482 u103 103),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u49 Z2524 49),(R Z6604 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3393⟩⟩,⟨⟨⟨Z61,Z3679,Z61,Z61⟩,⟨(R Z1198 u88 88),(R (R Z4987 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1984,Z5807,Z1984,Z1984⟩,⟨(R u62 Z2751 62),(R (R Z7095 u24 24) u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u67 Z331 67),Z3868,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1411,Z5123,Z1411,Z1411⟩,⟨(R Z2184 u108 108),(R (R Z6186 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2933 113),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4747 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),Z5326,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6462 u24 24) u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z1003,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1003,Z1003⟩,⟨Z1827,Z5531,Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z6656,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3465⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3732,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1321,(R (R Z5007 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2038,Z5938,Z2038,Z2038⟩,⟨(R Z2786 u126 126),(R (R Z7230 u24 24) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z392,(R (R Z4051 u12 12) u76 76),Z392,Z392⟩,⟨Z1450,Z5179,Z1450,Z1450⟩,⟨Z2209,(R (R Z6248 u24 24) u88 88),Z2209,Z2209⟩,⟨Z2992,(R (R Z7674 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z819 80),Z4793,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1595 93),Z5366,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2396 45),Z6498,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨Z1039,(R (R Z4931 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1848,Z5580,Z1848,Z1848⟩,⟨(R u113 Z2603 113),Z6742,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3527⟩⟩,⟨⟨⟨Z258,Z3773,Z258,Z258⟩,⟨Z1350,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1350,Z1350⟩,⟨Z2071,Z6006,Z2071,Z2071⟩,⟨(R Z2834 u103 103),Z7362,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),(R (R Z4093 u12 12) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨(R u93 Z1487 93),Z5241,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6362,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z3031 124),Z7770,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z922,Z4842,Z922,Z922⟩,⟨Z1723,Z5397,Z1723,Z1723⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6548,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3331⟩,⟨⟨Z1114,(R (R Z4951 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u45 Z1885 45),Z5679,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2652 u60 60),(R (R Z6826 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1167,(R (R Z4973 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1967,(R Z5762 u103 103),Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3832,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1380,Z5076,Z1380,Z1380⟩,⟨Z2146,Z6106,Z2146,Z2146⟩,⟨(R u128 Z2874 128),(R (R Z7573 u24 24) u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4735 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5298,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2325 109),Z6428,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u67 Z979 67),Z4885,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u67 Z1801 67),Z5493,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u49 Z2529 49),Z6618,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3688,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u29 Z1255 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1998,(R Z5822 u103 103),Z1998,Z1998⟩,⟨Z2763,(R (R Z7110 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3876,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1415,Z5143,Z1415,Z1415⟩,⟨(R Z2188 u108 108),Z6200,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2946,(R (R Z7654 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z756 80),Z4764,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1566 29),Z5340,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2360 109),(R (R Z6470 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z1014 u24 24),(R (R Z4917 u12 12) u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1831,Z5541,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z6680,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3741,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1329,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1329,Z1329⟩,⟨Z2042,Z5968,Z2042,Z2042⟩,⟨Z2796,Z7249,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4069 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1460 u76 76),Z5193,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2232,Z6262,Z2232,Z2232⟩,⟨Z3012,Z7688,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4802,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5374 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2411 109),(R Z6508 u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3317⟩,⟨⟨(R u29 Z1044 29),(R (R Z4937 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z5598,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6756,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3536⟩⟩,⟨⟨⟨Z263,Z3794,Z263,Z263⟩,⟨Z1355,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1355,Z1355⟩,⟨(R Z2077 u103 103),Z6020,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2838 u103 103),Z7375,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z512,(R (R Z4101 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1491 93),(R Z5250 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2301 45),(R Z6376 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3035 124),(R Z7776 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z931 u81 81),Z4850,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1749,Z5404,Z1749,Z1749⟩,⟨(R u49 Z2492 49),Z6570,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3339⟩,⟨⟨(R Z1119 u24 24),(R (R Z4955 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z5688,(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨Z2660,Z6842,Z2660,Z2660⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1172 u24 24),(R (R Z4979 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1972,Z5779,Z1972,Z1972⟩,⟨Z2734,Z7010,Z2734,Z2734⟩⟩,⟨⟨Z309,Z3850,Z309,Z309⟩,⟨Z1400,Z5083,Z1400,Z1400⟩,⟨Z2156,Z6134,Z2156,Z2156⟩,⟨(R u128 Z2883 128),(R (R Z7634 u24 24) u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4739 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1527 93),Z5306,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6442,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z984 u81 81),(R (R Z4905 u12 12) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1819,Z5505,Z1819,Z1819⟩,⟨(R u113 Z2549 113),(R Z6630 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3706,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u93 Z1293 93),(R (R Z4997 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2002,(R Z5828 u103 103),Z2002,Z2002⟩,⟨Z2773,(R (R Z7116 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨(R (R Z1437 u12 12) u60 60),Z5160,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2193,Z6216,Z2193,Z2193⟩,⟨(R u62 Z2965 62),(R (R Z7662 u24 24) u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u80 Z805 80),Z4775,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1580 93),Z5347,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,(R (R Z6476 u24 24) u88 88),Z2382,Z2382⟩,Z3263⟩,⟨⟨Z1024,(R (R Z4923 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1835,Z5554,Z1835,Z1835⟩,⟨(R u49 Z2586 49),Z6718,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3761,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R (R Z5017 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2047,(R (R Z5984 u24 24) u88 88),Z2047,Z2047⟩,⟨Z2804,(R (R Z7308 u24 24) u88 88),Z2804,Z2804⟩⟩,⟨⟨Z459,(R (R Z4077 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1473 29),Z5202,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2239 u108 108),Z6276,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3018,Z7708,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4816,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5378,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2424 109),Z6528,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3321⟩,⟨⟨(R u93 Z1070 93),(R (R Z4941 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),Z5610,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2617 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3559⟩⟩,⟨⟨⟨Z268,Z3810,Z268,Z268⟩,⟨Z1359,(R (R Z5041 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨Z2843,(R (R Z7503 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R Z533 u3 3) u12 12),(R (R Z4117 u12 12) u76 76),(R (R Z533 u3 3) u12 12),(R (R Z533 u3 3) u12 12)⟩,⟨(R u93 Z1495 93),(R Z5260 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),(R (R Z6401 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3043,(R Z7798 u108 108),Z3043,Z3043⟩⟩,⟨⟨Z936,Z4859,Z936,Z936⟩,⟨(R (R Z1760 u66 66) u97 97),Z5414,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2507 113),Z6578,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3355⟩,⟨⟨Z1139,(R (R Z4959 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1937,Z5720,Z1937,Z1937⟩,⟨Z2666,(R Z6856 u108 108),Z2666,Z2666⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1193,Z1193⟩,⟨Z1976,(R Z5791 u103 103),Z1976,Z1976⟩,⟨(R u62 Z2745 62),(R (R Z7056 u24 24) u88 88),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z316,Z3856,Z316,Z316⟩,⟨Z1407,Z5097,Z1407,Z1407⟩,⟨Z2179,Z6178,Z2179,Z2179⟩,⟨(R u49 Z2907 49),(R (R Z7638 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z722,(R (R (R Z4743 u12 12) u76 76) u103 103),Z722,Z722⟩,⟨(R u93 Z1534 93),(R Z5319 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6454 u24 24) u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z993,(R (R Z4909 u12 12) u76 76),Z993,Z993⟩,⟨Z1823,Z5521,Z1823,Z1823⟩,⟨(R u113 Z2553 113),(R Z6640 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3458⟩⟩,⟨⟨⟨Z141,Z3725,Z141,Z141⟩,⟨Z1311,(R (R Z5003 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2034,Z5853,Z2034,Z2034⟩,⟨(R Z2782 u126 126),Z7150,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3884,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u124 Z1443 124),(R Z5167 u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2198,Z6240,Z2198,Z2198⟩,⟨Z2982,(R (R (R Z7667 u24 24) u88 88) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z812 80),Z4783,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1591 93),Z5357,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R (R Z6484 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 Z3298 128)⟩,⟨⟨Z1035,(R (R Z4927 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1840,(R Z5562 u103 103),Z1840,Z1840⟩,⟨(R u49 Z2590 49),Z6734,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3506⟩⟩,⟨⟨⟨Z247,Z3765,Z247,Z247⟩,⟨Z1345,(R (R Z5023 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2053,Z5998,Z2053,Z2053⟩,⟨Z2820,(R (R Z7335 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z477,(R (R Z4085 u12 12) u76 76),Z477,Z477⟩,⟨(R (R u29 Z1483 29) u61 61),Z5225,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2247,Z6288,Z2247,Z2247⟩,⟨(R u124 Z3026 124),(R Z7741 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z894,Z4826,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5386,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6540,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3326⟩,⟨⟨Z1095,(R (R Z4945 u12 12) u76 76),Z1095,Z1095⟩,⟨(R Z1869 u108 108),Z5616,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2647,(R (R Z6820 u24 24) u88 88),Z2647,Z2647⟩,Z3575⟩⟩,⟨⟨⟨Z287,Z3821,Z287,Z287⟩,⟨Z1367,(R (R Z5047 u12 12) u76 76),Z1367,Z1367⟩,⟨Z2107,(R (R Z6056 u24 24) u88 88),Z2107,Z2107⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7507 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z4369,Z557,Z557⟩,⟨(R u93 Z1499 93),(R Z5277 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6410,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7804,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z959 u3 3),Z4864,(R Z959 u3 3),(R Z959 u3 3)⟩,⟨Z1765,(R Z5456 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6588,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3373⟩,⟨⟨(R Z1144 u88 88),(R (R Z4965 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1951,(R Z5728 u103 103),Z1951,Z1951⟩,⟨(R u124 Z2672 124),Z6860,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1160,(R (R Z4970 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1962,Z5746,Z1962,Z1962⟩,⟨(R u49 Z2693 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3829,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1375,Z5068,Z1375,Z1375⟩,⟨Z2136,(R Z6076 u108 108),Z2136,Z2136⟩,⟨Z2869,(R (R Z7570 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4627 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5288 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2322 109),Z6420,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u67 Z970 67),(R Z4878 u103 103),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R Z1789 u3 3),(R Z5483 u103 103),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u49 Z2525 49),Z6606,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3680,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R Z1199 u88 88),(R (R Z4990 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1987,Z5810,Z1987,Z1987⟩,⟨(R u62 Z2752 62),Z7101,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u67 Z332 67),Z3873,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1412,Z5127,Z1412,Z1412⟩,⟨(R Z2185 u108 108),(R (R Z6188 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z7646 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4750 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),Z5330,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2356 109),(R (R Z6464 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z1004,(R (R Z4914 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1828,Z5533,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6660,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3467⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z3733,(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1322,(R (R Z5008 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2039,Z5942,Z2039,Z2039⟩,⟨Z2787,(R (R (R Z7231 u24 24) u88 88) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4055 u12 12) u76 76),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u124 Z1452 124),Z5183,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2210,Z6252,Z2210,Z2210⟩,⟨(R Z2997 u126 126),(R (R Z7678 u24 24) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u80 Z823 80),Z4794,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1604,Z5367,Z1604,Z1604⟩,⟨(R u45 Z2397 45),Z6500,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R Z1040 u88 88),(R (R Z4932 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1850,Z5588,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z6752 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3528⟩⟩,⟨⟨⟨Z259,Z3774,Z259,Z259⟩,⟨Z1351,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1351,Z1351⟩,⟨Z2072,Z6008,Z2072,Z2072⟩,⟨Z2835,(R Z7370 u108 108),Z2835,Z2835⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u76 76),(R (R Z4095 u12 12) u76 76),(R (R (R Z507 u66 66) u73 73) u76 76),(R (R (R Z507 u66 66) u73 73) u76 76)⟩,⟨(R u93 Z1488 93),Z5242,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6366,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z3032 124),Z7771,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z924,Z4843,Z924,Z924⟩,⟨Z1733,Z5398,Z1733,Z1733⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6556,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3333⟩,⟨⟨(R Z1116 u24 24),(R (R Z4952 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z1886 45),(R Z5681 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2653 u60 60),Z6839,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3649,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1169 u24 24),(R (R Z4974 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1968,(R Z5763 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2719 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z3843,Z300,Z300⟩,⟨Z1381,Z5078,Z1381,Z1381⟩,⟨Z2150,Z6114,Z2150,Z2150⟩,⟨(R u128 Z2877 128),(R (R Z7576 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4736 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),Z5299,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6434,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z980,Z4894,Z980,Z980⟩,⟨(R u67 Z1811 67),Z5495,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u49 Z2530 49),Z6620,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3689,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1278,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1278,Z1278⟩,⟨Z1999,(R Z5823 u103 103),Z1999,Z1999⟩,⟨Z2764,(R (R (R Z7111 u24 24) u88 88) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z353,Z3877,Z353,Z353⟩,⟨Z1418,Z5151,Z1418,Z1418⟩,⟨Z2189,(R Z6208 u108 108),Z2189,Z2189⟩,⟨(R u62 Z2952 62),(R (R Z7658 u24 24) u88 88),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u80 Z757 80),Z4767,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1567 29),Z5341,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),(R (R Z6472 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u128 Z3243 128)⟩,⟨⟨Z1018,(R (R Z4920 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1832,(R Z5543 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z6692,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3756,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1330,(R (R Z5014 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨Z2797,Z7257,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4071 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1468 29),Z5194,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2236 u108 108),(R Z6266 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3015,Z7699,Z3015,Z3015⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R Z4805 u103 103),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5375,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2412 109),Z6512,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3318⟩,⟨⟨(R u29 Z1056 29),(R (R Z4938 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1857,Z5599,Z1857,Z1857⟩,⟨(R u113 Z2614 113),(R (R Z6767 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3540⟩⟩,⟨⟨⟨Z264,Z3797,Z264,Z264⟩,⟨Z1356,(R (R Z5036 u12 12) u76 76),Z1356,Z1356⟩,⟨(R Z2080 u103 103),Z6030,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2839 u103 103),(R (R Z7489 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z524,(R (R Z4103 u12 12) u76 76),Z524,Z524⟩,⟨(R u93 Z1492 93),Z5252,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z6388,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3037,(R Z7778 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z4851 u103 103),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1750,Z5407,Z1750,Z1750⟩,⟨(R u49 Z2499 49),Z6572,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3341⟩,⟨⟨(R Z1121 u24 24),(R (R Z4956 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1924,Z5698,Z1924,Z1924⟩,⟨(R u124 Z2662 124),Z6848,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u24 24),(R (R Z4980 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1973,Z5782,Z1973,Z1973⟩,⟨(R u62 Z2736 62),Z7011,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z310,Z3852,Z310,Z310⟩,⟨Z1402,Z5084,Z1402,Z1402⟩,⟨Z2159,Z6136,Z2159,Z2159⟩,⟨(R Z2889 u88 88),(R (R Z7635 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4740 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1528 93),Z5309,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6444,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z989,(R (R Z4906 u12 12) u76 76),Z989,Z989⟩,⟨Z1820,Z5509,Z1820,Z1820⟩,⟨(R u113 Z2550 113),(R Z6632 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3710,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R Z4998 u12 12) u76 76),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2030,(R Z5831 u103 103),Z2030,Z2030⟩,⟨Z2776,(R Z7145 u108 108),Z2776,Z2776⟩⟩,⟨⟨Z366,Z3881,Z366,Z366⟩,⟨(R (R Z1438 u12 12) u60 60),Z5164,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2194,Z6224,Z2194,Z2194⟩,⟨(R Z2970 u60 60),(R (R Z7663 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4776 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1581 93),Z5351,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R (R Z6478 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z1029,(R (R Z4924 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1836,Z5558,Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R (R Z6719 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3762,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1342,(R (R Z5020 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2048,Z5988,Z2048,Z2048⟩,⟨Z2807,(R (R Z7320 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨Z465,(R (R Z4079 u12 12) u76 76),Z465,Z465⟩,⟨(R u29 Z1474 29),Z5203,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2240 u108 108),Z6278,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3019,Z7733,Z3019,Z3019⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4818 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5381,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2435,Z6534,Z2435,Z2435⟩,Z3323⟩,⟨⟨(R u93 Z1077 93),(R (R Z4942 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1866 u108 108),Z5611,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2626,Z6810,Z2626,Z2626⟩,Z3564⟩⟩,⟨⟨⟨Z270,Z3811,Z270,Z270⟩,⟨Z1360,(R (R Z5042 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u45 Z2084 45),Z6046,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,(R (R Z7504 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R (R Z536 u3 3) u12 12),(R (R Z4119 u12 12) u76 76),(R (R Z536 u3 3) u12 12),(R (R Z536 u3 3) u12 12)⟩,⟨(R u93 Z1496 93),Z5262,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R (R Z6402 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,(R Z7799 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z941,(R Z4860 u103 103),Z941,Z941⟩,⟨(R (R Z1761 u66 66) u97 97),Z5426,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2508 113),Z6580,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩,⟨⟨Z1140,(R (R Z4960 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1940,(R Z5725 u103 103),Z1940,Z1940⟩,⟨(R u124 Z2668 124),Z6857,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1195 u88 88),(R (R Z4984 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1978,(R Z5792 u103 103),Z1978,Z1978⟩,⟨(R u62 Z2748 62),Z7082,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z320,Z3857,Z320,Z320⟩,⟨Z1408,Z5110,Z1408,Z1408⟩,⟨Z2180,Z6180,Z2180,Z2180⟩,⟨(R u113 Z2921 113),(R (R Z7639 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,(R (R Z4744 u12 12) u76 76),Z724,Z724⟩,⟨Z1553,Z5321,Z1553,Z1553⟩,⟨(R u45 Z2336 45),(R (R Z6456 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z997,(R (R Z4910 u12 12) u76 76),Z997,Z997⟩,⟨Z1824,(R Z5524 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R Z6644 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3460⟩⟩,⟨⟨⟨Z160,Z3726,Z160,Z160⟩,⟨Z1315,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1315,Z1315⟩,⟨Z2035,Z5865,Z2035,Z2035⟩,⟨Z2783,(R (R Z7203 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u80 Z381 80),Z3885,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1444,(R Z5171 u103 103),Z1444,Z1444⟩,⟨Z2199,Z6242,Z2199,Z2199⟩,⟨(R u124 Z2986 124),(R (R (R Z7670 u24 24) u88 88) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4785,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1592 93),Z5358,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2393 45),(R (R Z6486 u24 24) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z1036 u88 88),(R (R Z4928 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1844,(R Z5565 u103 103),Z1844,Z1844⟩,⟨(R u49 Z2591 49),Z6735,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3512⟩⟩,⟨⟨⟨Z249,Z3767,Z249,Z249⟩,⟨Z1347,(R (R Z5024 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2067,Z6000,Z2067,Z2067⟩,⟨Z2822,(R (R (R Z7336 u24 24) u88 88) u108 108),Z2822,Z2822⟩⟩,⟨⟨Z478,(R (R Z4087 u12 12) u76 76),Z478,Z478⟩,⟨(R u93 Z1484 93),(R Z5227 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2253,(R (R Z6354 u24 24) u88 88),Z2253,Z2253⟩,⟨(R u124 Z3028 124),Z7742,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z906,Z4827,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5391 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6542 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3327⟩,⟨⟨Z1101,(R (R Z4946 u12 12) u76 76),Z1101,Z1101⟩,⟨(R Z1870 u108 108),(R Z5627 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2649 u60 60),(R (R Z6821 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3581⟩⟩,⟨⟨⟨Z288,Z3823,Z288,Z288⟩,⟨Z1368,(R (R Z5050 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u109 Z2110 109),Z6058,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7508 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u67 Z558 67),Z4449,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1500,Z5279,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6412,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3080 124),Z7806,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z960 u3 3),(R Z4868 u103 103),(R Z960 u3 3),(R Z960 u3 3)⟩,⟨Z1770,Z5457,Z1770,Z1770⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6592,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3380⟩,⟨⟨(R Z1145 u88 88),(R (R Z4966 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1953,(R Z5731 u103 103),Z1953,Z1953⟩,⟨(R u124 Z2674 124),Z6861,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1161,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1161,Z1161⟩,⟨Z1963,(R Z5753 u103 103),Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3830,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1376,Z5072,Z1376,Z1376⟩,⟨Z2139,Z6080,Z2139,Z2139⟩,⟨(R u128 Z2871 128),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4733 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5291 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R Z6422 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z971,(R Z4879 u103 103),Z971,Z971⟩,⟨Z1799,(R Z5487 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2526 49),Z6614,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3682,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1200,(R (R Z4991 u12 12) u76 76),Z1200,Z1200⟩,⟨Z1993,(R Z5818 u103 103),Z1993,Z1993⟩,⟨(R u62 Z2754 62),(R (R Z7107 u24 24) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨Z1413,Z5133,Z1413,Z1413⟩,⟨(R Z2186 u108 108),Z6192,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2939 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z750,Z4753,Z750,Z750⟩,⟨(R u29 Z1564 29),Z5335,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z1005,(R (R Z4915 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1829,Z5535,Z1829,Z1829⟩,⟨Z2574,Z6664,Z2574,Z2574⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z3735,(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨Z1323,(R (R Z5011 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2040,Z5956,Z2040,Z2040⟩,⟨Z2792,(R (R Z7233 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4065 u12 12) u76 76),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u124 Z1454 124),Z5186,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2211,Z6256,Z2211,Z2211⟩,⟨Z2999,(R (R Z7679 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4795,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1606,Z5368,Z1606,Z1606⟩,⟨(R u45 Z2398 45),Z6502,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z1041 u88 88),(R (R Z4933 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1851,(R Z5590 u103 103),Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z6754,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3531⟩⟩,⟨⟨⟨Z261,Z3787,Z261,Z261⟩,⟨Z1353,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1353,Z1353⟩,⟨Z2075,Z6012,Z2075,Z2075⟩,⟨(R Z2836 u103 103),Z7371,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z508 u73 73) u76 76),(R (R Z4097 u12 12) u76 76),(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨(R u93 Z1489 93),Z5246,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6368,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3033 124),Z7772,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z927,Z4844,Z927,Z927⟩,⟨Z1735,Z5399,Z1735,Z1735⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6560,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3335⟩,⟨⟨(R Z1117 u24 24),(R (R Z4953 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1894,(R Z5682 u103 103),Z1894,Z1894⟩,⟨(R Z2654 u60 60),Z6840,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1170 u24 24),(R (R Z4975 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1969,(R Z5764 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z302,Z3845,Z302,Z302⟩,⟨Z1382,(R Z5080 u103 103),Z1382,Z1382⟩,⟨Z2151,(R (R Z6122 u24 24) u88 88),Z2151,Z2151⟩,⟨Z2878,Z7606,Z2878,Z2878⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4737 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5302,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2328 109),Z6436,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u67 Z981 67),Z4897,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5499,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2531 49),Z6622,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3690,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u93 Z1281 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2000,(R Z5824 u103 103),Z2000,Z2000⟩,⟨Z2770,(R (R Z7112 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨Z1424,Z5152,Z1424,Z1424⟩,⟨Z2191,Z6210,Z2191,Z2191⟩,⟨(R u62 Z2953 62),(R (R (R Z7660 u24 24) u88 88) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u80 Z758 80),Z4770,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1568 29),Z5342,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),(R (R Z6473 u24 24) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 Z3244 128)⟩,⟨⟨Z1019,(R (R Z4921 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1833,Z5545,Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z6694,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3496⟩⟩,⟨⟨⟨Z186,Z3758,Z186,Z186⟩,⟨Z1335,(R (R Z5015 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2045,Z5980,Z2045,Z2045⟩,⟨Z2801,Z7266,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4073 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1470 29),Z5196,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2237 u108 108),(R Z6268 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3016,Z7706,Z3016,Z3016⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z4813,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5376,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2420 109),Z6516,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3319⟩,⟨⟨(R u29 Z1057 29),(R (R Z4939 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,(R Z5600 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z6771,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3542⟩⟩,⟨⟨⟨Z265,Z3799,Z265,Z265⟩,⟨Z1357,(R (R Z5037 u12 12) u76 76),Z1357,Z1357⟩,⟨(R Z2081 u103 103),Z6034,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2840,(R (R Z7501 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z525,(R (R Z4105 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1493 93),Z5253,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),Z6392,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3038,Z7783,Z3038,Z3038⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4852,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1755,Z5408,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z6574 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩,⟨⟨Z1127,(R (R Z4957 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1927,Z5701,Z1927,Z1927⟩,⟨(R u124 Z2663 124),(R Z6849 u108 108),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1187,(R (R Z4981 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1974,(R Z5789 u103 103),Z1974,Z1974⟩,⟨(R u62 Z2742 62),Z7014,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z314,Z3854,Z314,Z314⟩,⟨Z1403,Z5087,Z1403,Z1403⟩,⟨Z2170,Z6156,Z2170,Z2170⟩,⟨(R u49 Z2895 49),(R (R (R Z7636 u24 24) u88 88) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4741 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1531 93),Z5314,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6450 u24 24) u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z991,(R (R Z4907 u12 12) u76 76),Z991,Z991⟩,⟨Z1821,Z5510,Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R Z6636 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3716,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1307,(R (R Z5001 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2032,Z5843,Z2032,Z2032⟩,⟨Z2779,Z7146,Z2779,Z2779⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3882,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1440,(R Z5165 u103 103),Z1440,Z1440⟩,⟨Z2196,Z6228,Z2196,Z2196⟩,⟨(R u124 Z2975 124),(R (R Z7664 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4777,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1582 93),Z5353,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2384 45),(R (R Z6480 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z1030,(R (R Z4925 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1837,(R Z5560 u103 103),Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z6723,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3763,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1343,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1343,Z1343⟩,⟨Z2049,Z5992,Z2049,Z2049⟩,⟨Z2810,(R (R Z7332 u24 24) u88 88),Z2810,Z2810⟩⟩,⟨⟨Z466,(R (R Z4081 u12 12) u76 76),Z466,Z466⟩,⟨(R u29 Z1475 29),Z5207,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2241,Z6284,Z2241,Z2241⟩,⟨(R Z3021 u60 60),(R Z7734 u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4822,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5383,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R Z2456 u64 64),Z6536,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3324⟩,⟨⟨(R u93 Z1083 93),(R (R Z4943 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,Z5612,Z1867,Z1867⟩,⟨Z2628,(R (R Z6818 u24 24) u88 88),Z2628,Z2628⟩,Z3566⟩⟩,⟨⟨⟨Z271,Z3813,Z271,Z271⟩,⟨Z1362,(R (R Z5043 u12 12) u76 76),Z1362,Z1362⟩,⟨(R u45 Z2095 45),Z6052,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2852,(R (R (R Z7505 u24 24) u88 88) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u67 Z555 67),Z4265,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u93 Z1497 93),Z5263,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,(R Z7801 u108 108),Z3045,Z3045⟩⟩,⟨⟨Z943,Z4862,Z943,Z943⟩,⟨(R (R Z1762 u66 66) u97 97),Z5433,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2511 113),Z6584,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3359⟩,⟨⟨(R Z1142 u88 88),(R (R Z4961 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1945,(R Z5726 u103 103),Z1945,Z1945⟩,⟨(R u124 Z2669 124),Z6858,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),(R (R Z4985 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1980,(R Z5795 u103 103),Z1980,Z1980⟩,⟨(R u62 Z2749 62),(R (R Z7083 u24 24) u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z321 u3 3),Z3861,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1409,(R Z5119 u103 103),Z1409,Z1409⟩,⟨Z2182,Z6182,Z2182,Z2182⟩,⟨(R u113 Z2927 113),(R (R Z7641 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4745 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),Z5322,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6458 u24 24) u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3211⟩,⟨⟨Z998,(R (R Z4911 u12 12) u76 76),Z998,Z998⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨(R u113 Z2555 113),(R Z6646 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3462⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3729,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1316,(R (R Z5005 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2036,Z5890,Z2036,Z2036⟩,⟨(R Z2784 u126 126),(R (R Z7215 u24 24) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u80 Z384 80),Z3886,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u124 Z1446 124),Z5173,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2204,Z6244,Z2204,Z2204⟩,⟨(R u124 Z2987 124),(R (R (R Z7671 u24 24) u88 88) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z817 80),Z4787,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1593 93),Z5362,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2394 45),(R (R Z6488 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z1037 u88 88),(R (R (R Z4929 u12 12) u76 76) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1845,Z5567,Z1845,Z1845⟩,⟨Z2600,(R (R Z6736 u24 24) u88 88),Z2600,Z2600⟩,Z3521⟩⟩,⟨⟨⟨Z255,Z3769,Z255,Z255⟩,⟨Z1348,(R (R Z5025 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2068,(R Z6002 u108 108),Z2068,Z2068⟩,⟨Z2828,(R (R Z7339 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4089 u12 12) u76 76) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),Z5229,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R Z6356 u24 24) u88 88),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z3029 124),(R Z7748 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z907,Z4834,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5392 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6544 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3328⟩,⟨⟨Z1102,(R (R Z4947 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R Z2650 u60 60),(R (R (R Z6822 u24 24) u88 88) u108 108),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3585⟩⟩,⟨⟨⟨Z289,Z3824,Z289,Z289⟩,⟨Z1369,(R (R Z5053 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u109 Z2115 109),Z6060,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7509 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z561 u73 73) u76 76),Z4527,(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,⟨(R u29 Z1501 29),Z5284,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6414,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3082 124),(R Z7818 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z967,Z4869,Z967,Z967⟩,⟨Z1782,Z5459,Z1782,Z1782⟩,⟨Z2522,Z6594,Z2522,Z2522⟩,Z3382⟩,⟨⟨Z1146,(R (R Z4967 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1954,Z5733,Z1954,Z1954⟩,⟨Z2677,(R Z6863 u108 108),Z2677,Z2677⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1164,(R (R Z4972 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1966,Z5757,Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3831,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1378,Z5073,Z1378,Z1378⟩,⟨Z2140,Z6096,Z2140,Z2140⟩,⟨Z2872,(R (R Z7572 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z671,(R (R Z4734 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1506 29),Z5293,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),(R Z6424 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u67 Z972 67),(R Z4882 u103 103),(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u67 Z1800 67),Z5489,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u49 Z2527 49),Z6616,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3684,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1254,(R (R Z4992 u12 12) u76 76),Z1254,Z1254⟩,⟨Z1996,(R Z5819 u103 103),Z1996,Z1996⟩,⟨Z2757,(R (R Z7109 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u67 Z343 67),Z3875,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1414,Z5137,Z1414,Z1414⟩,⟨Z2187,Z6196,Z2187,Z2187⟩,⟨Z2942,(R (R (R Z7653 u24 24) u88 88) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z755 80),Z4763,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1565 29),Z5336,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3237 u61 61)⟩,⟨⟨Z1009,(R (R Z4916 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1830,Z5537,Z1830,Z1830⟩,⟨Z2575,Z6668,Z2575,Z2575⟩,Z3489⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3739,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1327,(R (R Z5012 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2041,Z5964,Z2041,Z2041⟩,⟨Z2795,Z7248,Z2795,Z2795⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4067 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u124 Z1457 124),Z5189,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2229,Z6258,Z2229,Z2229⟩,⟨Z3011,(R (R Z7680 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4798,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5373,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2409 109),Z6504,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u128 (R Z3314 u126 126) 128)⟩,⟨⟨Z1042,(R (R Z4936 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1854,Z5592,Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6755,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3533⟩⟩,⟨⟨⟨Z262,Z3793,Z262,Z262⟩,⟨Z1354,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1354,Z1354⟩,⟨Z2076,Z6016,Z2076,Z2076⟩,⟨(R Z2837 u103 103),Z7373,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R Z4099 u12 12) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R u93 Z1490 93),Z5249,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),(R Z6374 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3034 124),Z7774,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4849,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1736,Z5402,Z1736,Z1736⟩,⟨(R u49 Z2490 49),Z6564,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3337⟩,⟨⟨(R Z1118 u24 24),(R (R Z4954 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5686 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2659 124),(R Z6841 u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1171 u24 24),(R (R Z4978 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1971,Z5778,Z1971,Z1971⟩,⟨Z2731,(R Z7009 u108 108),Z2731,Z2731⟩⟩,⟨⟨Z308,Z3848,Z308,Z308⟩,⟨Z1386,Z5082,Z1386,Z1386⟩,⟨Z2152,(R (R Z6124 u24 24) u88 88),Z2152,Z2152⟩,⟨(R u128 Z2880 128),(R (R Z7633 u24 24) u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z696,(R (R Z4738 u12 12) u76 76),Z696,Z696⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5303,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2329,Z6440,Z2329,Z2329⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u67 Z982 67),(R (R Z4904 u12 12) u76 76),(R u67 Z982 67),(R u67 Z982 67)⟩,⟨Z1818,Z5502,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6624,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3704,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u93 Z1287 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2001,(R Z5827 u103 103),Z2001,Z2001⟩,⟨Z2772,(R (R Z7115 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z357,Z3879,Z357,Z357⟩,⟨(R Z1435 u60 60),Z5158,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2192,Z6212,Z2192,Z2192⟩,⟨(R u62 Z2964 62),(R (R Z7661 u24 24) u88 88),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z776,Z4771,Z776,Z776⟩,⟨(R u29 Z1569 29),Z5346,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2381 u126 126),(R (R Z6474 u24 24) u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩,(R u128 Z3246 128)⟩,⟨⟨Z1023,(R (R Z4922 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1834,Z5552,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z6717,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3759,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,⟨Z1336,(R (R Z5016 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2046,(R (R Z5982 u24 24) u88 88),Z2046,Z2046⟩,⟨Z2802,Z7268,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4075 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1471 29),Z5198,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2238 u108 108),Z6272,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3017,Z7707,Z3017,Z3017⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4815,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5377,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2421 109),Z6524,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3320⟩,⟨⟨Z1065,(R (R Z4940 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1863,Z5603,Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3543⟩⟩,⟨⟨⟨Z267,Z3800,Z267,Z267⟩,⟨Z1358,(R (R Z5038 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2082,Z6036,Z2082,Z2082⟩,⟨Z2841,(R (R Z7502 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z531,(R (R Z4107 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1494 93),Z5257,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6396,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3042,(R Z7797 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4855,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1759 u97 97),Z5411,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2506 113),(R Z6576 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩,⟨⟨Z1128,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1128,Z1128⟩,⟨Z1936,Z5716,Z1936,Z1936⟩,⟨(R u124 Z2665 124),Z6850,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3668,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,(R (R Z4982 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1975,(R Z5790 u103 103),Z1975,Z1975⟩,⟨(R u62 Z2743 62),(R (R Z7041 u24 24) u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z315,Z3855,Z315,Z315⟩,⟨Z1406,Z5096,Z1406,Z1406⟩,⟨Z2171,Z6172,Z2171,Z2171⟩,⟨(R u49 Z2901 49),(R (R Z7637 u24 24) u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4742 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1532 93),Z5315,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R (R Z6452 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z992,(R (R Z4908 u12 12) u76 76),Z992,Z992⟩,⟨Z1822,(R Z5513 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R Z6638 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3719,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1309,(R (R Z5002 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2033,Z5846,Z2033,Z2033⟩,⟨(R Z2781 u126 126),Z7148,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3883,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1441,(R Z5166 u103 103),Z1441,Z1441⟩,⟨Z2197,Z6238,Z2197,Z2197⟩,⟨(R u124 Z2976 124),(R (R Z7665 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z811 80),Z4780,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1590 93),(R Z5355 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),(R (R Z6482 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z1031,(R (R Z4926 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1838,(R Z5561 u103 103),Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6725,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3764,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1344,(R (R Z5022 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2050,Z5996,Z2050,Z2050⟩,⟨Z2817,(R (R Z7334 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z476,(R (R Z4083 u12 12) u76 76),Z476,Z476⟩,⟨(R u29 Z1477 29),Z5217,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2243,Z6286,Z2243,Z2243⟩,⟨(R Z3023 u60 60),Z7735,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z883,Z4825,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5385,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6538,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3325⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R (R Z4944 u12 12) u76 76) u103 103),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R Z1868 u108 108),Z5613,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2635,(R (R Z6819 u24 24) u88 88),Z2635,Z2635⟩,Z3572⟩⟩,⟨⟨⟨Z273,Z3820,Z273,Z273⟩,⟨Z1364,(R (R Z5046 u12 12) u76 76),Z1364,Z1364⟩,⟨(R u45 Z2096 45),(R (R Z6054 u24 24) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7506 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u67 Z556 67),Z4275,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u93 Z1498 93),Z5272,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6408,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,Z7803,Z3051,Z3051⟩⟩,⟨⟨Z954,Z4863,Z954,Z954⟩,⟨(R (R Z1763 u66 66) u97 97),Z5449,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2512 113),Z6586,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3372⟩,⟨⟨(R Z1143 u88 88),(R (R Z4962 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1948,(R Z5727 u103 103),Z1948,Z1948⟩,⟨(R u124 Z2671 124),Z6859,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3677,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1197 u88 88),(R (R Z4986 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1983,Z5797,Z1983,Z1983⟩,⟨Z2750,Z7089,Z2750,Z2750⟩⟩,⟨⟨(R Z323 u3 3),Z3866,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1410,Z5122,Z1410,Z1410⟩,⟨(R Z2183 u108 108),Z6184,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4746 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),Z5323,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),(R (R Z6460 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z999,(R (R Z4912 u12 12) u76 76),Z999,Z999⟩,⟨Z1826,Z5527,Z1826,Z1826⟩,⟨(R u113 Z2556 113),(R Z6648 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3464⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3730,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1317,(R (R Z5006 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2037,(R (R Z5906 u24 24) u88 88),Z2037,Z2037⟩,⟨(R Z2785 u126 126),(R (R Z7227 u24 24) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z3975 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u124 Z1448 124),Z5177,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2205,(R (R Z6246 u24 24) u88 88),Z2205,Z2205⟩,⟨(R u124 Z2988 124),(R (R Z7673 u24 24) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 Z818 80),(R Z4791 u103 103),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1594 93),Z5363,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2395 45),Z6496,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R Z1038 u88 88),(R (R Z4930 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1847,Z5577,Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6740,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3525⟩⟩,⟨⟨⟨Z256,Z3771,Z256,Z256⟩,⟨Z1349,(R (R Z5028 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2069,(R Z6004 u108 108),Z2069,Z2069⟩,⟨Z2831,(R (R Z7341 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨Z504,(R (R (R Z4091 u12 12) u76 76) u103 103),Z504,Z504⟩,⟨(R u93 Z1486 93),Z5230,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6360,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z3030 124),(R Z7769 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z920,Z4838,Z920,Z920⟩,⟨Z1712,(R Z5393 u103 103),Z1712,Z1712⟩,⟨(R u128 Z2469 128),Z6546,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3329⟩,⟨⟨Z1105,(R (R Z4948 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u45 Z1873 45),Z5675,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2651,(R (R Z6823 u24 24) u88 88),Z2651,Z2651⟩,Z3587⟩⟩,⟨⟨⟨Z293,Z3826,Z293,Z293⟩,⟨Z1370,Z5057,Z1370,Z1370⟩,⟨(R u109 Z2121 109),Z6066,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R (R Z7510 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4533,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5286 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6416,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7819 u108 108),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u67 Z968 67),Z4872,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1786,Z5476,Z1786,Z1786⟩,⟨(R u49 Z2523 49),(R Z6602 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3385⟩,⟨⟨(R Z1147 u88 88),(R (R Z4968 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,Z5734,Z1956,Z1956⟩,⟨Z2681,Z6872,Z2681,Z2681⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37538 ok37538)
