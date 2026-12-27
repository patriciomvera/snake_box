import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s33721 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457357) (lf 9003074047650059616292) (lf 286725)) (node (lf 125906229502117) (lf 112155286896656) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 123157516714038) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876131) (lf 738671711876317204) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 95668450738192) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 918839887301017624) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 138002669043792) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 1044936277747367992) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004497941) (lf 123155906060318) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 1080980469271134236) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 10403102742) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 8707745985290935238668) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846101) (lf 16107962435) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655861) (lf 1080976072298299436) (lf 3825655861) (lf 3825655861)) (node (lf 123709622493337) (lf 1130531061630828592) (lf 123709622493337) (lf 123709622493337)) (node (lf 3490077) (lf 134151425392676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3211609) (lf 7969822198936891752496) (lf 1597587)) (node (lf 127005338427527) (lf 6346382606463792283672) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115943860034904130) (lf 963882483328925772) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 882787999464062998) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049483) (lf 16107724816) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189316623) (lf 1008923974476415000) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 738675560435449868) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648378493627318318) (lf 1098987169857306694) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 117108257235077) (lf 123156979802158) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025198314593337380) (lf 864791194616905758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 16845766704) (lf 121510330671253) (lf 121510330671253)) (node (lf 1108019664322756792) (lf 134149948997646) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 972861642219094152) (lf 810733698323546128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516147) (lf 105564793798702) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 972885282054144068) (lf 1827027) (lf 1827027)) (node (lf 3457321) (lf 118759067680816) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 9076843016143592292400) (lf 11074183301)) (node (lf 1333096279248781348) (lf 7526983234382605828120) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 12027736542807803314182) (lf 131955757334600) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 15973023854) (lf 7449944167) (lf 7449944167))) (node (node (lf 17043571204103) (lf 774708756574732316) (lf 17043571204103) (lf 17043571204103)) (node (lf 105015240155279) (lf 7895981168451274506268) (lf 105015240155279) (lf 105015240155279)) (node (lf 13624729743) (lf 1098963530625744908) (lf 13624729743) (lf 13624729743)) (node (lf 132507057856689) (lf 5534689831825006821388) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 30238650327059) (lf 12885491779) (lf 30238650327059) (lf 30238650327059)) (node (lf 6936804533563976614036) (lf 1080976071358775326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 16510050422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293443) (lf 130851816718356) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663780156267462668) (lf 783720896249823248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 131956429144110) (lf 1400987) (lf 1400987)) (node (lf 761885) (lf 1130531063778312272) (lf 761885) (lf 761885)) (node (lf 3522869) (lf 135253084520516) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 9002983993249698086980) (lf 13355835527)) (node (lf 59926403964941) (lf 7895990173451506008088) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101460473106039095364) (lf 137998776729622) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15503777959) (lf 1062940780652232742) (lf 15503777959) (lf 15503777959))) (node (node (lf 1225005488064806924) (lf 123155771842588) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 3288702993) (lf 105563585839132) (lf 3288702993) (lf 3288702993)) (node (lf 132506252353741) (lf 1130485979774369812) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224480056519836713138) (lf 118756651761676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532435) (lf 117653516124227) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 819749695013699628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 882796796832153638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490065) (lf 101165136543766) (lf 3490065) (lf 3490065))) (node (node (lf 999903581552459926) (lf 954862082686615568) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 1008918478797242420) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 792710509358350348) (lf 14967038111) (lf 14967038111)) (node (lf 3227973) (lf 6789194542823244169252) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 8560081975002093977638) (lf 1138821)) (node (lf 1026915284114751620) (lf 16106717200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115624272048) (lf 1080976072969388086) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892515) (lf 882786899952435220) (lf 1892515) (lf 1892515))) (node (node (lf 42332338626571) (lf 12885450768) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915460010125) (lf 131954281480216) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 138004279656552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 936856483760046148) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46732801187861) (lf 878297596391964716) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 774706002158518302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 1130504671606538262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896665) (lf 8707800028486463782924) (lf 16577896665) (lf 16577896665))) (node (node (lf 1261056277933662230) (lf 774702701744422928) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 106115288719541) (lf 1008923975818592300) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 1107982273275625499) (lf 778333) (lf 778333)) (node (lf 3440927) (lf 107763280150566) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 7305793455477668479024) (lf 2483134469)) (node (lf 1035927981061849222) (lf 864776900562878488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 123159530963028) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1044917586049695766) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 819738699561877528) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049810471) (lf 711654507863588892) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132620) (lf 1130500272888872972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 1062963870396416080) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136348821) (lf 98960878886964) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 1080963976730689566) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 16845930564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056427) (lf 7969732108252646506510) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850651272) (lf 918820090991050768) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564861) (lf 123158188638254) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1062957274601717828) (lf 1728715) (lf 1728715)) (node (lf 3457325) (lf 107764488110136) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3342701) (lf 9002902921859335503928) (lf 1543626759)) (node (lf 1400875) (lf 1080950782188306456) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 1008923977966075980) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 792723703497883684) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 819744752848519196) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 783712101901647900) (lf 131403384938639) (lf 131403384938639)) (node (lf 999913480043151502) (lf 16845488142) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1085498367919587504) (lf 8707529812508821061644) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 47832447049751) (lf 116561118781524) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 1080981568916996126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 1130494776941264932) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 8707601874500905631764) (lf 3482023) (lf 3482023))) (node (node (lf 846763051944411276) (lf 918828887084204048) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 1080963978207084596) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1130533263338471512) (lf 14832804045) (lf 14832804045)) (node (lf 3473719) (lf 135253889826896) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 8560226107782356140102) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 810731500642664472) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 137999716253732) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 891809492369981488) (lf 16175145189) (lf 16175145189))) (node (node (lf 1225023082331250702) (lf 774708756708950046) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 132504104607917) (lf 131954281512988) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704933395) (lf 1130494775867523092) (lf 5704933395) (lf 5704933395)) (node (lf 16443662517) (lf 6493992581253686394892) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782210711) (lf 963882476215304259) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 918839888643194924) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106505241) (lf 1130517866820010022) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277077) (lf 135249997512726) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 105565330522128) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 1080980470881746996) (lf 4228243487) (lf 4228243487)) (node (lf 1013431976714764496) (lf 972854494453497868) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162439) (lf 8560118002699601379364) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 7674728331454972461094) (lf 1138823)) (node (lf 3691372583) (lf 131955086163984) (lf 3691372583) (lf 3691372583)) (node (lf 614467) (lf 1080981570527608886) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1044916486538067988) (lf 1990851) (lf 1990851))) (node (node (lf 42332338626565) (lf 112163272884240) (lf 42332338626565) (lf 42332338626565)) (node (lf 8707655931444491223180) (lf 131951596470296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871749) (lf 138005084962932) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152620) (lf 1071964472581406788) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108257235091) (lf 918828892922937388) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864371) (lf 1008900885134540830) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400518164) (lf 1130534358420930582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577667257) (lf 82472901722126) (lf 16577667257) (lf 16577667257))) (node (node (lf 119307280507029) (lf 83567715745808) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526455) (lf 7822230230848925761582) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 936849887965347896) (lf 680011) (lf 680011)) (node (lf 3227941) (lf 127554489745446) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 7674737344151785357360) (lf 4630814725)) (node (lf 7046750245) (lf 7895909108658213191704) (lf 7046750245) (lf 7046750245)) (node (lf 1026937276964839618) (lf 16107962560) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443613413) (lf 11812274224) (lf 16443613413) (lf 16443613413))) (node (node (lf 918820095354028164) (lf 918817891968114712) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 91277957943850287122169894) (lf 1080950782456741916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730827) (lf 891797947766325260) (lf 16040730827) (lf 16040730827)) (node (lf 1080995317913796782) (lf 1044953869933412440) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957885309074) (lf 123157382455348) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 131954281529374) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 16846028880) (lf 1761367) (lf 1761367)) (node (lf 974943) (lf 7969876223440722624526) (lf 974943) (lf 974943))) (node (node (lf 1302683) (lf 131951864545296) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 131953072865326) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 1130537660042870852) (lf 1663131) (lf 1663131)) (node (lf 3408175) (lf 127555697705016) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 7674737355146901635140) (lf 4764917767)) (node (lf 11611234443) (lf 7527046284777389129752) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 1080981572540874836) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1062939681140604964) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 85766739353628) (lf 10671480967) (lf 10671480967)) (node (lf 8781442908838841073806) (lf 810733699665920028) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978770662473870) (lf 1130504671069667342) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1085497268139327664) (lf 8707538819708075819020) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118207768879251) (lf 15033958435) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796951) (lf 7895990184446622285868) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164759) (lf 882795697320525860) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195149) (lf 7969786154746709934100) (lf 3195149) (lf 3195149))) (node (node (lf 8117414155484147122316) (lf 131952938418192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499741) (lf 131954281709620) (lf 499741) (lf 499741)) (node (lf 1826911) (lf 1130533264412213352) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 135255500439656) (lf 3391803) (lf 3391803)))) (node (node (node (lf 83572078723204) (lf 3473791) (lf 83572078723204) (lf 83572078723204)) (node (lf 90673421238059478307651596) (lf 1080962876816392216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 138000521560112) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 1062946278210371632) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 819741998096760862) (lf 10134659219) (lf 10134659219)) (node (lf 131954281685164) (lf 123155771883548) (lf 131954281685164) (lf 131954281685164)) (node (lf 16309215443) (lf 891797948303196180) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 6789149493632830849036) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551489900690) (lf 131955087138892) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 131954281644076) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549287205720621080) (lf 1062940781927301158) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3408153) (lf 96768029491236) (lf 3408153) (lf 3408153))) (node (node (lf 1400995) (lf 123157516566544) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 105565330669622) (lf 12953575599) (lf 12953575599)) (node (lf 123709958062288) (lf 666610819303374862) (lf 123709958062288) (lf 123709958062288)) (node (lf 3293511) (lf 7305793448880598712356) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 9002983976757023670310) (lf 1204363)) (node (lf 56628540203047) (lf 123159664312336) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 117660629778504) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1107966881321369620) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957888517) (lf 15032934416) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433647) (lf 1080976070956122136) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 698139315498287116) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080994217999302828) (lf 972886380290703430) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 86321931657349) (lf 123158389948460) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 1008901984646184990) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 11140382747) (lf 121510599237781) (lf 121510599237781)) (node (lf 15638143161) (lf 101164599672846) (lf 15638143161) (lf 15638143161))) (node (node (lf 101715094446217) (lf 123155503054864) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 819750794525327406) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 891820488761327684) (lf 1810643) (lf 1810643)) (node (lf 3326247) (lf 101166881374256) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 8560226095687728234544) (lf 13221568645)) (node (lf 3825606693) (lf 6641539518842936737816) (lf 3825606693) (lf 3825606693)) (node (lf 8412670172895966150788) (lf 963886874261880904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 13959757904) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828892453707908) (lf 123155503407128) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318524510351) (lf 864785696924467228) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027382927) (lf 1130531059214909452) (lf 14027382927) (lf 14027382927)) (node (lf 132507192074449) (lf 1108004264716714072) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 123157516566563) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 123155906101278) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 15570526312) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 101165002326036) (lf 3195139) (lf 3195139))) (node (node (lf 10478020865789331144716) (lf 918821190502694928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056383) (lf 7896161322331974303790) (lf 2056383) (lf 2056383)) (node (lf 761941) (lf 1130522267014070342) (lf 761941) (lf 761941)) (node (lf 3375413) (lf 108864805060676) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 8560226106682844512324) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 1080958478769815576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 137998105640972) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911047) (lf 882796795557085222) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854093) (lf 918841536836894748) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450033) (lf 1080962877084827676) (lf 1450033) (lf 1450033)) (node (lf 184723389906960) (lf 1130533258372415502) (lf 184723389906960) (lf 184723389906960)) (node (lf 16443662515) (lf 101164465455116) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834823) (lf 16107700291) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 7527082324569524437036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 1062939682415673380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3375377) (lf 8560117993903508357140) (lf 3375377) (lf 3375377))) (node (node (lf 10551960982613777399822) (lf 123156979630096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 123157382496308) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 675616919046504460) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 6494001601647080685604) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 85766403489808) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 7896026202248525037592) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710733) (lf 138001863737412) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 882806691161735224) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161207443) (lf 918821190502998046) (lf 14161207443) (lf 14161207443)) (node (lf 7717953587) (lf 1008918477186629660) (lf 7717953587) (lf 7717953587)) (node (lf 48933972369477) (lf 1044920335634071572) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 8707691942095406694412) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 131955623100483) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 131952938647596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 882802294390292528) (lf 15101272279) (lf 15101272279)) (node (lf 3375389) (lf 114360215797796) (lf 3375389) (lf 3375389))) (node (node (lf 3020201989) (lf 116561118134288) (lf 3020201989) (lf 3020201989)) (node (lf 12819226783) (lf 131954281726006) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 792711608869978126) (lf 1892581) (lf 1892581)) (node (lf 3244363) (lf 9002893903664964468772) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 6789194543922755797030) (lf 90119)) (node (lf 125905692565637) (lf 116553870278672) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118384) (lf 131953609736246) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925351) (lf 747678911131074580) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 98966985670672) (lf 1155085) (lf 1155085)) (node (lf 130304007577765) (lf 954868684320047128) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 118757658787928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 1062950676256882744) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46731190542357) (lf 131951999082526) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 1008923974744850460) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 16845553686) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 7674737324360576057356) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261038683667218452) (lf 16107962563) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 31339772813337) (lf 7896161321232462676012) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368537) (lf 1062946279485440048) (lf 14564368537) (lf 14564368537)) (node (lf 3522845) (lf 135250937036836) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 8560118009296671146032) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 6420169582758764707864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 123158994092108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 891795198718820374) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093899) (lf 702645109250031640) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060967) (lf 1080981568514342936) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 747682759690207244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194347) (lf 1107994369112064070) (lf 16175194347) (lf 16175194347))) (node (node (lf 117110136316053) (lf 123158389964846) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 819741998432305182) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 12349300792) (lf 134704470204565) (lf 134704470204565)) (node (lf 135255501242552) (lf 135249460641806) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 972878684850667668) (lf 819740897712504848) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516139) (lf 918839888777412654) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1130522266879852612) (lf 1827019) (lf 1827019)) (node (lf 3375405) (lf 127555160834096) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3178861) (lf 8707746009480191049784) (lf 13221666949)) (node (lf 10920940896786848202788) (lf 7822131139562495524888) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 98531217821732469624815622) (lf 7896161338824648720460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 16375677044) (lf 7047274567) (lf 7047274567))) (node (node (lf 25839664226311) (lf 774704902311346204) (lf 25839664226311) (lf 25839664226311)) (node (lf 131403519221903) (lf 1008900885000323100) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966907023) (lf 1107970729880502284) (lf 14966907023) (lf 14966907023)) (node (lf 132507057660081) (lf 81373255860236) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47830836371475) (lf 13087801416) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759972) (lf 7896161313535881281566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 16846340214) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326211) (lf 134150351650836) (lf 3326211) (lf 3326211))) (node (node (lf 103914386137229) (lf 810742494416699408) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056363) (lf 864791196093300788) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1062963871671484496) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 118760544075846) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3473789) (lf 9076770969544670511172) (lf 11208417415)) (node (lf 26941055082509) (lf 1008901984243531800) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1269896) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1098969577671262246) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250851340) (lf 123158389817372) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 106114751783085) (lf 918839887569453084) (lf 106114751783085) (lf 106114751783085)) (node (lf 131956429430988) (lf 10403086356) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007157) (lf 127552744914956) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 15033983048) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730988573316399126) (lf 1008906383632285740) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 1130511269750145062) (lf 1777753) (lf 1777753)) (node (lf 3522833) (lf 107762206408726) (lf 3522833) (lf 3522833))) (node (node (lf 999903581552459918) (lf 963869282075574288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 1080976072835170356) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 828739306377379852) (lf 1826975) (lf 1826975)) (node (lf 3260741) (lf 8560081973902582349860) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 8707655927592038826022) (lf 1204357)) (node (lf 1026919682161262724) (lf 954875276826345488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115490054320) (lf 1008922876978036790) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 891794099207192596) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 13087801360) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 954846689523990552) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 138004548092012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 972885280779075652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 83418980840614172431630340) (lf 819749701120606252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 7527046288075924013086) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 882790749182656534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896633) (lf 8707836057283482812428) (lf 16577896633) (lf 16577896633))) (node (node (lf 1261056277933662228) (lf 810731499300257808) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 101717107974297) (lf 1080981569856520236) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 882806692436803640) (lf 761939) (lf 761939)) (node (lf 3473695) (lf 108862791794726) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 7674728336952530599984) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 702645109585575960) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 131955623985236) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1107967980832997398) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 105564056256536) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049810447) (lf 7526983236581629083676) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854107422429315212) (lf 828747552983023628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 1071971069651173456) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136283269) (lf 954862087988478004) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 105563720056862) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 13288824902) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958573) (lf 6789149494732342476814) (lf 958573) (lf 958573))) (node (node (lf 237595) (lf 954848888546885648) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 131954281660462) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130533261996294212) (lf 2056403) (lf 2056403)) (node (lf 3506477) (lf 108863999754296) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 8707836081472738623544) (lf 2617368583)) (node (lf 3154485291) (lf 6641602569237720039448) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 1080981572004003916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 828752500516913188) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480971) (lf 105564056289308) (lf 10671480971) (lf 10671480971)) (node (lf 131404458745999) (lf 7527055294175667142684) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074081079438) (lf 747682759824424974) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8892402629997261095088) (lf 82472767504396) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 84023517546404981246148614) (lf 116561118134339) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 131956429013022) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 792723697592205339) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 7231871355800711905300) (lf 3514795) (lf 3514795))) (node (node (lf 990878240020267148) (lf 954857684640038928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499765) (lf 105565196451892) (lf 499765) (lf 499765)) (node (lf 14832803997) (lf 1130537661385048152) (lf 14832803997) (lf 14832803997)) (node (lf 3506487) (lf 127557845188696) (lf 3506487) (lf 3506487)))) (node (node (node (lf 83572078723204) (lf 3383707) (lf 8560262136579375169606) (lf 83572078723204)) (node (lf 90671650296583557193433100) (lf 7527082313574408159256) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 91268592222235) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582820) (lf 936845488643768368) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1225023082331250700) (lf 783715955963707422) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 105564995961004) (lf 918820090991411228) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 1130500273425743892) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 6789140486433576091660) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782145159) (lf 123158993141795) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 954868685662224428) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 1130522264866586662) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 6789149499130388987926) (lf 3162391) (lf 3162391))) (node (node (lf 352291) (lf 100060390408208) (lf 352291) (lf 352291)) (node (lf 516143) (lf 1008923976355463220) (lf 516143) (lf 516143)) (node (lf 1013431976714764496) (lf 1044912088491556876) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211591) (lf 8781478931584518651940) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 7969876236634862157862) (lf 1204359)) (node (lf 3154436103) (lf 963886874261880848) (lf 3154436103) (lf 3154436103)) (node (lf 680003) (lf 131956429209654) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1062930885047582740) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 117653516083216) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 7822338305145354944536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 138005219180662) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 1098986070345678916) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626131) (lf 918841537910636588) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987412517) (lf 1080958479172468766) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 11006148635) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443580633) (lf 90169483231246) (lf 16443580633) (lf 16443580633))) (node (node (lf 101715094462601) (lf 918817891967762448) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 1008905284254859310) (lf 12416639129) (lf 12416639129)) (node (lf 614427) (lf 1130522266074546232) (lf 614427) (lf 614427)) (node (lf 3309861) (lf 129753513033766) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 7969885249331675054128) (lf 9463472261)) (node (lf 3825606695) (lf 1008892088638734360) (lf 3825606695) (lf 3825606695)) (node (lf 954875284410613892) (lf 954875276826345544) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676933) (lf 12349145144) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891447050372) (lf 918841536568459288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957880799342247591950) (lf 6420241642551826022428) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027415695) (lf 936833944040112140) (lf 14027415695) (lf 14027415695)) (node (lf 132507192107241) (lf 1062968268442927192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230218758660702340) (lf 123158390014004) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 918821190503039006) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 14496235547) (lf 65426915254343) (lf 65426915254343)) (node (lf 1720439936224313406) (lf 82473304375316) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1269907) (lf 774706000279355408) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 7896125293534955274286) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1107993270875504708) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440943) (lf 129754720993336) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 7969885260326791331908) (lf 4765048839)) (node (lf 15772000427) (lf 7822194189957278826520) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 131956429455444) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 1098968478159634468) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 107212853280796) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715651726) (lf 7527082315773431414812) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 882790748645785614) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 90169349013516) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 15033958563) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772698647) (lf 1008901985585709100) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 891802896575283236) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244301) (lf 7231952420594004721684) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 105564793585680) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 918833285130944564) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 1130537662458789992) (lf 778327) (lf 778327)) (node (lf 3440955) (lf 135255768875116) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10201669766) (lf 3506559) (lf 10201669766) (lf 10201669766)) (node (lf 90673421238057828838834188) (lf 864791194214252568) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921925) (lf 101165472743480) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 1071953477465129008) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 105564056305694) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 131951864905756) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 936833944576983060) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 7231871351402665394188) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 963886874261880899) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 918828887084433452) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1130533259983028262) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424537) (lf 101166076067876) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 131953609588752) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 918839889314283574) (lf 12953575583) (lf 12953575583)) (node (lf 123709823844560) (lf 675618018558132238) (lf 123709823844560) (lf 123709823844560)) (node (lf 3342663) (lf 7969876235535350530084) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 9003074048749571244070) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 131955757334544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 15033958472) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 10067443734) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143932933) (lf 15033982992) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189349415) (lf 7896161310237346398232) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 1130484879725854732) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1044943974328762438) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 131952939393068) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864341) (lf 810734799177547806) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 11141341222) (lf 134704738771141) (lf 134704738771141)) (node (lf 135256306680024) (lf 107761669537806) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 119307280490633) (lf 131951596077072) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526425) (lf 7896026214343152943150) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 1130512371275055172) (lf 1810635) (lf 1810635)) (node (lf 3375401) (lf 107763951239216) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 8560262124484747264048) (lf 10000375941)) (node (lf 7046832165) (lf 6715326495137909162008) (lf 7046832165) (lf 7046832165)) (node (lf 1630279) (lf 123159530078280) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 14496628824) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 123158389784600) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 774704902646890524) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040845521) (lf 1062934733606715404) (lf 16040845521) (lf 16040845521)) (node (lf 132507192074417) (lf 1062977064535949416) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 30238650343447) (lf 123157516673078) (lf 30238650343447) (lf 30238650343447)) (node (lf 103915996881045) (lf 131951999123486) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 16846225512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 107762072190996) (lf 3219847) (lf 3219847))) (node (node (lf 10478164980977407000588) (lf 963857187447488528) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 1008922876441165870) (lf 1466539) (lf 1466539)) (node (lf 6241820701) (lf 1044943975603830854) (lf 6241820701) (lf 6241820701)) (node (lf 3391797) (lf 118760409858116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3375485) (lf 8560262135479863541828) (lf 13355786375)) (node (lf 1417261) (lf 6715398552731947221016) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 85221681725454) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 936839991085629478) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 954848888547205148) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719405) (lf 819740898920677404) (lf 3288719405) (lf 3288719405)) (node (lf 15101206733) (lf 1071941932995690510) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 107761535320076) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879239) (lf 112155286896707) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407855654) (lf 7822230229749414133804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 792724797103849499) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3408145) (lf 7674728321559367811092) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572064459407374) (lf 131953072652304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 131953475518516) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 9396355084) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 6789149506826970382372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624254603) (lf 107212852920336) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577771) (lf 1008906382290108440) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 108862054137926) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693645) (lf 891813890416492600) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 954849988058832926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 1080976071224557596) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369429) (lf 1130533258775068692) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 9002839847275296391180) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301653) (lf 123159664312387) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 7822338316140471222316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 1130511270421233712) (lf 123709622509721) (lf 123709622509721)) (node (lf 3391773) (lf 118758262374436) (lf 3391773) (lf 3391773))) (node (node (lf 6778363941) (lf 117660629778448) (lf 6778363941) (lf 6778363941)) (node (lf 864796144030826654) (lf 918834384642572342) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 936826796946096142) (lf 1925349) (lf 1925349)) (node (lf 3375437) (lf 7969885242734605287460) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539277) (lf 7231916401692590342182) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 117653516124176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115624304824) (lf 7896125297933001785398) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 792714907404861460) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559947) (lf 100066497314832) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812916909) (lf 963875883574804504) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344237589254090412032012) (lf 138003205914712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 1098979473275912248) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801155093) (lf 131954482855966) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 1080981568782778396) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1130494776001740822) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 7969930265536739541004) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1261056275853262868) (lf 702645106632753168) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 3825655833) (lf 1008922876306948140) (lf 3825655833) (lf 3825655833)) (node (lf 15101272217) (lf 1130533260654116912) (lf 15101272217) (lf 15101272217)) (node (lf 3359007) (lf 96768163708966) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3359067) (lf 8707691961886615994416) (lf 1089541)) (node (lf 1035927981531652258) (lf 6641530511643681980440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681115941660810297348) (lf 131955087114316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 936831194992607254) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835723) (lf 711652308504789016) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026184060943) (lf 131956428963864) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117504253868195217548) (lf 1130494775330652172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 972891877848842320) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626117) (lf 105565197197364) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025196665124454420) (lf 7527091324072197799966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406084) (lf 16845832248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134155989614776) (lf 6789140487533087719438) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 7969822186296669536392) (lf 105563585478672) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417835) (lf 954868685796442158) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1044942876092203076) (lf 2056415) (lf 2056415)) (node (lf 3391789) (lf 129754184122416) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3195245) (lf 9002893914660080746552) (lf 13221798021)) (node (lf 1333122668064800806) (lf 7895918115857467949080) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 12027736550504384708614) (lf 1008922878454431820) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 16509894774) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603766799) (lf 878296495806578716) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 1080958479038251036) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040648847) (lf 1130485979371716622) (lf 16040648847) (lf 16040648847)) (node (lf 132506789224625) (lf 6124985642184786214924) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 30238650327047) (lf 112163071557699) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857885867424759956) (lf 1008922875367424030) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 747687700647411739) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 135249863294996) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 105564659351568) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150015983770) (lf 819754093060210740) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 1044953871208480856) (lf 15101305037) (lf 15101305037)) (node (lf 3408183) (lf 127556637229126) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 8707908145663846449220) (lf 13355901063)) (node (lf 59926672416805) (lf 1080959578281459736) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175328511995280900106) (lf 2056328) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1621353597059760200) (lf 828759097586679856) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035389090457605750796) (lf 131951864864796) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132503030849709) (lf 963875883843239964) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 738675560972320788) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 129751768203276) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488007) (lf 16107724872) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957927) (lf 1080963977670213676) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 1130512369261789222) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178773) (lf 108861718052886) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140077751713934) (lf 123157382332432) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 7896161325630509187124) (lf 4228309023) (lf 4228309023)) (node (lf 123710025179345) (lf 882782501905924108) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293509) (lf 8707655926492527198244) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 9002803832771928522790) (lf 1335429)) (node (lf 8412526040113556504708) (lf 963882476215304208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 1080980471015964726) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 936830095480979476) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 10939334672) (lf 42333143932939) (lf 42333143932939)) (node (lf 6936768500368374268044) (lf 963853888912949272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 138004682309742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 1044942874817134660) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321931657363) (lf 105564660326444) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579237) (lf 7822194193255813709854) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974708232082422267924) (lf 1130511268676403222) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577798361) (lf 8707908114877520871436) (lf 16577798361) (lf 16577798361))) (node (node (lf 84122774184073) (lf 819738698689216528) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 131956429127724) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 1130511270958104632) (lf 761931) (lf 761931)) (node (lf 3490079) (lf 114360350015526) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 7969876242132420296752) (lf 2483200005)) (node (lf 3288653861) (lf 7526974227183351070744) (lf 3288653861) (lf 3288653861)) (node (lf 125907840311429) (lf 123159665180758) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 11006967844) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 105563317362712) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 7895918118056491204636) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 882790748511567884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 1098992667415445584) (lf 16040943791) (lf 16040943791))) (node (node (lf 6641530511650192507012) (lf 963869282075697204) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 963875883977457694) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 16845946950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711431637323710524) (lf 8560081961807954444302) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 253979) (lf 963856087935844368) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 963865983540854830) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1071964473856475204) (lf 1728667) (lf 1728667)) (node (lf 3522861) (lf 114361557975096) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764852231) (lf 3244399) (lf 9002983986652628320312) (lf 4764852231)) (node (lf 7181033515) (lf 864785696656031768) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453701) (lf 131956429389900) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 972867688593031204) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 105563585798172) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 7895990175650529263644) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159822) (lf 1130494775464869902) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1085498367919390896) (lf 6789077436038792790028) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 87421443301523) (lf 117660630409302) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 864786797509853228) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 792723704772952100) (lf 135804116164807) (lf 135804116164807)) (node (lf 3547567) (lf 6789194534027151147028) (lf 3547567) (lf 3547567))) (node (node (lf 990895282651873428) (lf 963864884028997648) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 963875885453852724) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1130538760896692312) (lf 14832738461) (lf 14832738461)) (node (lf 3522871) (lf 134154915053656) (lf 3522871) (lf 3522871)))) (node (node (node (lf 83572078723204) (lf 3408255) (lf 8560262142076933308496) (lf 83572078723204)) (node (lf 90673421238059478307651620) (lf 7896017195049270280216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1925323) (lf 91269868093478) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 972874285662797872) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 810734798842003486) (lf 1204243) (lf 1204243)) (node (lf 131953275027628) (lf 954848888547246108) (lf 131953275027628) (lf 131953275027628)) (node (lf 16309199059) (lf 828747553519894548) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 7231862344203410636812) (lf 16443547829) (lf 16443547829))) (node (node (lf 6715326495144419672198) (lf 123158993141827) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 963875884916981804) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549287205854937112) (lf 1044926383417786406) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3211543) (lf 8781478923887937257494) (lf 3211543) (lf 3211543))) (node (node (lf 1351843) (lf 918834384642424848) (lf 1351843) (lf 1351843)) (node (lf 516127) (lf 1080981570393391156) (lf 516127) (lf 516127)) (node (lf 123709958095064) (lf 1062926487001071628) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227975) (lf 9002839860469435924516) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 8707745999584586399782) (lf 1335431)) (node (lf 6912598055) (lf 123159530078224) (lf 6912598055) (lf 6912598055)) (node (lf 1614019) (lf 112163071557704) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1071938084302340116) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 15032672272) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 7896125281440327368728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 698136016963354636) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218401956012) (lf 1107993269600436292) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117108525670547) (lf 123156846370860) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987412501) (lf 864786796570329118) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530389) (lf 11007123492) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443580601) (lf 91268994875406) (lf 16443580601) (lf 16443580601))) (node (node (lf 119307280507017) (lf 954846689523597328) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288703129) (lf 1080962878292787246) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765570287955020955674) (lf 1130531062167699512) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326245) (lf 134151559610406) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 8560181059691454447664) (lf 10000343173)) (node (lf 7046832167) (lf 1080949682676662296) (lf 7046832167) (lf 7046832167)) (node (lf 1026932878448541828) (lf 123158993141832) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 13154451524) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707914) (lf 954846689523949592) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 91277957943850287122169870) (lf 6641602571436743295004) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14966988999) (lf 972862741059141644) (lf 14966988999) (lf 14966988999)) (node (lf 132507192107217) (lf 1071975467697684568) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822230220957683957892) (lf 105565330628662) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 954849988058873886) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 14496784472) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 90169885884436) (lf 3162371) (lf 3162371))) (node (node (lf 1269899) (lf 105563719712784) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 1008918478394589230) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1130538759554515012) (lf 1810525) (lf 1810525)) (node (lf 3457327) (lf 134152767569976) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 8560181070686570725444) (lf 9597689991)) (node (lf 11745452171) (lf 7895981166252251250712) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 131956429471830) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 792724803009511462) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745353871) (lf 918823944650850332) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715618958) (lf 7896017197248293535772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388905489) (lf 1130511268139532302) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577896691) (lf 91268860657676) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985504407) (lf 15033958467) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508519) (lf 1080959579623637036) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 1130512369127571492) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293453) (lf 7305739396888977145876) (lf 3293453) (lf 3293453))) (node (node (lf 10551816850382935736334) (lf 918829986595848208) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 954862082686779444) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 639588122027474956) (lf 6376054815) (lf 6376054815)) (node (lf 3473723) (lf 135255903092846) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10201669764) (lf 89620398407696) (lf 10201669764) (lf 10201669764)) (node (lf 90673421238059478307602444) (lf 819738699897421848) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710789) (lf 138001058431032) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 1098975075229401136) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 105563720015902) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 7822338307344378200092) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 972862741596012564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896983) (lf 7674593209172499939340) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551489900678) (lf 123159530078275) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 954857684640268332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 1071947981182058534) (lf 14564384981) (lf 14564384981)) (node (lf 3473689) (lf 107763145932836) (lf 3473689) (lf 3473689))) (node (node (lf 1351717) (lf 12885491728) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 954868686333313078) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 9530572814) (lf 843877) (lf 843877)) (node (lf 3375433) (lf 8560172045895129923620) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 7231952435987167510576) (lf 1597579)) (node (lf 100617059360903) (lf 16107962384) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 16107700296) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 792716006916489238) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 16107462672) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189349391) (lf 1008922874964770840) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960629957) (lf 10403020812) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960495) (lf 1062958372838277190) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108525703317) (lf 131954482970668) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987297813) (lf 1008905283181117470) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 16845684774) (lf 119311307415701) (lf 119311307415701)) (node (lf 135256306679992) (lf 114358739402766) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 119309428007049) (lf 774704900767711248) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845495992472) (lf 1008906383766503470) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 936856485035114564) (lf 2056413) (lf 2056413)) (node (lf 3408169) (lf 108863462883376) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 8707908134668730171440) (lf 11074117765)) (node (lf 7046897701) (lf 864778000074522648) (lf 7046897701) (lf 7046897701)) (node (lf 47833655336967) (lf 131955623100488) (lf 47833655336967) (lf 47833655336967)) (node (lf 9003074085041038983332) (lf 15570370664) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 17043571204107) (lf 734173611149213724) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318524477583) (lf 7527046286976412385308) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730767) (lf 1130533258238197772) (lf 16040730767) (lf 16040730767)) (node (lf 132507191877809) (lf 1099005861554978920) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47830836387863) (lf 123158390030390) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859460773) (lf 7896125284738862252062) (lf 134702859460773) (lf 134702859460773)) (node (lf 103366625961301253300994070) (lf 15838961772) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3227907) (lf 114359142055956) (lf 3227907) (lf 3227907))) (node (node (lf 10478164998020038606868) (lf 123155905757200) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 1008923975952810030) (lf 1466523) (lf 1466523)) (node (lf 761933) (lf 1130531063107223622) (lf 761933) (lf 761933)) (node (lf 3424565) (lf 127556503011396) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 8707836088069808390212) (lf 10134610055)) (node (lf 26941055131661) (lf 864786796167675928) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745221) (lf 85222084378644) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 972868788104658982) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398543) (lf 963856087936163868) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365777) (lf 7527091322972686172188) (lf 26941189365777) (lf 26941189365777)) (node (lf 16174948557) (lf 1130534357884059662) (lf 16174948557) (lf 16174948557)) (node (lf 16577880243) (lf 108861046964236) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782161559) (lf 112163272884296) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 1008905284120641580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 792724804284579878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3440913) (lf 90170020102166) (lf 3440913) (lf 3440913))) (node (node (lf 855771350710796430) (lf 98960878764048) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 7822338320538517733428) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 738667313829806092) (lf 15101321375) (lf 15101321375)) (node (lf 3178821) (lf 7231871364596804927524) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11476787339) (lf 94568939094032) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 1080963976328036376) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 138001997955142) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 936849886690279480) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 963857187447791646) (lf 1220629) (lf 1220629)) (node (lf 7717969971) (lf 7896161312436369653788) (lf 7717969971) (lf 7717969971)) (node (lf 46734814781461) (lf 1130534358286712852) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880247) (lf 7969876222341210996748) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945346069) (lf 16107962403) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 7896125292435443646508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384921) (lf 1130517867491098672) (lf 14564384921) (lf 14564384921)) (node (lf 3440925) (lf 127554355527716) (lf 3440925) (lf 3440925))) (node (node (lf 88255274414894044026257412) (lf 15033958416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691389105) (lf 954863182198407222) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990885) (lf 675621317093015572) (lf 1990885) (lf 1990885)) (node (lf 3391821) (lf 8560262117887677497380) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 1106053) (lf 3178833) (lf 7969786164642314584102) (lf 1106053)) (node (lf 1026919682631049378) (lf 15032975376) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115624304816) (lf 1008918478931460150) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892547) (lf 828743704423890964) (lf 1892547) (lf 1892547))) (node (node (lf 24740152582155) (lf 12886237200) (lf 24740152582155) (lf 24740152582155)) (node (lf 130304007577741) (lf 123158188458008) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 127553751810152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 891820487486259268) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465157) (lf 783720904101576748) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308953267) (lf 131956428996636) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 1130500273559961622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896681) (lf 8560226075896518934540) (lf 16577896681) (lf 16577896681))) (node (node (lf 10330573028832560988180) (lf 711652306021711888) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 1080980470344876076) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905638552) (lf 1071953478740197424) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3408159) (lf 101166210285606) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 9002839867066505691184) (lf 1409392645)) (node (lf 1035923583015338118) (lf 6715317487938654404632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943859833552900) (lf 963886881375436884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 972859992011636758) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 810731500307120152) (lf 95118293049477) (lf 95118293049477)) (node (lf 25841409253391) (lf 6346391615862070296604) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 792718755963994124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 1044949471886901328) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670533) (lf 105565196410932) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 1008906382692761630) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117540287063797563540) (lf 13154607172) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056435) (lf 7305649321597894688782) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850667656) (lf 85766739034128) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11584834534455200006170) (lf 963875885051199534) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826971) (lf 1130531062973005892) (lf 1826971) (lf 1826971)) (node (lf 3440941) (lf 135251742343216) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 8707755016679445807160) (lf 7231862348606289805445)) (node (lf 1333122668064800804) (lf 1008893188150378520) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 15503909063) (lf 1080980472492359756) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 747687707224096804) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961448974183116652550) (lf 783715955829489692) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131404458746023) (lf 864786796436111388) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978771065159878) (lf 10403037198) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1085498367919587536) (lf 7674512144379207122956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 47830836371463) (lf 112163273834572) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002839869819446395028) (lf 1008923974879068190) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 747687708499165220) (lf 122610110881991) (lf 122610110881991)) (node (lf 3449251) (lf 6789140490831622602772) (lf 3449251) (lf 3449251))) (node (node (lf 121508719730837) (lf 94562832187408) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094074925) (lf 1008906384169156660) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1130531064315183192) (lf 15101304989) (lf 15101304989)) (node (lf 3424567) (lf 135253218738246) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 7969930297422576746566) (lf 13356032135)) (node (lf 59926672416781) (lf 864790094702608408) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679563) (lf 90170356465700) (lf 1679563) (lf 1679563)) (node (lf 16175145191) (lf 882802293115224112) (lf 16175145191) (lf 16175145191))) (node (node (lf 10035389090457605750796) (lf 131954482839580) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 132504104607919) (lf 123158188490780) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 747682760227078164) (lf 5839167571) (lf 5839167571)) (node (lf 16443662549) (lf 135249326424076) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171532423) (lf 954875284275494988) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957911) (lf 105564659580972) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 936839992360697894) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 118757322850326) (lf 3195157) (lf 3195157))) (node (node (lf 303139) (lf 131953475354640) (lf 303139) (lf 303139)) (node (lf 516151) (lf 1008922876843819060) (lf 516151) (lf 516151)) (node (lf 123709890961617) (lf 936825697434468364) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342661) (lf 9002803831672416895012) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 8560118003799113007142) (lf 1597573)) (node (lf 1368103) (lf 123158993141776) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 1008923976489680950) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 972858892500008980) (lf 1925283) (lf 1925283))) (node (node (lf 24740152582149) (lf 112161125400592) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709976289488486564) (lf 123155503448088) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 134150821576820) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152652) (lf 1062957273326649412) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 99516071190675) (lf 107213927022636) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579221) (lf 7895981169550786134046) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 1130522263792844822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577798329) (lf 6789068429939049660430) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094462613) (lf 105563317010448) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719513) (lf 864790096179003438) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 1130512370469748792) (lf 778315) (lf 778315)) (node (lf 3522847) (lf 118758396592166) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 8560172052492199690288) (lf 4630683653)) (node (lf 3825524773) (lf 7822122132363240767512) (lf 3825524773) (lf 3825524773)) (node (lf 125908377182341) (lf 131955758202966) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241445) (lf 11141185574) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 83567716098072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91276186993368266130636814) (lf 1008893188418813980) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027415751) (lf 1130511268005314572) (lf 14027415751) (lf 14027415751)) (node (lf 16040911023) (lf 1107999866670202960) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822122132367603810436) (lf 123157383241780) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322573477) (lf 123158188507166) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834291348) (lf 13959913552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974959) (lf 8560117990604973473806) (lf 974959) (lf 974959))) (node (node (lf 1286299) (lf 123155771523088) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 123156979843118) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1130534361507938372) (lf 2056395) (lf 2056395)) (node (lf 3359023) (lf 118759604551736) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 9003074058645175894072) (lf 2617434119)) (node (lf 11745468587) (lf 774702703623634968) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964805) (lf 1008923978502946900) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 1044925282631090212) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 107215269888028) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 1008901984511967260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065127054) (lf 792718756098211854) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1085498367650955440) (lf 7969669056758351577100) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 100615582834835) (lf 117660629778499) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772796967) (lf 7527055302971760164908) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 828752495148040219) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 7674638249566820237332) (lf 3178765) (lf 3178765))) (node (node (lf 990895282651873420) (lf 123156845395984) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499757) (lf 123158188687412) (lf 499757) (lf 499757)) (node (lf 1008927826794610844) (lf 1062977065811017832) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3359035) (lf 135254426697816) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9195012228) (lf 3441023) (lf 9195012228) (lf 9195012228)) (node (lf 90673421184014633310388236) (lf 1008905282778464280) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663115) (lf 137999850471462) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 1044931879700856880) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 1543675923) (lf 1543675923)) (node (lf 131954281685166) (lf 963856087936204828) (lf 131954281685166) (lf 131954281685166)) (node (lf 14295916691) (lf 1130504671472320532) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 8707601870102859120652) (lf 16443416757) (lf 16443416757))) (node (node (lf 7895918115861830975622) (lf 131955086164035) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 100617327796375) (lf 123158188621868) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691760790363645214744) (lf 1130531060959739942) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3375385) (lf 91270471270436) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 963870381587218448) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 131956429193268) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 1107962483274858508) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260743) (lf 9076626836764408348708) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 9002893904764476096550) (lf 1597575)) (node (lf 30239724199943) (lf 131955623100432) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 116561118134344) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1098959682066612244) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217707533) (lf 15033720848) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 1008918476918194200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 1130481581190922252) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 936857583271673926) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283283) (lf 123156845584428) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 783713201413275678) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 16845668388) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443449529) (lf 96766553096206) (lf 16443449529) (lf 16443449529))) (node (node (lf 119309428007063) (lf 963853888912556048) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953526453) (lf 864791195690647598) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 1130533261190987832) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 135251071254566) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3228003) (lf 7969930285327948841008) (lf 11074084997)) (node (lf 7046897703) (lf 6346391613663047041048) (lf 7046897703) (lf 7046897703)) (node (lf 1026937276495052932) (lf 131955086164040) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 13288669254) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 963853888912908312) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91277957943850287122137102) (lf 6715389547731715719196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040730823) (lf 1044920335097200652) (lf 16040730823) (lf 16040730823)) (node (lf 132507192107185) (lf 1098997065461956696) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957885309060) (lf 100060390514742) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702591025317) (lf 963857187447832606) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 16846094424) (lf 65426915254295) (lf 65426915254295)) (node (lf 3187075) (lf 96766955749396) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 86866250678288) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 1080976072432517166) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 972886381565771846) (lf 6241820749) (lf 6241820749)) (node (lf 3506479) (lf 135252279214136) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 7969930296323065118788) (lf 10134560903)) (node (lf 15772016811) (lf 1008900884731887640) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 85221547507724) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 828753600028540966) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 918820090991370268) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 1008905283046899740) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513254010118275088) (lf 1130531059349127182) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16443662547) (lf 96766418878476) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171548823) (lf 15033983168) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424767508503) (lf 810742495758942252) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 1044925283906158628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244303) (lf 7969822183543728963604) (lf 3244303) (lf 3244303))) (node (node (lf 10551960982613777399830) (lf 963865983540641808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 963869282075738164) (lf 12953559197) (lf 12953559197)) (node (lf 778271) (lf 666609719791747084) (lf 778271) (lf 778271)) (node (lf 3506491) (lf 135256305746036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006739467) (lf 89620666875920) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 7527091320773662916632) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 107762542510148) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 1107982274484158512) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 86866250981406) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 7896125283639350624284) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 1130522263658627092) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 8707610877302113878028) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026205551422750854) (lf 123159530987604) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 123156845625388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764505) (lf 828759092217905179) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522841) (lf 108862657576996) (lf 3522841) (lf 3522841))) (node (node (lf 3557138469) (lf 112163071557648) (lf 3557138469) (lf 3557138469)) (node (lf 12819292319) (lf 123158188703798) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 738668413341433870) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408201) (lf 8707745998485074772004) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335443) (lf 3178841) (lf 7674674293757002055728) (lf 1335443)) (node (lf 127005875364007) (lf 5829873772398985314328) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 954875284074168396) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 828744803935518742) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 16106676240) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060971) (lf 1080980469002698776) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886822541) (lf 16845471756) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 1071965572093034566) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516071190661) (lf 123156980588590) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 1080962877219045406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771093) (lf 11812429872) (lf 134704738771093) (lf 134704738771093)) (node (lf 135256306548920) (lf 127552879132686) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 828746454143238280) (lf 783712100156669968) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 1080963977804431406) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 1130517868833275972) (lf 1810587) (lf 1810587)) (node (lf 3424553) (lf 114361021104176) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 8781695110963702595632) (lf 13221601413)) (node (lf 7046897713) (lf 711652308840333336) (lf 7046897713) (lf 7046897713)) (node (lf 12027736550504451858498) (lf 123159664312392) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892455) (lf 15838806124) (lf 1892455) (lf 1892455))) (node (node (lf 25839664226315) (lf 711654507528044572) (lf 25839664226315) (lf 25839664226315)) (node (lf 131403519221927) (lf 7822194192156302082076) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040681671) (lf 1071941932861472780) (lf 16040681671) (lf 16040681671)) (node (lf 132507057856721) (lf 78074720927756) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47832447000599) (lf 131953610481718) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 1008918477320847390) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 15973179502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3285391) (lf 118757188632596) (lf 3285391) (lf 3285391))) (node (node (lf 10478164998020038606860) (lf 131951998779408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 1080981569990737966) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 1044949473161969744) (lf 6241755165) (lf 6241755165)) (node (lf 3506485) (lf 134153572876356) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 8781623064364780814404) (lf 11208351879)) (node (lf 59926403964965) (lf 7527055291976643887128) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333810761) (lf 137998642511892) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 1044926382142717990) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398541) (lf 123155771580444) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288719377) (lf 1008906382558543900) (lf 3288719377) (lf 3288719377)) (node (lf 16175079633) (lf 698140415546802196) (lf 16175079633) (lf 16175079633)) (node (lf 16309182643) (lf 114358605185036) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488019) (lf 116553870278723) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104703966975552176150) (lf 1080962878158569516) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 828753594659684379) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457297) (lf 96767089967126) (lf 3457297) (lf 3457297))) (node (node (lf 999886538786652302) (lf 918833285130780688) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864795044384964764) (lf 7896125296833490157620) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827031) (lf 747674513084563468) (lf 1827031) (lf 1827031)) (node (lf 3195205) (lf 8560036937906308562980) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13624270987) (lf 107213926793232) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 105563317403672) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162573) (lf 114359612276816) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 972878683709308984) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004465171) (lf 123156242350110) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 1008922875233206300) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 1107970730417373204) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 8560172032700990390284) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846103) (lf 16107962531) (lf 48932092846103) (lf 48932092846103)) (node (lf 1515577) (lf 1008918478260371500) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 1044931880975925296) (lf 15101272277) (lf 15101272277)) (node (lf 3473693) (lf 129753378816036) (lf 3473693) (lf 3473693))) (node (node (lf 99517413499013) (lf 16107700240) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 963870381587365942) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 9933226004) (lf 1876163) (lf 1876163)) (node (lf 3440973) (lf 9002983975657512042532) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p33721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ca261c4c30b6546c620b80650aaa112a8d7c5c90a5110de0218437086a148426751ad8e0646828d5c6bb0cd5211642c8844899f119c2d944cb8996168c267484d90a621328d4c267232f187c2409196a34f18b48c1c51d23051f3e43587cf074d4696077817d0a0200bc08546938c5219bc35986928beb17d422051a3833646728d0c1ef1035467e381837a8a5f0634038452b8a561664297519d806a01c23f6c7030ab91d5e22080c7818e1d5c3f6511b8b96072a3efc7df10b2014c88d476b805e1404077842502961f7442b876aa33716a42ab449f882a127a8ccc33306560f12410c467099915c63ef850110b220842b851978cda1a028b3c653082e459a8cac2bd21d1464e30386090045127e01f849f086915362a685b2a323191c350518f8c8e110241ac859106a17da114c1ef0451446e3f5911aa31b006405b518b86da08a28c1c415230546263b08786a30f095c1e25185838604d28c1c043086d460632a90eaa2ff103c3248533088545f60ce8072a2f7001c00b86370a3610da883c7f1220e19928bcc5a309451cde39b87dca20f20c4420455f882e441a2aec55d0b42157a8bbc57722eb13ac2ad51738daa18dc30a51718a0210928b7c6370a364422846c415211945b63248539088545ae0ca910086fb197402d844a86f70dec1d9837c8eaf214c3ab51698c2218148b3c54b08954596005800702d90d2e003816e868f0d2c1d58346a2c7170c2ec85ea9037019c40d516182ae17842ad515f823a172c294515d89be456e2ed85eea2b300cc0358175802202ca0b8c175002605c28abce3d1c6608f471651559bfe390c18e8e2ca2a707b401e8204a2a30e1c1c08a72a29f119c2644f339e663cfc7d7817b1ecd3cce8a78f3902fe3cca8a7c18102fa3d8234cc0f102591a5634c85fb0d29453643187a990a21ea203fc4cf098e01fc06b47ad8fb61eb28a5c24b0569452631d820c8a2f145c2d9514780f202ba0f1c3af075217740f151458196008a115c3f707f208aa8a1c3f506e94506078816ea27f17e42fd86b0a27b1d8c20587db100944ee2d284c8a27303c4099513780f2035a89ac5df0b6544ce03c80b2a13b06c484e85b2a263197c115448787e2121a897c5970b36131a2f9c4150b86171421c45f18be6165c2f8512d86ba44ae43787c790aa1f1a894c5cb20e543061fc90c0839f06bc0e751278bba17aa892c0790161448e0da81af0161448627686e0a23f07c412880228fd30fc420047378e6e1fa4220511d802a185288dc64d0883103c2205119832a43d288bc043025d44560f7865b0c29151607c854509e9444e2ed84c8a223196c02c8226a21f015403e510d80aa1322885c861102321544085109882a441e01c8436a173079c85c81fc88471034211443f881e10fa882c8570fd1440e88191051f2208b47be5105847608d47b751039ee23e8c1188f84a203015c03650ff80b6132287ec997131a05244c3508f8e4e423a87dc40d0c36116c21150f988ce129287bc5db0bd5423e36b85b280fb093c03e80d69e3b423c06f80d91e39423e75f80dd1dbd02e6078812e816b02d400480b88a7f0fdc847448d835a0f9409d81d683c306c40f04487849e0b8c169440b890e163424641378a7e1d1c3c441318262002c09b440983da00dc31c8337041501d620583a9081101ce03a800700e543d602b80728e77010c2194739800a1cec39c50a985c642a23b9c8550ee543ce3168430a1e318bc33550ef83de089a875c1ef21d543b60f78661044d43ae1b58228a1d307bc32a8226a1cf01f416280d6a1cb0c1c1e250e38b9212a2870c6ef0e41208e17f83768e7f010c099456f8e7e208c2b750d7835e435a86fc1ef0445437620a8436a1b710540f6804500454366319849d086133762e485b28ecf21643b3484b90ae212a25ac4af096a153c2d94cdb99ba336c2d947e58c76011421a479590621f92079c0f307891d163a28794810306d404050d78b660ec40e850d58b8a119c26d84a4a1a712e425b82d2a1a3197c11450cf83de08aa866c0f102d941ee2e3907aa197035416950c987ba0732863c127022a008a862c1110242008a861c24f05a507362e581cca183178c0d880d503c542f60d790bca17707bc330822a909f1f843a9c8530ea51f8e0d790ba8ed3042c3f1884f0ed11f062e284a48e9b1d343e050bf90b21f7a40dc6610451205e43588168f4b217c3d247478e8e206a40ec81d10661f2a85ec5cd21770f5c0e750b98fca20c43c950b787aa428285ac56f0fbe2164410507d8b9a41f2859c7bd10aa1df2858c7df10b220fa857c7bd10aa2182856c24f059d42ae83c8864a1530f5420050a7872a4202852c0a9039d428e0f881f3078942861278292a13f0eb4167477b84623e0a3a4c7490ebe039a3b0c85f0ef51d2e3a58760a13b03e40f047bb90be1eea84dc419083616ca84cc4e70a7d425e17f9095849e0f641e25093835617040de509187b6046c839508f836205540f0508d8c6e10da845c0c51e2d1ed642887b48f5f21ac3d7508981e2008a843c1b103c54216275852890bb217c42e478590d61e12841c8730f1b20cc3c6486990d621a2840c3d3080141fe1ec828ea0fb06bc056907b87ba073a83cc74b0f0141de07390758ef6217c3ad41cd835e04740e65073835e0732838c673078216ca837c46d098d) (ReplayFast.packedGroup 6 0x168c2f7483b907601ca502c03910d7016c038483b907606740cd9111140a21ac8e591fb1eee1c4c1a38f5d1e6a3e04906831b1ee548365eb85390e1a3e0a8fdc0331fc247ea905c6ab21dd481e1eb9072a40b0fcc0ee483ba22228148e5883b240a30fa901c3f703b947ee0ce9202a39b1334233916d80f602c2888c86b1ffb016c7f4c03300dd28167bc916d14093f8602c806e9fbf27cc0a48a1a9fb73f7c7f48fdb046a3f827bac5cd039521ae7698f79240e21ac0ce8a051ffa3dd423e8f7923ee473487c8a009ffb016c4288853240528165028f77089a3dd2502c05b10a23dd422d8f7c90d73c4c7bc8a05240e21ac90547378c861cda7f9c501140528167bc91f71fe6481c4358a049feb0afc888480b90161f827f9d2072396016c4298ff30332480a7f9cf5d1ef601247be8f351eea3b4c7b7852101de009c206807703d247ea435c86b00b621447fa8ff308b63ff2905cf7923ee45cc5025207a2da481c0cd819d22de3de48fb834713ba3dcc79a831b1f0148262ee81dea40f3de48fb91ff22da28168e58a05240b3ddc7bd85351eb9480e7b78f73046e3df2900c523211947fe02d91fca2e7016c428516d807245cc31690dd0b0647f402d916d1ef147f601c806ea3e720bc26551739ef247cc02d9172a3e73de48f991729aab11ac0404d539aa635542d951f38072472c7bc844b06fa17e486e91fd033a47ca8fec5830346148c39051f98bc6077a8fac47d084517d62fa8422a397472c8fc51e18d6619aa8e5d1fd00ae472c42891e1006647d47bc51fd80ae472c42891e1006a00e40058f7910d606540b7817307ee421c2d085970bba161c389852ca3f71cd43ee51f980ae47840058858a3eb06548fa91f79e26036c76951f59076281a8e5d1e10016015c42c80570326472c7b94ff588be11647fa51eb8cb2112a8f0d1eb00ae47847b951f39efa117c7bd51f188fa43ea8f7c7250daa1c8a8f5c37f00ae3de4038916b031a472c42884cb239a45b48d5883b23d620bc03a8c1aa3d73cd47bd837f0c5a18ac7ba8527068e3e04280831b17a9472e7be91eb0996472c7fd823f1ee147b63198434a3d7214c7be91cb846e3dba8d5c5a10b5213228b9cf7d08aa3dda8b6cf7b08a63dda852c5dd210d41c62e381ca9fc716842944fdfa0e23f8c1198fdea0e308dc11f8fd89ff70afc7f8c65b21dd21ae4358ffb089a3fca435c45908a63fc242fc5db229d21660b7817310af0fdc42ac5e3210d214e330844a90a3194c225483ba1ee176c8e5476b82fa1daa21bc415086d088e031822290731ca48384837882a47aa419c03300d520c602a806a905f193c8d5482d882a45ca409c40f22d906f60d581bc83ab06b40ea41d9835a07623edc5cd214907f60f381fc837f06ac0df41c1835607020dcc1ab037106ee0d581ba884310342104427881a109a0edc1ad03b5075e0d681d6843707a410d4445881e1112290c45d0a411f363ed87cc8f1f1f6c3c747838fb61e0a3bbc7db0eed1d8e3ed87628faf20cc3eb48039066204a3ecc83310051d0e3ec87428e8320c43a047f190621fc23aac8310ea9200642888008f4321443d0475f90a21d7a3dec8550f791e7e42a879e8fab217c3ea473d90be1cf23fec85f0ff91fe643587f88f8721ac3e1446590a61192405c85310151d4642c87508e6b215c39a45f7907617da415c8390bed20a641b85f68b2b20bc2ca482790521652412c82b0b291fe641285948faf20b42ca47d5904e1652232c7f908c90e9e3eb83a68fa71f4c1d347d18faa0e9a39ec7d1074d001639e80048e6b1cd400247418e8200123a1c7430009446e0d7911aa31f01348c751638ae6458a8b4c06522d10df620b837c845707bc115514983da4522888c1ef2221448639391208a8b106c2a2473b882a1cea854c3f12151436620a90d8a1e7105487950eb80c643aa878c65521e1439e02f90e6a0f706bc83d40fb836603ea370c7270dc109660f88258844b07bc11241c9835e07220e5c1af039507460d781d0841b07b4106420b83da082a103c1ed040d08260f68208886710542194439882a10e2339c7290ce5112e20b844a861307cc18444f5883613d2102c1ed0409077e0d881de83cb06c40f241dd8362077221ac415086910c620a8430a1a3018c86851b18cba46c28c0c0632301465602f9194a177019c85d47e5882a1f928f5c497086947a61dd83b506ed088e0f7822302d2035a113c0230c0e089a8f3c4eb0aad47960a68022a3c7015c8f0c19300e143d60c990f4a3bf1b5438251dd80b207bc15e8226852f11bc2d9429185220eb414b51db8b3613328ecc6ab0d95475e2b180fd03454756381855a8a4300bc29051d3825a474600c80aea39f105c2a4837ca39b165c8e5c59b0991127e319849ea12f0fd484b47818f020e9c41987d6a39301648b847998fb21e628e3c5990aad0d961b283c4a38b119c25451c3807245aa8e0c05900e143460f7837321a146fe39c87eaa37b16a42b051bb8bbe156a8dcc1ef06da197c112518b88ce131a8b8c1ef2315203e42f880e8a43103430d91708887103c22145178a42145a212c40d084944c603181ef06e644c2220c6430881206e0f7881aa36f033401144438a6a110a40dc36b103546d603d85b2a317197c8c551b38cde1a3a2a9c199233915362a9854ca2cf01948b345158a2a)) (q (ReplayFast.packedGroup 6 0x3542487c3af07820a4c65d8ca7121e4f0a9e3c20919414f0e6538235194524260d981b51212241c011490f836606d40f78023082a32b49e1890f278b099465053c383de06cc0da8c57006e008c8bfc5ff0411243e20b8cb108a2243a2b7c5330ade45fa9e0c09d037d4efe34186890c294ef631986310a494eee2f0870302d2156a92ec12b24b94ee60b0816700454ede12a82d2a76b0fdc2f0816903c14ece1fb815503b94ec62f0815703bd4ebe2f0815703c14eb61fb816503b94eae23393a509454ea617080eaa74f074490084a6a74b18dc90090dd274702a40e842758b52168c2ad426f84ea0e7c13753918aee4e428dec5df237a1342410c4dd10414e861e68093037d4e7e2268e7aa73b16e4372872d22164e6a2f5c5d90af217aa9cdc4e70ace142a9ccc11b068d4e5e31886910c161bc29cac639041911ce2c884730a110b562ef844909a10b4616a83b505a14e4e2ef81510afa156a88dc11d22354da61ed9368a723047429351e9a3d20b3a9c7c5c721214e363e187b8a7170d0437692a2a713197c11253878dca0c8a9c2c10d270713cc07d538187e20bb29bfc03500dd4df61f8937b87364d129bcc2d92615420e2eb83ed0df2420a9bbc3d3072a10129bac05f21bd4dce8d084caa6e346c44298376a6df1ef4190536d88de02029b5c08304d54da608d81c8a6cf18d410452db879a4b6c372878310ce4d029b2c6db09e94d8e1e98404a1070524399908303b54d863e787a304d94d7e1cb8404a6bb018c86f535b878e0bd41c081f7063e4cf413a53598c6a081a9abc7c70fa54d5639e87c506b11ede3c687b6a6a70844157535187ae4bca9a7c3d325714d36270934b8b0a17c29a4d34121560702968c5c325a144a61eb9128a68f0e94190534587ae10129a1c3f105ce101a9a0c67f0b7a1cb299fc46709454cf63de87a6a6771d0441553398d161a1430a53378b0a4cd626f85f0a47b0fbc91e533385fe0d12998c63321b94cbe40e835ca65b048c294532b8f8e1e22994c63708694c9e32d8224a64b176c991c4df0bd54c8635582cea63f13bc07d531d8f06205298dc39b08094c6631a820aa62f046c1a2531587aa0b8c972531389d61562988c4470c294c3e108835aa61b0ba4985c39b00e94c262ec857b0bd94c1e2bd90f6a60b048c1a252c38bfa4b0a981c5c72603161497fc5db0bd94bf62e3915ca5f70e5c03a52f980ca433297bc5dd0a7d1f4617a82110fa24bd63da82b0a5e70fbc1c88404a5e30fac1f68b16a5df04040de50afa15e0c8a976c3b5051d4bae0949072a5d320442835063883e159483152e78bb215e42f652e587e2101a971c3f105a54b862e39206a5bf149c29280fd0dc607048598324956306ac0d68ab0a5bb0bd43e74273862609ca968c5d925a14b269648484a5b70f1c2db809d25b304240e052d78afe4b562e185eca5a74b240e052d18ae617b2967c20f059d4b3632a8224a5974b1c0c152c990021dfa963c7610ee14b162948525008647b2961c60b0d1d42061f7838921014b060208204a57f171c3f152bd840e08142fc800721dd4aee2e381cea5730fbc1c78404a56f1d7c3c552b58302140401790b508494ace31792b1806e0822957c03b026a06bc0e285b2a55b18b421b508980ba4222164c05f05914aae15a87b50fa148462829210a55318ec41b4ff180be3fc2953c7cf0f4609c2952c6b90cd54a8e01e8208a54318e4103529f8c5a19aa94ec63b25114a060209280a537178484346d98db20c228c2c03b23094a660208639067e082a94bc8190a754a5601f8432a52718ec0228438a52316cc07a84f4a51f0af4176528d81e20cd4099528b8a96214a944c04521b9151e85884228a87151c2a185b2a50f147439d52858c5a20da900c043240120de01f8836a507200441244c38982130a940c62f24ff0cd4105527d8c4e108a93dc8670e5947d631391f488d311a433952798ca619aa93bc2ff06f149d636282f0a4e709dc1e2516b806e45aa938c50b24df2044413526d8c72082a935c5970ab549a61ec90a0a4cf053c88f5259806e016492c52658c5e0822931c4eb226946ee27591baa4c317248e2525f8b4217aa92ec6ef0a55496e02b806ea4b31954317822921de082c84b8208a4af18ec1055255876a0a4a929c6c50cd5494631d8208a49f0a0410447ef888614d42b7c56f0fdd46fe0778077004e103c8df8442a49b00dc102524b8e861fcc22252498bbe155a923c05b00dd49162f181e0a487046c1ed92418b9a41ca256c7c506b9129e253859b095948fe2cb84c685930b2432d90ce9fe30b247f8451987ee0de228ac5190a29110e0288442a47b0e3c20045f5805611f42fa48078f521f422fac4d71012201c85f91050be9031e026918f054a031a91dc2ff068148e632f90eea46f095c30a52358b4216a426652338dde1bb421c52318b4e16c4264522f8c5246ca916c523087148ae21d84caa453180c3475227a3e211f44055225a1621992911c3f3080d48863778524909f187c03b802b04ce027c4278422a43f0fcc42a521d8b9a481a87dd0fb1017202c26b4287850e1adc176521b8c2e199290cc36702e5485e3fc8778a42b0fc420245718ae21482909c5c50945045e08b80faa3e300ac8f852118c461092907d20d166e04ec5ff520d827e04f459151fb8072472e3168434a223) (ReplayFast.packedGroup 6 0x333a676c60f0d2d339e1318d5099cb34bc0da81b321b616c42cf84a503da318c01b802319ca32740da81b303da00dc01190db1a4e11f4226895c99cb105c6954cdb87820edc0da81b101ae13141674751806e373a26bc43b191d000e226802b09ae17d440480030ea2027a669cdad19a63fc46b04ccf8d661a42665c6290cde1acc33085b10b3e4a7c252868e99871c0c1bc4cc18e1e156a65fc629077a16b433786150e2a1c3c3704cbb8d661a3a65ac6bf195718a43354ca38c5248a4335456f8a0215ba3abc0770ead325604e89c0991f16c42d384c6818f01dc06c80c69907010c34c4c7b8cde445263bc1b30362152c0b74c7383fe0a3262ec63318b7125421a491d836606d48c9490f8c061a5a462c6550cd5213e0d983b7077a06c40b78177032e0dda1b6c36d1a3d1e4606f847d13911d164e38abb0c4302545b9436d9a7a23141d783c105260db448786210b5a167c01c80350a4e16c4255874504ce1e442408b7316f6213c67a8c9508b233c425b8cf2909f140469a47918072349a310c90f075e0f0414988c506da1d141338c730c42120448e8c770086323c238859f0b5a43cc42785288c430db446283af07820a4c3a2890f18e612dc63d8c8304ce009464a891d18ee010c62e86210f221d4c64c84bd18b5326603b80d9013d32562d8859f083a113c2558b72991f08ec6434c7384ce0ebc1e082930b62167c2548c7f08fe037c4e4490f875e0f0414988c506da243c63146218c42099c0fe823904760c746398c870e2a323a487c7450072349c2cf85b1007212ac01a803704ce12044878ce5170208b4673865b2415243e5ad84b716e6243c62bcd2b08a234e25adc90f006e351c7f88f1d1391243e01c8037006a1c4c0d78abd075e167c1de85ad069214b45ac810916f51d162d8859f18ae00e401b80350956333c650823b196e1d144878d9d0e263264656859f0b5a32d4293850116f5243e64c8cad0b3e16b435c84b719621c4c65a8527089e140461e47459932328465683af0b3e0ef42d68cc1069214b43a2484f875e0edc35c871508062dc2424c481109d210e37483449073211c3ca842286db0f041db890f059e167c2d385b10b5a20e4462800d001e0ef41b68843083a247411d8239190e31cc32a862d22e2185438a86e090870db462b8267075e0f04149890f1a7e19b414c85b10b3e12ac63b91a90902210c42589c9232232521b6c8c5006e333c2cf85b1007212ac1d783c105260edc48782cf1a7e06bc2d385ad06da2474656823b047236946c591c9230245f46d98d0b1b42156c29b8ac116fa02544e6436d87820edc48788c5006e333c2cf85b1007212ac01a866d059e0a6401283af0526169c2d6836d194246a424088431392212c06f86a11ef2191c8698d5286db0ebc2cf83bd0b5a08ec11c836d090232dc64c8cab0e2a45f4660852906921d16282831d16b50db630f866d035e2af43408843108e212442587950e8a1a8421381fd0c7e1914084822919da0db467f4c9587820edc62b8c7b01be434c63f491d923a011401c8c66923b31dc01b8d50921f32544878c67121e32546b6823b21de1954643490f993a167c2d888c5007212ac1d783c1052632546678039121e24746a8490f807208ec116890f090236948748d60992b167c2d881b50366436c25588c5006e0ebc1e0829318ae099c63b891d8902243e5a782df139124262a48378918b0ebc1e082931b9e24741d783c1052606cc1db81b5194632546678dc312120b3c0f78023118a32ec65f890f196e1cbc3958cc30e0e330265dc4150902349a462cccf035e231465d809510fd24266678908844f07bc11349099212329c2d881b30b4e06d466581ef0046105c2684ccf999e4f1465d4c95994624741d783c1052616c40d983b70b3e06d42558415004607bc1678ca7199624246678c951975333e13182671ab1332e66582a5054235d2665c5b10b4e167c2d68ccb0546336a653c1b50362035a651c91d075e0f0414985b103660edc2cf81b50362360c6538d871a9a359c13484ab082a008c0f782cf1aba242415680d7199d24761d783c1052616c40d9859f036a24746c18ca7194635346b384a90956105401181ef1aba18243008231254a35fa6b3cd4d04d206cc0da8dc3090235e420a80230c0210d2651c3af07820a4c6e74c959946325465082a104ca242248ec3af07820a4c6b893c31b5216c40d9859f036a45fc1338dcf1a8e2474011891b0d7212a46b3491d8b62169c20b891d0d7213226e7c1b3036a373a9e1cd71075e0f041498da90b62167c25e84a91ace45fe651822d046a32849328cb69acf06cc0da82671b86367423f90db1ace08b47bc4dcf841207b42ff80229b8706cc0da89111226008a6cecd9d08fe11ec6564d9d996612046ce4d6d98ce08b46364d479ada08ec11a8d469adb355c1168d6c9ae30ebc1e082931b5206cc0da8d711b9e008c0f68dc29b9f0ebc1e082931b5235c48bf8dc3845a35626d4c5b10366167c0da81ef004610542ff84ab278632ec6d482091ab136a620a8da90bfe196c131891308fa370c11d92a51b9d4f0e2cf85b1082a12ac9e1826512264f249e393cb847632da9e3c59f0b621054255826512264f24656847b278e32ca9e4c265082a120423f8d9d047636949e3c6b912394f0e2ff8415278e099c48984810412))) (q (q (ReplayFast.packedGroup 6 0xa9433686a08fb706bc3ed4db387ae07326b6c5e31ad9349e31b8d2690a70114928406780ce214a6d6c045229136a61f993ae9b4b4d1c1354da18b7e4f026cec5dd0b0217b26ccc7e5093e0a326c8d073039e01e48634d8b824e07426c3c5b902060f440de4d838dfa1c049df4d7f88ce136c2664d798b8a13842f44d758b9a4e926b8c5bb274112762df849c9adb0fe406a81e49acf05a49014d618b8a136c2f44137826e075a6aec1d9256e03a26acc4df1aaf13342cd85e89aa7175409e81d69aa30b9c84f84029a9b1bbc9964d4782aa0fdc1ba4d3f8b8206fa69ec46709b612a269ccae1012a305269ac4db0bdd124624884cc9a5f13748e2449d812a06fa248d13700c2131a1a7c34f055d0d86248849d0b650d7e1b083a106bd08ae11581e09a5700ec0e1918d2309349e021922c9a47197c11444cfa2e6177c316855f23f6172427584ce9a171724233926299ff0b7c1f582b4998306cc0da8cc0909f01948d8884e99eb0194427c54b109d339602e817699b7018466d4ce38ca632d2669c0172239332e665898b02062682665c109020a2612660c1ed007a008a655c38d073205c2349c03d0d25329e0208cca990f01146654c6d8ade34f23a8c05f0ea1319e6338c868adf15bc6314c6798da08c46334c5b82ba068a2d3c6c10b4d1d460da81b1057a035a349c635051608222d3c655195515be34985a71a3619542b786c1195515be2d38d1b00b215bc68f80250ea233922d3c56f1a4608cc11785a68d2715bc6918d39047a08fc2d3cd1519ce347a2b7c5a70b5a01cc0bc8199033a064c62d8ca703de45c467a855b1982214c3498d011a5634d46718d271a8201442b74cc18caa0e4c1144ca780e6064c0ce85a70b5a334c6538cc122e533e6385855a99a7329c62d80730e1e064c0ce819902f247f46808d1b1a5634d46718d271a82013c227856e98b7015402c805b18b6329e6538cd319ce345262dc5a70b62316a3a8c28b0ea1316e62d84d099cf00dc6654791836606d43c84cd39a3608c469c4ccb85064d9a65fc82f09a1231e4638093120d270e4e1809d13bd32de1e083af035e06d405880b5007a0a3a659c5b1035e167c0da80b5015e00fc2514cb181761322656c3350a51247635582d28d6b175c0ec436d8cba112a063c5b10b4e1ad4063836d0d86247415e8ca1098d323e33290b123e12476063836d0d8206d40d88d391a36318c02a80d705ca1d441188d1486db2474063c6b5191e1b0c35f80c7004a318c1b6805b00e6067434940c787820edc1698d1f198e327469f8d39046a031c68d8d2b1943019c8764c8f991e1ad665086b50d6e009463185b10b4e43fa653cd1f1a7208d468d4ca18d6e247648e8024991f16c42d384cc98b7005400b864f197d315e314864f23c12d6e0128d1f193a0364663891d80aa318a349c91d0d26114422e8db6923b36646d284571b411a4e3498dba8f2317fc300802286db18cc01c8c5a804b009468f836d03da07bc6a3436d98c61e4401b836d1962347a3c8c36d18c6347c0d981b5004608fc11d823500d617fc48e8d151a36348c105838b04511d5e62b8d268d27113c6e2436d9a720096012836d0b620f042d383b70c521afc335864f0caa194c1678ca709a100961b68693004a1d5c3c88ca11b7d1e4663186930eae009432d8d1f06da08a43c88635006e082c11f838d1b211e463ab87911a3d1d5e631869303de33d45ad8cb30eae115422d8d988eaf32cc5ad8693004a196c87782991a3e323c06f869b18c607bc67a820f195a36646698643009a1d5a656c1b503661a4c0f78cad0046347c64780df0b62167c6318cf5094a11f44484cad9a3e2d6c1b6869318c607bc67a80251942323c06f9227195932ce68f8b5b0d26318c0f781b3036a105c0118037196308ec68a4cad806e32c25adc36d0d2616c42cf8c6303de33d4252802519423fc468f8c8f078206cc1d781b51b4a11f49188417004600dc01a828d1aae33e41318b5b16e611646e24ca19fe216c42d38ca0991f1a4c012836d0b62169c7f88c8f196e328666584c8991f347c34980251fe2318c0f785b10366169c0da8c8f006e008c20b84c8991f08ec650402599ce318c34981ef1a3e06cc0da80251b7e323c20b8023006e1e4611d8f78804b318c34981ef0b6206cc2d381b5004a00dc65640259a3e318c3498ce7004a16c42cf81ef19ea12941e083af051a33fc3c88cb19b4a08ec6a84cad8046135e20b84c6804b096c3a88cb303de33d4656802508b632dc1318d56804b07bc67a8cad036606d426b8cb1082e008c0128cff01be098c23e90fb1aad33fe9e58ca099cf16c463186930b4e19541148cff098d32ce65982631ef132b66738cac99ff0edc1de917300e633ce1c9815d1985000e23e800299e304149ce4ce59a2a08e46914ccf806a068a349cc631a3e0f041d783b70b3e33946788693059e323c6a391730bd6101c5d446938d2633cc6674cb18b62169c2cf85ad1962098c6a94cf199ca347c6a38cf11a3e346c1518d3e999f131469546939a3e0f041d78ce5051a0db42d885a70d26180430784cd199e351a349cc630d2633d60d981b5082a00e401146939a3e0f041d78ce5051a0db42d885a70b3e12946a38693099933ce21d8ce51a3e323c6788d46940328044d3809d138d33c61b6866f075e0f04672828d0c52) (ReplayFast.packedGroup 6 0x2fdc9a390df26ea018c6f98149185a51be2be94768d0b0cbc8738ba9165e03141f482ef12a6255ca378bf705fe0ddc1ba86f3027205740ea8c2d0f1a175443987330d3650c4901868504a619caa37cba9042238bc5d48211065e2cbc0628f1521d3015406b800900dd439e5d48b2f018a0f6454390e9041e1d44a3782ff293231948738df4a8df2fdca06c385280d43a654383d921d20bfc1ba927318ca37d463183c500ba094406b527387b2015ca37806aa1d32ea45fb940d27850cbe874832f05fe351e0aa92731a8d0cbea458ba917ee084487481b105de0f64a4d8277050634747c983c50e560cbc7ca549b97ee08441ec93af1f0e3dbc616823d0df23e447cb86670e0e1c141818342a87717041e886750d1a1cb4a1d8c22a8af178c0f09457210d502e11e8f6ea1d3502ca4582ff21d249ce1bc865f21de017c0ee50e985fe52640d883d902ca43a4632927322ad52661ec91c128df07fca37540b8362254c4ab83d928160bfc1bb94332862480aa4bc3d903fe04941a0540b97522a1ca058bf6a92b08441c28e568ea31d44663549380be018c78854918afa069a84bc03305192d6e84b9413036a31b45ad80230cea02ac65b50e7a1ce0f12a12c3d9078a509408f911e8ee3203c3b8548f801605caa46c0590451522e86f937500c60772a44c56b0315521e8b291e2a90b0b9412790caa2ff1a2c8bf548380e638c2865c3f9219542662b39098a38b1a348e254818f5e1f0c158872f06b54fe6a4083a5055e0ac405d872f27f20792a40c35906b604e439781e501760adaa3fc13b06b951f609c81e0a62f172c98b5475a64e51d2a3dc5d709190936126869d056146f603191bca8f302b42e691c4a45b084491651aba3561562a3bd3892176437c031855ca8eb42ec9ba84caa8e704fc37c835ea8e30abc1d28358a8df00d41a0546d86020d0aa35c0bb041e0b42a34c7a90f15519e58893a716a551962be8724a1971aac865542f8f561354a175463962235c45a2546187660c048a29086a8bf177c033545d8dde048c1a3545b8bae3574269929d094d5166379869b0e65515e0a69144a8ab139c0a48136a8a7095c339545189aa4ea2a27c1f5068551367d98f7304d23b62a25cbbb0422302a78fcf1f259a3c52a24c3b505294cb634684dd0b924cb2a23c05500ba0682a22c4d5083e102a9ccc1f50dc64e62a21c6ab09ba1b3aa1fc5e30d5650faa20c1f5068d50fe06a8820a87b055c6b6543b90ca41e424e543980be43baa1bc4d301d150d62be837b19421fb2a19c72904a60f12a18c3d904021bb41a1542f883e1f64205542d8bbe20829d3c5d7274d47960a991e4a85701540375429971a489c58353f3a7e62f02a13caaf018a2b3aa12c3d9078a0d040ff911ea847080437683468e931d243c554218aca4262a0fc2eb0d9950765889227155d506e5a99227159d5006a008b62a28b03448a2525b8352496c0d154198aee13ac8af541785e61f3aa0ac3e903b146de06991b6a82706cc1809094a8230abc1d28362a7cb033c9f2540f8b9a308a9d1c125274550365d48bf726ea502e1c29404a81303141f492ea8f9b1f3443354079e324dd47c3540584223e1aa01c7a90efd50069138adea7ff07fc89253fda26e001c8995027922a18541258922a04b18e431a82eb204a1cac81353fb87b21a2c1008294a7f304e41af53f782aa35b29fad3b903c14fce0628b4aa7e32f045a58c1318aa03149d253ef810634fa9f6c06321dd4fae1dd83ad078248da9f4caa10292291a9f3c3bb075a0d0a9f2c0c900454f8e0878022a7c329ec607813d164d4f7e18186e093070d0c1a280410411245648a89190c2925fe4bf89830c294f762de85c115f119ce2368672a7b70c0401153d98dda1c729ebc3d9212a428c1818614a7ab16e442e872ca7a71ff43ad53d18ec2489a9e7c2cf27960b4a659c59f0b6232cc2545237a14648dc1e253cd807a49929e5c05f04514f260e79073007644ca9e3cba905be3c5c5d48bf726ea4f1610882df1f094f0e1088f149e3f3c4c78f82311bea4d1c78a4f1d9e3a3b5c7cf80db1e2d4f0618183c4a74f03140ec53a582920752908d2110691135e20c84d6a73b0f641949272a72700640b95391817604e40ee53679c623e149a3c05921bd4d0619483c4a65b020c8e25317825207426c8c5cb1b2147d633f91f4a5df094c23452eb8baa076294fc3dd015a0a4a927c03d249d36ee1ed8dbaa517052493ec5d503ad49462d484a2a463048c295522d848207d41a3834301fa0bcc0c5835b0ac61bcc39052278b824e8290cc6152406087c1bb521187760a52905c291052a093c17752038dfa1c0430a51f5812e09c28f8c26d0e7a07d41798342a3c31a8c35386148a330bfc28c5193810603828c8c3db20e546362ef84cca2ff0f641728201049e0a3a8b8c0972751452635286a90c2935662e693a68beb11342fa4d518bb635622c6c3f11aa111ce2c684728ae311742b8511d8c82486a678c3cb19e143fe2799392a1f713ac9c8484981b22122876c3db262d434e1e492ee805300a48fa50b181ee4862232c41108c936861e68da09aff176c6bf4d618bb6358269fc3d11a7d34f62e28d3c9b9f00c493e4c7780ca31da6e2c653253d370e01792109b7f0f3c9a04dbb8b964baa409c0652515014602888129b6f0fcc85242a58c8e)) (q (ReplayFast.packedGroup 6 0x4f7e1188f86a597015402c82cca4e71abc11482cca12b0b7c5d44e499c9208c472a4f6382064e6a691c00f004204ba194c3f308090b1e1d98404844302540dd41ff85be2f0202fc32900be0fc4a55832900be0fc41fa8bf707f22cbc1108a87027607fc1bf947b0f121dcc0c481830f0e1d841ec8c3122fe0b1c573907d1b76527461484390a023d8c8f18e34858f34fc715808318461a348504221873207fe194805f07e20fd45fb83f9165e0ecc0ff8a8702760e147b092731c6507fe02f832907e207fc1fc8c3122fe0fd48d082c7165e175c5fb895312ae0f841da822127be1de43c281d7027205246168765278e197c33942218652017c1f881ff05760fe41108c3115ce2cbc2eb83f517ee0f841d983d9068a1b8ca1d9269010634fc3bc878503ae04e40a48d2318590886194805f03fe0b1c15d83f1076a0ecc1ec907d292e046c8768341044230c272cc5a31be702840404d238afa46840d293c700b2348a110c20118461f9460d895312ae1ba437786731852088432a841f00de39e4746823f1ccd07fe194805f07e252ac194805f07e20fe459783e107660f646188df301761ad43c3876127be0d040ff942b212938ae1e8849c9be71aac1684c7384663962042cd210f1101fe37790dc80bf0ca40428c7300be0da471583fa80bf31cc107808517520ca41f08ca105be4b2c59783fb018a175c9d3837118621e2c6f987b5150e0adc34d8d5d09a6132c02f80d700fe00242ef806b185a4fee09e8e1aa5970fdc715d37521be018c8fc4df3810a2ea419483e1165e03149d387870f161d7c7154c7398e602145d483291be60fdca1c4df3871a0fea639c08506524b2c1fb8bf718e62ea417782111c5e0ca41fb8bf704223e1c1c28a8707660f649fd83411be60a049b48ae6a7f7254c4ab8035021e06349f8d14523f137ce19483f717ee08441d99431076a0f641a0834505020a0c6f952cb98e60b640428ba906520f841da83b3165e0fec06293a718621e1c3c5878d0ebe21cc71580e101064fec9f8837b24e638cc72292cb0d761cbc72053f18bae254c4ab86f30e661a6c37e87010ce54f7e07e811b15ce4f161e89092a12b0d140d487131e3f4b2c7194e2b8ec20ca41f083b307b20384041936915ce0f44849849d01fa308c1a083450d1a1bbca2d4df38dde0f6414a81ff1852306c86e8df3184613742534df3812a107c7794c73810a0ca41ec8ba907c20b7c9e28bf707ee38c459780c50bae4e9c6ae8f1718621e2c02a875f1e3e47f4070868d293e3e6a5adc6670e4502161cb808495631374366476589e21bec37493de8ce74ce43398614810b01d419483f307de0ba46098085041e4e249ba90df268e018c9f98ab0810b0ca41f782e918260ba419483f3010a2d2c5e0832f818a4f0a042c2e906520fcc1f782d901762f0410893f1280e526c1c28139154a021408d876486532d6c1c6832f06521aaca58432996b652b4a57832f049e0b4c02f8399279e31cc32a83289a3f1be409f8e2a96b752b4a578d1f12a6255c1978df3043a087c5ad917f186137ce19794b10d5652bc19794ad1a3e2fdc84a8b2f0bae0fb412782d3279e017c32f86551be61c8c2b1857d0b0630b461486f928a952ce27381369be72a1c6398df2a963347c61854af9a3e0cbca568c310d5642b2a56c32f1a3e52ae1728c308653318c19454a18b3a464284ad0c1065d0ca67188c651c7a425411d83291c5931ce1ec883318e52d6e5ad87270e5218529e3c57d0ab9443e2288e969a3f0e5c68f4c7398e601aa68fd0a9065d100617f8374865f0cbc20083971a3e1004a50838d291534863b981889a3f2ea416f8b2f018a0f6469093c71a3e3c5c17f83c5221e38c2a50d4a117521004197838d278a2fdaa54c2df04223952a53ce750e5639c2a52c5e32947078402e9086a9430e5c200549d87b2049405381c8a84b01ac419803503914e768a281dca4cf31c463a823f191137e62cb859b09a137866fc8de101b639aa78fc07d226e0a4a3a8c211070a400a200c32f0ea20f642008ba912ae0b7c6908d1f1e3e0bfc1e2926706f2197c877805f275a3c5c0628b2ea4cf3e6478f82ff00c643bc32a8fa3047a3dc471881ff24ce49ca78fc20f26cd1d461ec840117520f64200895705be4f146908d1f17ee0bfc1ba8e3100ae49cc0a79424865f0cbca4e8397071a2ea410790df26ea018c0ee8b2f018a33243a8939d1e3d5276197838d2939527e23e8c22a93b0cbc1cb8ba928732fdc108839900e638baa11c65f287137ce1c28e32956337cca03897d86ae3c8a27ec05509fa01aa3b2d0e9033d13f600480d689f73d8471991652201051627a85b2828334fc085d07501c1021609c83e30afa05e4185898112fa4fcc5838b4b15621ad41e885c10bae05040a287870f161e3c3b087b51a7e424c24e824d004e021407e80050e6a508c0d285df08ca1d942ca810b09ca13f427b84fb0ab2157c809549b87c64fcc5a586b50f161e243da87c7056e1cbca0853f187c64fcc9f88c5516961e2c3c486f902921ed43e39410a93338bc1178e2ca59738bc11b8e3ca1cf0f449659092865b0cb41e246858f861de2197c32f07b21012197c2d907b2255c4a98ba9065e2cbc1f480c521ce1a14107949905fe1d44a1993a70f161ed415782b704921cbca1892031a860f12a4ccba9018a) (q (ReplayFast.packedGroup 6 0x1c1ca1b86c69ab303149d3878b0f121d7c3da87c71ab25036a328c069ab350dc6ac4cffa882030c42a93ab07d6498402f80c307b60ca4a3387890f8e1e2c3da875f0f0e21740419317170a16e458880c50dc606bc07484d3281a51945b182ff28e20abc67f820f0d360ddc38386c6a8e3134c0418249073e0f14396859d0b5e11fc2548b7ea8cb04ec108838528e150361f78b6304225032a20c05f29554eae02f90270dc651042e69464a4c301d416c805f0186215437183db065249842e693ab2716524a930c6e300be524c125824d24c24eae1f58b3f274e03149d5549387d62c4406293ab28cd5196371805f24c2510652b8a9705ba4e2e125824ca04f0f6c08d936926ee0ecc9c548558186017c5a988552882409c0418097217a2ed2a20c3db02364da49bb83b30d260d02813c8550c6219d402f8b53079e030c1ed832914c6510416c86b70d86017c5a983cf1632247c37186e90dde2eec2dc872d10b6218c3c2875f0f52038413880bb0746132c6a98bbd231a111c2369026a883298c58c86e308060fbc5ce86ef28f62eec9ea878690ab017c5a980c310aa020c04b8bb5280317346974855818650042e6885517695006061885524c22ed29d5d2b701c1498637783db09ba4eaa42ac05f16a61b8c6df88630ebe51445d7459384e24a9c3d585930fb212223a8c2dd16dd0b1ea01827081870b1c0618ae6869f0bac7cc42c781860b1c1e98acf00be52d41f9834e858f0f4c19480c328ca500456742198cea042e26e9260818706ac061805f058e2ea45b783d101260b741259227288253143a883a9021602ec0628855165d085e10c82172675518e02e816ca8830f343bc87a3037251041354751879a0d0c1a281f501fa524a163d4cb058e0f4c061805f28c61d4417f8343068a07d407e94ad07a2424c3bf87a9171a024ca0bc24b04d51d46a6582c728c60f4c06187510496024c1e6805f295a06ac91387790efe1ea413581f518260d0c1f194168ea3017ca6582c728c61d44a58548b8aea42123a8c3f316c6295ca5682ed29161d42a31c2c707a6030c02f940107e6100c16c946305fe0d0c1a2898303ea03f433487250ac6533c1e680930496524ea4981b8a99f017c52b83d121261df43b9818502724f0c0ee546387a60b1ca0083f308060b6406181ab07a2518c049824b244e1de43bf87a904d607d41a182f307d61f3aa31c05f14ae2d8c1c2821128360f443bc879b21260904a20c0fd2881506e1f187af0f86178c9fc540187a6030c02f840525e60ecca008343068a260c10881f5008217e43349463044a3c7c4188f14858f0f4c163805f28361df43b98a6307a6030c1a280fd080a4bcc1f98b9d163204eca66c3850305532e0d580c300be51945d48b6f079e489c04982dd04961de43bf87a904d607d41a3811f298a0d0c1d492270ef2254c4ab94b728ae2cbaa64c3e9274d531617982ff0f9e0f8c5fb546587a6030c02f92b9080a0ecc1a189830bfa17e431793d928ca1c12061d4c501862b9aa63d137000e451a085c2dd02155316061805f17522dbc1e7922705ba092c049877f0f5209c461886750dc62dbc5d482dd04960934611895312ae1bb437491e129871374a0f42fba28a0bea6e7c47b1b9d509e1f99086a6c71724251469f8efa1dcc0c2434f85da100a17dc5e310421bb437491e0849b0f3c6df914d23e907e62f188208187030c1f993628187093402f94b107a610141f781f90dde030a0fcc05f049a0fbca0083b303f20fac17d824b05ba0f4c5198aaf284e0f3c0d6813b069e3d8478c86ed22ca017486682090681030e12681f907d60bec049805f05ba1a7c07080bb01850bee02f8a571586519c3c387611b0e1bbc5c2424d87a6017c5e0840507de0bec05d824ca983178c29f54bf81762152a5ac05f29632e341f58b4b160e489ca5a8778a95b0b745c6434f869e4e9aa49d40304d50d3e3c3878b0e7a1ed41a75463818a52c416e8b10a84708f4804527b8f0649ea0fcc05f03f20bb403a41f987a60ca40fc541d812605029e1c2ff0802508c1bc42fb96320fb417d41f987a607e41f7840483f30f4c0fc840492fb1b0c83742fd9cae391c11e8e5e849b2e741f386ef018507e6a56805f07a60ecc1a0811f03f202ec9ba82fd28020844a03942b293107e6a5683d307660d0409183e100be030c17e94012786437c9c48f1912fa524a061c05f2956509c0d5824d2962500406280c3017e07e2126c6e300be247c4918b531632506c05e878310ce36fc5da846704991a7e3ad87610eb21e149d3941c85fb2e741f382fb9632506c8c486b4849b017ca55942703561374a5f94b12802031406181f983ce0844588890128c60f4412581f903f61de43e787af05f60bf412682b10e861a7c2fb54bf80be2e7458c941b0bae1de43c281d702922ef437686e923c246321a8c77906a21f3aa56c05f07a618e4104833f0016001c01b94ad080952f62d5859d0a4d52ee3bf87a904dd151e2408546a803500459394b98ef252de1f594b58f0a4e9aa58d427018a507458883d10efe024ca57c24b0f5209aaa56c3ef07e606a40cf857d02ed52ae16f82e116a5527e8608b4aa93b139ca4dc5d5026d525e83a80eaa58f4b1c0c554398b7650e2a2dd137000e4492a2ad1a109a1054e0a991f89c933924737543ba1822cbaa1cc1030379) (ReplayFast.packedGroup 6 0x1de43c28d5303ae30b409c8cc2a1db503c0ba8b2f12a6255c06183f505fe521c57381af07b643b48c39400a90f0fb42eb805f16de030c1fa82ff0126489c3bc877f0f0a1d7c35a81d7017604e4355914306f21c0ca4394b380ce132aa43c4d32751503e061817507ea0f4c1c4840489f7046c812936882eb521c5fb8175290e13eca5994cb165e0dfc6dd8a87185204eca3d87870f1221743b994cd031203f428191911b7e503aa65c05f16dd52ce1cc817489f7521c5fb8175290e0e6402f8b6f165e2a1c27d947aa90f0e5c0ba521582763d7ca438e3089f71e1c3b0922715cd05d690a8b2f242a05d45fb94ad150e04ec27d54ad97ee0e14543521581860f4c90a5455870a3d829ccd45505ad05d6a5994cb165e175c5fb83e52486308c02f8b6f26d2046ca5681750272075c3c387a510ba35d49cc8dbea997030ca62c3f126ed05d60cf803302ea01baa59c05f298a2dbc5fb8b2f15ce0f94a5954c5a6ee030c02f83e107e22dbc5fb8b2f15ce52ce2eb8093244e1de43bf87850ebe1ad40eb80bb02720524616857d034e068c08f94b2a96b1aac41054b3a95a03ac2699247235552c6648872b1915095612a80a31aa951c6a388c4ca357177c8d554ad85c22dbaa49c13f02762d1aa38c5cd01fa07429b9d37305a1519e3b98788a8c309549b6544f83e207bc16753b7a36e4edaa25c46d24c55106995835899ff0d0467f8208a86f18d4348540d8df21ccaa00c2ff0dda1ba490c51878e52461a9eac16502be008a6b6c0d51ada49cc03182cca76f0b449db821d00454f0639393c0a75700ec01e8346a7470b845c65273a4e60b4a988ce3d1c5e08c471640c3a622030c02f94ab05d6520a9b5c8330066004405740c3872e030a98bc5cd07b64e8a988c39901854a8e27985b2a4c31e143d781d5245b0abc09c91f1841e0dd209bc4e7027a04da8a6c7890ee6061a89ec4cd099611b498843a78dde172c1d3502599fe4a8c1a04d598dc6513a67fc3410c720d1217dc0970cfe135420f913d01d5089634a8fa48187356417d822512a6255c061914d00be1d441ed91f1068633fc8128982a3e3178ca30514d87b604941a3803d039133fe2f1895312ae0f6c8768343068a2a1c0208113228a421c1fb838517ed0bee1128c3119fe030c02f82250ea235645b786e3049609341ed895712a6308c2e687db20e6044c17d5027879e09c46afd14d0e5935661128b2f1862017c1128cff07d6030c5b780c507b64e9c6ac8083012e503c0e74d5984961d443c3878b0f4a1d7c3da80e7056a134c34d941f0cea0f3c1384d21873e4e9a67fc22517511d463a88ba890ab0d0c1e281f5049209b236ac5d50ace52ca1d3c1292915089603a805f044a0bb21cfc78d074d089636a80c3073e0f6c194822510aa2c6416e824b07d60f3c06183db065216245238b1900be33fc17983b305fe100c59386c104220e14a40876f0f361c7491693890f8a357c39e485581860f6c1cf85890daa089433a944110aa06b402f8cff05e60ecc17f84030d82348412583eb274e1e1c1e7873c9a432e746ac813b070a1c943c485631a4133fe1a18635130521560d680c307b6298c1e7824b07d64e9c3c387a523e1089636a80c3073e16241ed832900be52ac42a8cff01860f6c194805f080a2c641d983ef13062c9c2fc8211070a08947c34cff81860f6c2028cff018a030c1ed832907d61b54125839f0b12017ca55885507660fbc1a193a703ea1e1c3c58789079e1e943da87c71aea09aca068083217933fe06183db06520e7c2c486d500be52ac42a85d701860f6c67f84049aeb025c33f826e9ab30fb42eb947b03ae354c5ce8139177a0bfc6614cff87660fbc1a28b9d01fa04ec2468385194f1e243b9818290ab030c1ed8a63148e0f3c12583eb274e06b43c387a50e7a47d41798a97068617340fa936b1a5d1b5602f80c3073e162452b8b5307b60ca458883e9018a519c3c587890f6a1f1c36a944107d251945b182ff07de0d0c1a28ca708051b5602f80c307b60ca41cf858914ae52ac02f8b5316220fa4a3387890f8e1e2c3da85d7018a030c1ed9493010651946ae8b6309a60bfc1a1898310a618bc25386c716fe1a6c23f847d056e410c11b90648b1343b41d99376873f33fc33a80c310aa1b8c1ed8329073e0b741258589079e093459f85cd0daa218c3d482710106137498b8d7521f11b56371872d0b721bbc5a2458981860f6c19486e310aa33fc33a839f00be409c6ac858901064c5c04b80c504960b741f5863124c20bfc1f793a70f161e243da8747055e083c1bb84010de61b5409c87030e024eac2e6868303a2334c8a053ab988a31242eb9098a4c3031412582dd07d64e9c3c3878b079e21743da872d055e16e4a254589818a092c16e83eb079e09c43d187a90f0a218c0ec85890e5935661f586e3148e0f3c9d386ef0f0e4f5454e439f90aa030c1ed832907d633fc33a805f204e1b8c5888a57018a519c2eb87870f161e2442e87b50e8e35640419317170a16e4396839f29560abc15a820f0e5e49841088b62a4c30bfc1f7837708021c0c09c90991711356642a80c307b60ca402f9441292533fe06183db24c2020c1948cff012e3564a008b3e9ab3498467f809710aa092ca2080c32756020c06283db07d6356417f83ef274e1e2c3af87b5055e0ad4107869b06ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3692a43c00514394fa68a992c103914cf699e831ea7c34fa49f0547f87ca54d287dc5cb21f551c62e581ce9e5f5484797861499cb501c6725463a80e518a9f4d49327d1519e2e58526a8cb029c08c81c8a8531b940848e16a837064c0f0540d806e01aaa03c0190026035a797ccd3003a035a795cf2b1e4a08c479754059c864fd63958e3ea6570f941c082f526551b7636e8308a7e70f94995512b87ce1be4a06912b261d4b661e485bb25b1067e86f934700c6067a9d3c6310de14e8e2e681192a8d4c163779304a703056c02a81a6a04b17849fa4807872a046c9b4937707664092186c1ab061a201c0e052cf82764b3a96fc18328ce0752849d22321820bb2002c05f000a2fba6c5c5cb07ba029c6c54c5387e649125e0c2311d4d2d2e34d8b0787ce5032190c0c51ab907fe0809504800b30c4583800507aa0f2c5e09223064a2d2c60983ed05ea0e049c087870f121eec3e3909303fe0fc49bd8aa51b4a04eca3f80fd020a0d6437c8c53045a31542e592df0641424e5e0800507aa424a5e0c3cb160e00141ea82d905c62f041f593a316964fcc2eb93a70f0e1e2c42e875f1aba03840419405154a36cc83e81cf18a631342da86e508fe1cb2a02c00505c62f041f593a70f160b649f987890f8e1ed41ea946525e6304a9fcc38128094e8e00282e317820b641ea832907e64bcc1bf839b18262a94108941b0eb21dbc9d180830bc607240f080fd027253329d1d4bf01c14e061f3800507aa521c9d3839b0fd22f02583c005160e4c540ff52158bc245d2583c00507aa2c1c849c325182601d4203839b07e62a9490a8b4a960f2c1c00283d505c62f041f592f318260e04108938107360ff4552909302020adc3bc8da5027e1ebc3e18b4b18aa17849fc5381880a501c1f993f282eb4a849ac91531b5a4b040ba536fa7021012002c05f000a2fba6d2c3e70bae04ec653cca703ad0c961f794fe800b0014618935118260bd4192935118260e0417a8b8d078e07dc1eb93a326de1e1c3d287bb1b4a35d418f808328e14dbe1f893450736521ca4f4da5878e1e943dd94e304dd0c9617692232a5100169d1805f160e2fbc6188b8d079207dc0029429182652ec3be82f507021cac9b740058722017c5f78b8d03ee2c1c04983c9274650a4a5d877f0efa1cac3d487bd04d636941d28387064a2a9407e810918a6160c0d18155000a2d2aaa3c0a9039501a62248068a15f42bca9855458df613c42ab55438dc61c6aaa0c6fb0dfe4ce2a9fc5cb24c554f614d835882a745140a98022aa7713cc07d83bf0b6554e626a80eaa73704149cd553789ba128aa9ac7890f8e51faa99c24b078e1cf2911c3d724454a7e346929ea8ff0bd41c1947eaa630f2c396552f8f0e1eec191552d87060c8aa95c009003204caa94c05f171a2f049f98bef16960f1c12583eb018606b41cf5527814e0742189c7a50e7a0c4c13655258e0615d438f5523a11e1bc2a69c3c929a65372a90c01b002a035a8f8c3a505e647c4157551f87aa4bcaa8ec38306b94b761f192dcaa3742cc869551987920404a6c90d2aa2f00ec09655158792537485993868dbf1b7c2798308aa270bd419055118d561b228edc59723b5543e1f3940d0df204fc89651df8e46477c392550d8032002c05850938792424c552550b87060c7aa06c5d32819542633a86e30e59541e36884bd0d9154160828afeaa0715f4a80c7030e4553fe1c88402a9a70424a6954fd806602c2849c101212553ee9b787d2a9f3042476154f7816a3b5aa7ad0b3037153ce3298614a9e30eac1bc4807862e0c3c403826aa30b00ec8e89184861b0f1c18652df8dc6522a967c3e50f861e141ac81d5041e02ec16651d38076474a890c5830e491db634d92ce861b1de43bf87cf0f520e94186826a81ff03fc08387428b1b0d6c399820f0d361632272c36f0599119612790a107470a3c01e81eb8c5e082a0a5c30701831b9c8904005a9e20d3405d80c1017a2e34913877d0f7a1dfc3d4875f0ef21e1404983d10b8206b40bc805f17de07dca5d8d7504d619e43958c4d03d60e8c1d28981064a175c07e80ff0212041c0eb8739000a314c09c876d08ca160c2e4814b0ff2069429884e525be03ac6d684d3107553c6a0e8b8ca9df00dc10554ed85c2507215bc10121cd0ace15b83a3056550d6381815d286953ae3178290a4c30fa493054e982ba177c8bb54e78d1a042a9c3c109270d539631586f095631aac55854e38e560c82a70c6552795537e3758724a9bb0f242dd81090379536e01a812ca5170f9494554bb812652ec9135257808a495aa6cc77d0f7a0c7a995c1490baa0d7499581d6a9af0b9c3f454d597ee0e045e754d3a1660c8aa68c00b002601aaa67c6eb0c2949ee2e083d124f634faa65c293051e00f4936548f8036003405853dfa7be3ec2a43d47b1549503e0818dfea80333fca4780b2a30f001c09750ed868a01041a14cff8022001c0594cc3803a003c05749838bae0fb40eb46b580663f82061c3ed0d69017e06190c100bd05d62e484ab0b5214b209bccff006e0d0202fc05f281e30c202fc175071a43b4a0780c302ea0fd417f805f19862cbc06182ff07ea0f6c0d791871b76017c1f685d707ea0bfc543895312ae50046148343130618bc9ec87250de61c0c2b181371859330e5978b6f150e175c1f68ae7244e) (ReplayFast.packedGroup 6 0x411a80ccfff2003107c8008c24a02f19a417d8c1c9f6b19a47da82fb17a13ed633482fb183a1c3438386690c5a0bec7da95a318613beea148ff91df64114612844f0b9241247428ffd09553ed67da870d0cd20bec800cd6118613ffe7ff90449f6b1c34383870f0cd218a431682fb1f6a30aa7ffc72b20853fe6ad8904a9df7413c8269045089e12048248e851ffa3bea7dacfb5083e30927dac6e520ba41142b28381185e1c0c5fc4ccf9cce113c7344a9f84d22d6217dc70d0ca21c1c38785fd0bf618bc33486290c5a0bec54f906100e6333cad29486999f2a7c7da870d0e0e1c3c31786690c5218b417d90612b52333c20f80731ffe4c2a667c0731ff241141178ccf202d3ffead487070e1e18bc38686510bfa17ec33486290c5a0bec54f906100e63ed480095b11ffe08bcad79018a00301ccad38be30aca521c62590010e062e0460481f707023fb2ad4c72b05f53ed638686510e0e1c3c2fe85fb0c5e19a4314862d05f62a7ca43906100e63ed4ad2d5ad20024c2a830d0611ac2521a830ceb7203613fc7da856b083e113c54c8ea12362069a80dc72b1d253ed661b867f16f20f5483092f317b6300c37283811f6931460fb8c50953f0bec31686290cd218bc2fd85fd0e1e1c1c328870d2b4a2a7cad1948698a31cac7294a9f987a3adc80d8a9f0ad2314439587031d0a0e14606501ba90e4c2c83081a720360f541718d61080a56a497f83b90bb215442cd85c72b71569617d862d0c5219a431785fb0bfa1c3c38386510e1a01cca43930b2002568c80dd5ad203551c61eb9470a85316a42cd8524a0372e1c33f8c4686330ca403a83d505d90bee31486690c5e17ec2fe870f0ca21c3403a82fb0632521c800c07305c60f546b0931b2b4a166c2e395b486331c3c317862900ea0bec17183d52b7a4bcc9c442fb85f61c1c387862f20c10bee38687070e1e18bc334862905f6570c03a82ed07e24d14a14807306323d2609a937e8633068c86890011f660c647a45001a0364002a14d5bf02623a0c1c38a3528522a7aae1c62d0e0e1c34ad18669290d0bee334870d0e0e18b417d95a317dd0bee38687070e1e18bc33486290c5a2f6c2fe865117d2570c17d807314e215ac75b42fbab5a0beaae1c66917dd3d2618d8f48ab8356147f442fb93ce2f8c5af8bdb17d20b8417d55bf834e4344adece511d0608bc73055bb8b92149285cd0b9084d56e698582ed2b6a0f540d481a7263603c41da92af052956de01a8fe0a037413c117901aab6b4c2c2ed82ed07aa4c6c1da83f3052a1ac4a2d8ffd09a156ce8d680669fff1cac7ff55b18e56413280cc72b203156be387870d199f43446678fe0a30f004c8c355ad8b8a4c2c17695a32b4e4b9c2f683f12b52168c9bd84ab2b0a4614ad5cfe9035156961f795a4ab534bcc382506187a655d4202505da0c21cac82e4eb79d661cac75b55a7aaea4ddaad1c5c32b4556969738704a2f317148bc85e8ab4714942d085eca04b0fcc81255a18b8e0742acfc5c30ae64212aced3c52312075aacdd0d32312354a0dec3c9037956661f681da844316fc1104589872a16229d2c3e5274951861eb83289b3b170c6ce5453819a5182356c6ad28a552861e08c6d0cea0ebc14947d187c61f428dfc04d237d1dae206876aa6e301949b84331835e0cd4a508330a337177c8cd55979d16116c7585595868648041a05593879a06faac8c57d089551761cc945c98e731cc73c558f8c6e10e228dc51b068945060319140a82b0314a0a558d9bc2036406e8de6ab1716942d784ccab13177c2ac4dd581be3752a90c5a12a41561e032844aab0b004400380aeab07198430a5581a1a2155aaaed55d1be955fe73c84511cf519ce3768672a42348442194673840218f2129c61504a619caab7ce8b2ade3ac2abec5f9089555ee2d4859b0a5155e686082eaaaef19fc784557587660ea41a15573a64e4eb487740198032002c05953ff87b20a3c9ff8292a7574eac8924e6f8b4a16bc26347e987a61fa208bc4ef022d0c061808e6eaae33a2cab7c4511d3155b63f284310e7618dc1a3556b8c5618bc1a155698c5a4372908c0452421378e6f18e6501be39f2aa3cde71d5212047444e57aa8e38c2180c301046a08fc72b43019cbe08cc740414586020efc18181449cbb39741168e4caacf17342515565a262155aab1c095154d558621a800d0c29045e180811699db1804676490f8bf2243aaafc0390869556e3f2955aaa0b0cd4a82555d9c62037471c53dfa7be3dcaaadc527067e1492aacc009000e035aaabc1510345466e8cd84c6aaab18cc21853e3806a4f8c03855539bea38e406d8ddaaaa3016caa7c03700dd553604b809315554d0601b942a86630cc49a042fdaa9a553c725823105f9553eaa6823705f955367278e81045e0bf2aa5c11f021e4512aa4ceb11c9a08c472e521187b200fc0219210aa8f38e406f8dda9cdf395473782371cc954d61178f70aa53025455c55058fca0cdc29553db87b606bc85193db07892d36a828b4d05c2274a58ac68d09ba51e24dac9b505be2c52987c3e3261d54862d484d0a72700449c945938496164aa82c2df05b62712a7fd4dd29c7462494541358026001c09a54cf8dce533a7f5cfeb0e5e3fbaa5fc2db297d53363d2826ca97f092c15854bb90a64d648a984a6a93f0e4403a54938202)) (q (ReplayFast.packedGroup 6 0x3654204843f1016108a30cc6430c36323a2fac04d01b617d2151c001094610ec39486191b4e18bc41e82a31b5520f641e884188760004737483d907a19d430c8da70c5e00046cf84a30e520f0c39383b103da193c30a800f04122104657829308fe1aec4b848418c32369c31781ed0e4e1ca43278615001e082c1048cd30002128c1e1859d249e31e4a06909127fd20f600087f1887616bc89d46198002128c1008643107a335422087f1108218646bd8665243636aa332c7290c6a0a0c34b4619840208fc6c68c7908121864332483da68231e2220c04d08811cde7f884c88c93193c7374623a22a39ba21fc61b0c46374a212c0011a61108601593cc85471a3c3598e6e80030a8c21f8c89087e31e421080010ac610fc3938c75084a18e494c8337297a1bc2212c43f0c86108463a861b0402192431a84248c9310fc645843f0a8f1cac64844218c860a8c0008563087e08042d7859d06fe08dc11f926718f231bc6c7925d084218e494c924f297a317c2558c590a021204619442198f20dfc2b18c9109fe108463090d10e4110fe1518201006e192431c92990812082469d843f0c361cdc6778237047e33a4675925d1fea0a0467d8cfd193644740158546887f080415180010c92102469d86431b1a323411b823f1ac635ec7fa8daf223a20f488284431a1a434421f8db48e6f080415180011a76190c30d92250a4119261518d3b0c32190c00082010c92441c2214649998a00042b185ab0b3a14943248d1d046e3492324c0370002080467b8d031a0a014c3248ce10e6e1482681c03723c533de8f18d0c998b00042b18619198a0a8c38d4cc58c86000410091c90cbe434467b84431a1208fc6838ff523ba34448c78cc499ef190c1009106991b36346d5823f2b5d10860bf87ee800332340008d25046e319482e8d1c800300046a18711084120fe30c8643220d108600082a31b8e3734321870b1b96368c6e3861b040220fc2108cf6907f35ac31a872b1b91192601b833503320146a688132800334dc6878d290e2e0a8c028916b032e000427b928d1922141462f40019a06186c151805122d61c5c324840f04020004212cd6b1922317c210d2251b85000610086351922186c3698665107e42fc21284210002322a681c2a300a245ac64440519a760804324861b0cca20f488280511a05343e1518dc71a6e343c6424d379a6e32346cd861b0c920804332883d220a0144632916b1a05366e1518da71b1a08dc63c905d1ac5343e01b8da30c361924100859d0b5610242928dcb0cca20fc41e90bf220a53cc0288cf71a1e0cd48304d8f991649746384d6b808249fa646cd3b0547363c6b586bf24ba31c4317820107860ee46b290f1191a31bc16782a3176135ae6c78d6b1915363e317843b0b5e16946b2934109a135ae63c861f296231e410092990e26317c64287150e0e31d464985332569359632792a4894716bc2ce84a50d26128a65fcc7d08a231e2100cc652b5200dcaa7820103d6495c65f8dbd1b3601cc02c8d65033a08dc6c74cbfab52080492b803703d6553c02c8cbf08a234ea65fcda71ac6366c8be82371b1932b677d87e4840301ccaa780550b4a005cad487290b5e1c9c0f68201195a36f431790a70c2932b6aa795a900b2359411b8d8f033a32b2100d54f00b2080422b845121720dfc11b83b1077e35ac6b1819b197d42e61d883bf195a06740cd8d8d197f45bc1a24cadab5216742d58d9b21724a742048cac8403080469d954f00aa56a42d785a50c5e32fa100d54f00aa1694ad485af040234ec853c64f09a108061dc83c32a9e015402c82cd002e1ca439381ed0c2a18bc1008d81214e2d3277dc5af0b3a321c77d84a8ab5f49746bd55ad98de08d463847998f32086aad4d55118c9569669d95a383da18bca1b514d8e4e19748a64909a342242403355838e521c9c20b9582887f14cc21f40018cee000441a451ba53a147428d528d80824a32a79c4511b854aa602283c307624aa462e8292a86f1ca4393841729e54f8e01e828122654976361925c832303c40c88172a79b1204211525d8e520a0ca1b514d8a921c1285ccd9308ae363a28fc51f0e3936e637f85569b37366c22884571b45366e6dc845d1b3541860c691389b631ca439381ed082a18ec30a46198c3618646d8505d80b2553a827c6372b3d41361cb94d6a09719fc508504987ae0722340c66d04d21a02272c3bb09c9411e2e2915ca08b0f541748406a0871a34366501b85f64066328866aa02f17741f981e099bb04ec2468383229918962338cdc83fb189c85c402d805a18940fe50018a5613ac7ff85250b2e4c4a7ffc057006a14ba7dac3bd076e0dd277dc28110a521ae14093cc907312040158839235110061348e3e85f70bec3348c1d10d63ed438687070e1e18bc33486290c5a0bec77d905d1ffe10042b28c2e9fff1c34383870f0c5e19a431682fb0c523ed44358efb20ba3ffc9f383470c0217fc200856b18622a242ec818d0bda17c42cc859b0ab2016c25c8ffd01024f8a7ffd01b1d1d3fe62e292e69df70bec386866920021c34383870f0c5e19a4314862d05f63ed44358401aaea30aca2e925d15120e145fc8703185e15a475b807100ae0164200486b9f6a1c34383870f0c5e19a4314862d05f63fe47ff9017089e4064615945d24ba3bec3958e8310d6) (q (ReplayFast.packedGroup 6 0x24cc2ff800f04b608340fb8f7105c2226a010c933025a238c1eb81af0e6e18342ff8021002e003c308801d05ce0ba41fe8259123208340fb8d17078a0c2495c841b80d638b2113c51d12661cdc20d85ff0042005c007801d00ea0b9c1748227123208340fb8f731e6a0e1ca4c88bb03361862645c675095524f620f8f5a8c470cc479f412d991614740db8021001e188c1cd812c8c47322c1cd8c8b0c46248c20d8607002e003c1c890ef127a08440388e02991701d464582e90e6d322e48c8c8b0126226a645c6231246092c16c85c10a3a24cc1e4841b0382321e3bf87a912c707dc13546238a3a17fc0078623262a01d448c820d0736147449981b708360084007812d03ee3cd21b2c24f06c9188e17387368a3b0c2c28e441b802e003c6438071082a106c20b8e371c6a11444b1441b802e321c311841a8a5b100c212c3b30849106e64388bb01fa105420d8c8d11c6147408289771916172c29687131c79323664388bb02021472645c4150836519a63ec3d318f9321e00b800f00de18642c18977113617fc308851d00be1bc43728e4298a31cdc30c839b0c0e17fc00b800f00ea0b9c174891921de01bc10482fd0e261b04ad395bd18a224ca63ec2ff07120d1263ac2ff07120fbc1ba4c7387e64d7a630c967020622ca30ccc590c32258a62fd4991c65316699a897f8c3225924aec017001e448c012484185c642da41fc06f05f920f6378872490170cdc7b347f187e64a6a3b4c5dd0d73171c2f646658b2e41ca30cc00f002e01bc30c465d889e115c7464619882a199430c87690cba113c22b8e8d0d7e1ae47478e910e561cbc74987071d291da633286190ed21afc35c8eb70fbf3ad4383872f1d71197620b84151d0e117474d86bf0d723a7474f872b0e5e3a843838ea28c33186432e41fd806207f23b4c417082a55ba39bc60d0c0e17fc308897e8ccb199420a84172ae23ac4357c5ff0c0e19aa332c5ff0c0e105c357844f0cc91abe20a84170c0e17fc7438e8b08ae19ac746467188ba3a6a332c45d0cd63a6a32ec417082a3a2c74c844d1d49135e2ed84d68caf176c2d94649802e188e00780708c33105c20a86191d0e114c744461988b2113c74b45478a8e38aa2fac2e524d1154e1e9904c8a8f025496445358efa2044284452f87a6101a28ec89b00be24ca28dcc9f2135109e6398e6686d31414213436586d20d92281c66f0ce20b4a251c0590aa50c6e2828dc306361da2220ceb11c9a08ec736443f87ae4d0a211c5dd0bd9108630f8420866f0cdc7b285371f8d0cde29a85331ed10cc61988f3b09fe3d0a198c5030a023efa161c527265214a2100c5830a55035e22687df1b9d01fe316882e8003000492b80d70c76011403f40d78002035c100863b1ad616742d5852925110806000929d01ae1c94000925707620efc1a2812300e6035c6d882012b4631d41df83b90ca219541bb85a50b56155c6378c9318fa32141aa853317fd035e000925707620efc28d82c301ae34c2161c00124ae0cdc161804518ba4174a5842c381ae00046d8885305864aa419884411b810cc606b800110a60b0c9548d69046a35f2161c00124ae0cdc16c82c322fa151c6c742c3995a000206bc00124ae0ec41df80d706620b0c8b7851d22fa0d12161c0011b620b0c32e84d3087d0b0e21183310586198c00090e124ad108e19880d7000218ec2ce85ab0812108a198c0010c76442406b42c381ae56940009257008a4a7419884d30b5e169425181230585128e1d883bf084b1bbc1a2433189a6000494e87e501ae569431d80450b5e16942d584091ad646bc0ce82c3a21a01c206bc0010586035c31d81ed191631f464395a306610b0e212843b09a61ca400084150e4e18ec31180011b6256b421d84d30c92322206bc4d3000236c431d85af0b4a07b421284a301ae32246388331098e196c161433198e23224ac182c281af0004429867507860ec4212829309a60cc4aa880011b62495c02284150b5e16941df85ab03da1324357805500f2035c03590db2a96479407d4331aaa20cc2251c00109a636c4220d5a30c9110fe32b8e6e884b00042698cac884735ac294433189a639ba161c23518dd0a8e0ce80708057015c2974001ab5234b421282a30002128c21d82010e5216bc39385a503da2104015862f0c9e334c30a800f24ca082c19884230d6213247f882c3087e36146b982331916365c1cc806a887f11ec4b8442387860ec435d8293084611ec4ae4423801e16743f88c8b1066424489243318e5232ea015c2a3005611ec23e83311ba21a4c65c433186622104151802b08fa17d2198c2a3005611ec23e8001094608043328dd1197a493c9f1863919b220fc220402b805600042518201186d00ae4208001094600ac19886930cca32e421f8423192d17d6000843b0b5e169426484239fe2108c01e85f5285631ba2fac03d046a50ac6384423995208d465243318056210400084a3087616bc2d286d10e6e108c21f833127c64d0462c433187860ee46668c97046e0a046689153066202d221fc43b0b5e16946584423887616bc2d28cb9007a0a0489984c8805721041518001087608042d785a500561cdc2118dd11ade187c3ef842088470a8c100861880570a8c2fa802b1082000425182010cca18646c080df0846335c7f88d6e88470a8c10082331912) (ReplayFast.packedGroup 6 0x49ca682c05f140d340e32e8e8699fb0b4ca27897699f7004400380b0844f089c3f2945c99c3048cacf4ca7a5ae1bc2609c5b90fa906ee2df81030376107c3bf877d1002204424285910a1130361fc90a494fb0fe4670427184e22fe249fc4d322b509c649f8b2907ae09c4202837f1826171c83980fd07da175c9bd92e714fa304409e8ca684e327cc60985c704e230245cfc5db1a6909c660985c707ae33ec95d803b07e22e7c1388b650142176c6068c0284e319fc138493f927e304c308c3d70b8e4aec308907299f741cc2e38c1299ef178c677d08729462572675c4f302c2156a138c3cf0b8e0b74125893f257e0f5c839808304e21e8c30894b71651184680b8ccd1b6d0c4e1899530859b093c16690a10c220a32674c24f014203349b64c838a52320c2924c0d8bda158c2de80fd127e2fe496b931525ce30345cf8c11083e139c284880d0f0a532459483f319c31774852800f03c133662e392e699af176435c420d8b76042410646d5827a1b5266ac70302ba4f1a668c267013d333603c803b001d331684383a9039d330e02a91a29983093c85683a9051d32fe33786590c2932f60709075037d32ee1df83b100020d043784cb98bb2479a19ed2d70afe3f8a144c03d05120cf49ca400f801e4222658c00f204932be007956084a7003c1294cad801e552a654c00f27b5329600794ce9937003c9ea4153801e054a64bc00f23c9324e00795409923003c9f84c8f801e4eda646c00f227931ee00791e098c3003c9ce4c59801e515a628c00f236d25fe007914492ef003c9f24971801e4f5a4b3c00f246d259600793ea92bb003c6c84957801e360a4a3c00f2671250e00792189267003c8a44923801e480a48cc00f2771245600790c49227003c9df4905801e431a473c00f223d185600786148047003c011455f8072016c225855f1a1610d2411c38d1045238e71b844f1c69236601c843291a748e41bc90de90cb219483c93c4919f50ac41d48bb96be19fc5f148b38caa5232450c5a50b56206c2ad8066913700041e183b1051a127c00b4891845a31ba445c0f5213a21fe1d4907290f713ac2b98524907307442938529007e18dc24984348377040c0dd473787a202749a446af85f619aa324c1f704dd186673d8e8108aa39f2308c00f0c6a31ea012c00f198200921a5c00b069518366148c2d0ace2a1a0f3ce311c7a08d471740318a723f0a010c1e70c4e00c499d400f801e0082303c59d0b4a17ba285c3ef0a1517fe1c488228a3b3e5c7ea82ad1e45146e1f990448a170e2493b44d7872e04ca20dc3ed1aa510667ed8419047208ec116900e883322841179422882f4dbc03a4365835a0fb4690428b87ae48f2104c61f1071005e1e18610801f003c62c84170832005c2f3923e816f1154743401798b2005c2f286190c923194631909a802f135c007c021001e171c00b401d87ee0782007c021001e171400bd15d0835003e010841b0a36082405b88d905160ba444889130126003c2e1887a801f31642c2801d001e02c446c801718c2348c0358dd68517146c10480b71122007400780b111b20f440108c590ac621ec03a8e570b860dfc0ce8967064222ca104c41b004231642f385e50d7a257484d83b90762101a05bc41b0a36181c00b80b705d24c5482283ef219e08241b286d10516440a20ac22d0476397a1b2c51b0042106c4458c588413106c82282e9076a01d41ea85ff001e142a05bc3650836146c30685ff002e003c20a801d016e1a5c45d86bb1ff6082428e80950e6e1abc23d889a8e6f003c2ff82090c1a1a5c00e80b7082a1cdc784451d801e17fc104860d0d2e007405b84150a3a21fc33f87369177106c0108c5911161b4243dc41b22ba00821b2c41b0042146c62c8017001e137c2c288d3111621ec03684d506c9222e35d871900e9146e010800f003a251c46780b11116025428d84d51285228680182312045226e77f8ef304623bb239bc737113608c47fb847d1ddd226e832847d1e191cde80a847d1ded1abe00785ff04123de420a86af04d2244c240901104624162357cef504623c1a30cc58518b111ce273810308e61fe228dcc591dbe179c2f28c9d0a35147643d801d001e02c4448860d0bfe21fc34b809d2aed142e1468397041512ee17081f71dd112963958e168837129430c84bb0c1a17fc20c84150a16106a252c6070c1a1ac425d851d120a186420a84a511ce1abc05d80c30e6e1e1c86a87578ec24fba357c417083213242ed87368c3312ec4bf87370d5e005c007858500da22844b2836509aa25c2308c001051d12ee4bf84bb0e6e136c2f386070bfe105c20a89650c32426c3ab866b0c211d5e00b800f0b0a01b230cc6070bfe105c20a895d24a61d5a308ccbf1911129620c84150b9a02b4252451d882e10642f180d50991142e3489566883718342ff841519861a442534365882a0d9475384511d110d9620b841520a2443c8344321a872040c9634259870a07dc17a951884530fa419042278dde160c918420da9ba4c7428540218042255a096d57f1d01008630686070bfe184428e82270042083448a825918a2226c09688e307ae06bc3038017001e01ac7188c65045a0b7c717892306ca08a212cc5ff001e1474105812d11c6005c12c8db30835096649985ff0c2225dc37886e51f01083628e82270042)))) (q (q (ReplayFast.packedGroup 6 0xc7e484b9196a3f1c7e98481041246a422788471f9e1e5438983691fad000e13180271f82037c0018fc722e601cca74807f1f9e067411c8fb680ff11647f9404dab6e3912013c0270086391402680539fc23e5a026c027009a3f448d38fcf1c8a0a8c7e3820f00a619347ff8f69066e0a947d387ef00fe14740398199088a3edc3f983530f310a96013804d1fa208b47c192811bc10a8e7228d411a86133c7e8804d804e0a8c7db804d1f0608c472284a31f2d013631d8d6a804f009c7e8804d1f6e0a8e11b8e451bf63e5a026c04d22fa3912026ce451f9e01347c191ff1f8e009c7e886430546187411e8fb7220e009c7e886430072110c8f18f68854700e40138fd108ae491c7e3404d9f9e009c7e8804d08ae0a8a026cfcf009a0a8eaa88fc6809b009c7e886430c7601347d3924f1dce00e47a2942b20ba01bc7918f9700ae07a48df8f68847f08fc151404d804e3f4402680d984763e0a026ce4520ba009c7e882351f2d009e6a08d43004e3f1c2678e44804f01347d38dd31e463d143238fc9250a3b9c01380d923f6391206cd2851dce01dc06c862d08e212547e98cd10e9e212c6b282a51fa9191e0268fa70c5a191c722803921ba37ec7cb822d1f06369c62b86ef105d37ee01c8fe08c8f374c269922a809b191c026482f9fa61cac7eb46479c8a18b4884858300e501366e98f230c5a3d146a08d431f9e39142678039105e3f1c7ea840f009a191c6fd92851fc23b9c7cb806f004e01dc0f480571ed20cdc077924a9bf7350c6a084cf0c5a47ca6f0c2331f6d0a8e1518fb69bab1bbc38f4dd39c8a1fbe02a91fc89ff1c4c7eb44098c8608c411b8f831f6e00dc673840923c63f4c7eb8f6909fe110c3f787eb02fa42fc7a28421066a3b9c140924c9ba308f47c14dcf8dfa0c1c1bc462589da18926e6c2fb29bd372e27085f09b930b948504dc78016001c0b94dc38522495c2534dc18e0653a26dec1c32309323e1fa8c8e99771c9c65d47378b7e1cda639c3d318e50da601783689b6b116c88744e5876613921decff1077924361c9890c997315cc65c4ceb8bc233aa2ffc3ef0bfd21ee2e1887a9b63063c946402d863a00b26d7c5d72b3125961da89649b57000492c4da78c5e53ba00bc3b1002d1a1e34392ee9a9300046a44c69800231a2186c3cd0619085e0f482169b470f9ca4043a1874247c26cfc3e32821250e1fa8942991f513c6474d9ba7265002646c5df1919196eaaa9210877b196cab9425398f6094a0a2c3bd0289365e1e893869adb0fe46b64d95879e47d26c8c09728a135362c18d4c9b1f0e649824d8d8726540a4b2c3c312c936162ef94b49b07093c94f477b8ef63e5a485c00d003602bc00a806f1bb523264648093121524461e4849c918324444604d818af64c1c0ab93b1097215726bec3fd1e3135ee1c994349223024c04a89109ae70d2438b834098df139c1064691810634f2133c23118dd09963488ee504ce3b4c1328ed69adf04e429e41b9812606e26b4c2351c9d24be00680151ad235bc497839b00e238c26b7c1ef001a005411682391c5e3e1c1cd80709ad307b400680151c5a4c2c0384d3b8ade0f125cfc5c5173d34de21a8526925734dc300800d1a6a4cd42bf90dd003e04cc30986f1002a01b40f68e351bfe455472185051255238e4718e3a9a6f1824300866b1a6a003400a806b1a6d34d6006801500de34d469bc1ef03da4c4269ad3370c1218043354d298c1218040f7800d002a07b4037866b262134962c28d609a47176c96b4cf98b8613ac67c948a9a431be49f94d178df23442654c5c30afe17a246ac38729252306460809711a924962b58320921b05748cf4401801a007c0f981ed06860d04377812e81af003400d80af248202ca015c4010056035c1c8890c81af246c006801b015e24341f793448057035c20081ef001a07cc0f6801b05c2246c05780b3035e1734497892507de0f5c9038375214600aca4c8d24925f348469a4925801a07bc00a81f303da0bac1fa9143124a348c7b94925801a006c05781ef002a07b40fb8d2303de00340f8801503da006c69293df1c6632a493a8833032a17c4497491b83de07b47698ed5045e3b6206bc4010c1218040f7800d002a07b44928c9f1da63b5464e82e1123608c46b482f11dc6376c92391fd24a61b0476e8edb1dbe035c7724925802a07b44928d291c592496006801b015e0e4468b83db03ee2492694c3931065345e006801b015e0e4405985cd035e182430080150c2607cc83982e112360bac1fa896718ca0664419490785ba422a348c2671efe098c7d2426784d2099c7b844019a52241c170891b120e183c30081ef03da10047b993df04d23ecc36086908803345c1c782f10802003400a806e9a2f003400a806b1a2e0fbc1ff8c6518c6428a68bc00d002a01ac178840183de07b49888e2d0d821002483c00d002a241c68b8d3700d631946318d3b1ad30fbc6b1c3ff214534ee0f781ed001a0054035931105e21aec3878e410e5e391269bc38f1219241e483891b801a00540378e30920f07bc0f882df121a241c48d83f1264134d60f781ed1a633dcc7c3822d1f3134a6006801503da07bc691c06f293134860f781ed2a6a3e1268bc00d002a01bc7194d1185ea5472687cde12b1a37546fd4d0da0962742684ce251c1a05ec73e4d0799f6) (ReplayFast.packedGroup 6 0xc1c39086690c29027e2ba84eb235e02d4077404190a60104295404d8aea01fc86080cd01a6030425c82e50d5603642ef809f22ea1bec30a81eb0c7614ac020804d258107ae2ba917503d60bec15e891500e64c420f8d199073907ae17d85750a5618cc363409f80a613ac2ba8555013e46bc29580b510a603be38f90f50e3619a436086150eca38b471c8ddb1c7e455423f8a9e8183034c066807f057a15d486080d909d6177caa2855726261c0c04f80c1194a185429582fb085e18ec06dc06f26210306355897d0d59027e48a90cc80ff1aac06c85df013e01fc275857505a203048d080492625030616885750e060fd48ba82d321d613941d683c10786030206cc4eb0aea177c2238db880ff034c066809f01b224542ba85df01de1c0c06d81eb0aea01fc48a81a9006e00e40d1855508321c1c80041eb8e161c3c29591fd03cd03be06980cd013e036448a8575022e1aac27585df22ea155ca7480490972336c0f580ef03e2064c1cd86cf0d9a1c54295849f1cae27f20f8c22703e20fc40d4955129aa34c20f8c1eb279e0eec1d680c184ae03044b38ca50cd21c820f5c3b907864f3a06cc09f09d615d42ef80d90e0645d42ab844703d60dac0f88729194a54920f8c1eb058a177c2ba80d90e0645d41b7836b09d6155c25c844707ea034c066809f01be01d40fe91d903e234ea0fec0c10cd207f430a83c50ade1ab20fec66904a637541ef41f1a3b21c8487086310dce094c1ef41eb8aea13ac06c870300e6177c2ab8447013e0fd435582cf0776095c65286e112ca19a40f340d98d56177c06d80d907720f0c16740d98bbe036c04f857509d6036425c80732a8a36e40f38cb50cd21ab430a41178b864c9206cc6ab0bbe036c077811701b20fc484f9342822f034c86084eb0aea177c3f281eb22ea045c2ac41eba2ca433429586ef24d9045e223809f0aea1bec2aa816d0a560104628811703d64c648ec416d8dd61bbc12992a081df177c2338d0b19b6131a06fc4eb0aea177c0d785cb00a6241493184c30a4e11b42ab8db91059036686085df01b601cc2ba80d922ca45d4881870f18bd03662ef80d901b713ac2ba91a11b724f2a06cc09f18a20334039857501b2003c8818c5f0e2a472c29540d9822e0e7462f409fa1821aac27585750bbe07b400f801503e200340f786010c1e513c64782d107520edc1dc83f11a16027c03780d902da45d42ac84c10a9a172ca47828d1cae21f434b826481b31804006801500de10d487d948f1cae221a04fcd0b0c0200340f881ed09d615d42ef84b9096650ac21a85b30b96523c471828d111a2304485407f922a555c011407189d6476c9de8c8c80a7172c482948a809b045c6284049a3425602017c6cf0cde1b42014c37106de0f12013c0ef00921cd2001c0271f82000c7e8802908a211747e38e451f9e01347d3802f2aa21dea026c0031fa2009c7e080291c8a11447e3805b08ba014c7e7402d8cca0782014ce4500063f440388f83047a3edc01680291f2e000c7e880711f0608f47db84a31e8a01347e38643004e3f0429087dd220a110c87a8f6880e300a482e8f9680a708ec11f80371f0501360268fa700e200a4029407180063f4401b80d8809b00a47cb80670a621984a2f805903de009c7e080031fa2186c35a91dd23423284791834d28a600bc7e7804d1e8a01c401b8f83047a3edc40d8f6900921daa038c05903de4704011815d009f0c149c1404d806a3ffc01180f50ab500be35a8ca128a60aec8d0806700b207bc0018fd10a9645f47db8909060a008c01b8dd0805b45f47e7402980523e0c0018fd1046e3edc11a8fa7004e3f04aa8917d1f8e10247e74029800608c47e840039c8a000c7a28029033201ca014c02f00523e0a001c0031f2e00bc7c1802d045e3eda016c02d005e3e0c0138fc10e323f3c28080fd0e2a3f5c295831d17aa0e5c60b402f809a3f3c38c8e45009a3f3c8b58f69009e3d1407780271f8200bc0168fb702f60c6c27f404f9c8a01347e7819b00e501362b180031f2e39140268fc70c9a369c185802d004e3f0402780571ed20cdc2ae84430fd61d9c8d28f4525023edc1bd835317fd013eaa78e44809b369c959862f03da45cc329866b0eca094a016ce45004e3f040168fcf089e3f1c02695511f05013672280271f8200b47e7844f1f8e11647e48ffd1dce194c65a8fd30902000c7cb822d04d23e9c92992470c5600d47eb83311e8a0c740fe402d9c8a00b47c18037009a3f1c02d86532b2201c2026c0031f2e1c647db8e45005a3e0c8b58f6906a6013c959825b006e18bc0138fc1089a19347e48d6528563f5428e821b0f2e21141198fa710d6339c77391971fa500b638c80299f6e000c1178f96800739140138fc1009a3d1401786551a8236aca468f830d6a3b9c0018f2300ee00b47e4847d01b600a47d38ff51faa037c04f826900fd037e23e86270eaa211c340807f8b4e3f4a014cf231dce3f240138fc108fa098c64c875304721f847db802922fa11647e7402d804e3f040178cb51fa61204134807f1f4e326401687551f8e211c25b91a91fa901fe0138fc100e6494c1c9862b1f6e3f5c18b850503f900b613480271f82120401788491932113c3aa8fcf0f261c4c0168fd680071ad477380271f8235046d58f830c4e1954a46804d1e8a46547f88fa71faa)) (q (ReplayFast.packedGroup 6 0x348c31846098c1206ac2008d2312e6257c45a860f0ba6187447d901702721704288461d8ba612561f684951aa51826304894a803b007449a4609835610044a785d30822104c30489450b7e16543c18e2b111118262bf8d608a8f174c2884443881a104404a85bf090910062bc8401088610042ec8959264616f44a085c7119a222426a8642888735844a244018bb21ae4200861d0c4e11c420684110c8e36a496884430a8e103420788d111b6228c2b586088c8f11c42f884430c8e133c99a88e4899f103420984110356025426746478bae137c4814643881a10442a3463189be25e2313c5d90bda171499a896e8c3b4cd444f461b835621e2288c413081e1442026c5d90099185605780230856149a309c8dd0ad22342308c43510f5183e307856b0ad225ca307c8b50aca22da305c73b252a568212bc3dd20f6028483980a704ad182671d8fbb140a3f0a300c6ab1aa117ee241872b0a0d16c643f81e08b3f0ec494b458b8bae1fe22b9c4330862001cabe455f821a054a2a6c1ab0fa914d637c80028a3b1664ac445118762206429e450d8b82103420981030a6a361a27fc7611c5513962ee85c70bdd133e9418484888b17540d684130822159c60984448967104c20786f90a81128e0d68413082216543c781d6892b1e243a38408888b206420444438b8216f446b442fa5d2209a204c413081e04f429e440189a617c21ffc5e126250f7e1c3818a878714342c585108783093c1d58305051e372401e802287770f8c10882df055d0ede86986851a210ec620884130fa90dc626d885e86df018442843698bba089c0f04367892a5552197c5e308ce17340e3832f07720ec40f0800f20e50cbe0d7888b0b650c6e3468840862f34145ec43098ca2000a16bc3dd039d0b1612782d68583161421142bb8bb6136c8c542a5854a0aec515810915150aee080810515d90ae61c0838714e90a965688a6902062f52151c65105f6494a006c00d19ed09960068ccc84c7003465f4257801a29f2129c00d19dd08fe0068610801f0034007423b801a32c211cc00d286d08d6006825284670034656422d801a3292113c00d1935054e00681528413003464b41fd801a324a0f9c00d192107c60068c7a83df003463041ed801a31620f5c00d18a1071e006897e82db00344bb412f801a2572095c00d12ad03be006894681bf00344a140db801a24ca06bc00d1245031e0068918815f003448a409f801a244a038c00d0c29008e006802280d707240e583a9003f165c0f0400d801a24bc00f402b8b8e4c8a00dce511d7608c473040158bb215e46bc400d9a52007c17482e700d6183c304860103de0034309801b002a3cbc0158071015e031c04f88c9065e231a04fcc9d013e0ff448d40c7805607bc47488eb117a031c477407180d634a400f80150c26180430782e70c123cbc1eb807125fa247c06288fe80e307bc0f68f151e2601c41178d7c802b01ac694801f05d200ac1f981b105ce07bc006801503da006c06b80af013e232446382111a3a428c1ff806f18bd035e1f981b1001a0f5ca3090a30b4a07848f18c64818f024c1088ed4803f254c69a80db018e23cc455800d002a007c2bc806d129a05bc9fd40c781ae171c2ee80c70bdd036e99a8d2881af34d469488cb1156003400a801f266a01b42bf812f281e2522063c4df1a5103061ea931a813f327c6b1891a80ff15142d94071998e3324851406b913a01c444382e910fa0f4c03f81f303da0d0c371806b10ee0d0407e8737111e225c9a6840080ff221c174887d05ce22041fe83ff00fe07dc1cb888280ff07b403f8d15214501fe0f78d4904220e44442406b910e0ba4173888100d601c6495889680d70f5c0f7800d002a01c40358875072e4bcca4a888480e30f6c08d80d726d1014e2ee84e10bdd013627585730ab5010606c84eb0aea177c355807f009a52d402980410d8a19a436084cd0996476c35685b100e23294a1492ad2af501c60f68613001a07bc657924718be1c5429240418bbe15d4020807f018e45d487a80c105ca1c6c37792a1262101062ef804d296a01fc17285750d561bec020809f00e21b1a020c5df009a52d403f82e5018e15d438586fb0182036436186ad01b61854020863d085e4c44037805b21ea4c4a020c0412a0a081206dc1ed002a003406d40c78d5601fc02680c10aea177ca5a82e501b2031c37d8dcd0e4a1bbc95080df0d861ab46698ca5001a20fa06fc6c719da3232063c5750e45030606c85750bbe030486890eb0e450306275857522ea46b42ac40538d56177c1dc85af0786562c268939905ae1b1438188a10e45013603f82e505ce0af406982b905820134029800d00de3192029c5750c0200340f981ed09d6014c0378c631a160f1421a8c5f0e2a14ac29281c723320f7a04fcced0d8d014e00681ed01b5013603f82c10572034c06682bd05ca0b9c2ba80d909d6013437386ef194a05b439486ad01be1b041ef931100e601bc48a8d8d001600e429383090b3e0f12026c0c100fe0b0415c80d3019a0af417282e70aea0364029804d0c161ca42fd86ad0d82244c38d8725016a1c0c063809f0a56157c4299310813f24540f8404d819a034c02980c1097201fc16082b905ca0b9c2ba80d909d6177c026870322ea058c0118041013e010c095852507be16742cf83c506ce) (q (ReplayFast.packedGroup 6 0x15340e192f312a9162635580048a9b007447085cb0fc62552286c13b25bd133e241893a892b1124222c0a30152008a221c4492b1110be885850e88131b94287432f80f20684a238033004507162f084eb0b9606bc0ef9087198a031c1dc91b4830f032c197411b838a046c00e897b030e133c2048901035a175c21788b9003a22641c38442885f00746d98495085d10261bf9460830f00744aa801d030e24042eb81ad081222e46d9842f072a15f47d74409803a061c480844512ea102408285099262125602f8898888b44a400e8187120203f422281ad0bae104420987f90ede062a222c01d01fa061c48085d7081225d4094893119ba24ec0d7850d0aea0e446c98d0a8813175c0d68413082216e49378408830f00742f0844501fa25546d483f304a622e40f08975027210243b88186881310342098408888b00744aa85e1081a103c3f883f3209201e40f0823b007e3eec2a58fb8880309940f0428b85d2488a08dc11b038b0074470411b88021254267811b0a8e007420684112092020c4b681c5091619fc4c08917014e0284174853d0516174c480893b035a052431841c5803a36cc4ba840d08261ffc40885070dc61b942c489308237133c08d81c50ba61112267c01d12a9046e00e84cf023625b2267c01d1131046e1eb811b023a03f42a3801d081a104c4ba89310a121b944088861000a36fca9889170cea133a29dc1190a75151e00e850c8a7b082400f442f803a25d42178930892b1254200453b87e607b2288c3f902da077224ac5d3003a17342228954885f103420984110b721b942174445803a1034209840f07ae36cc84892b920e625d4498893b01fa0f2c37282f50786203440a88170e9a14f429d835706451006200801d11711006200801d11c225d42e9801d088a1254480450d8b7a25b2241c5d307ce1be409f84b307060bd4997446184960eea222c5e3003a2554129c3d707e6094a200c01d113216e427b8531003a1034209840100be189c498880d020a1422221c05f1261100600e85871a65007e1f9801f240d0d7e108835e803b0074304840d082610042e98443035616ec313880d088a11842b285470b3e142428381390df203f408486e3202e23c463e88ec88c3174c1d88819003a182447b90170272151c2598567126e4bdc45744458802174c30484430b7606ac1d887870c4e1de400e83ed1aa61114457928b29ba24dc9a78928888b110c20086090b7606ac31387f50a1a1034207856508c1110e5cf84430802174c00e86090906256c46b85650b8e08fc2e888f9088a22c2241c4430802174c00e8609081a104c28881ad09061fec3ff8817102215342e3823f240e23dc07e85650a11153600e86090826103c46888bf0aca35bc80b44838a1a007420684110906121433f8083257e2394461851b117d144622184010a1a007420684110c4e1fec24184850cea19fc04192bf11ca230c1ea84cf85d2495482244438802174c00e86090b6a16dc2ed8b9f0bda235c11f88f907da184c2c288b08803007430484010886237430e85110b6e133a288c401003a08fc47e81ad257e020c286840d082610444128801090a133e5cf89688887110c30485bb0a1a10045cf8969099e224a221c40107a218242dd850d003a175c47e8c73173e224c4968969012a042496984428a1b14342da893e8a1b134c200850d12c2153420089610ba617c42b185c711a24d2c288450d89a614348ad45d1803a18242068413081e481c1eb80fd257217ea2a6c5ef0bba17442f88563003a18242068413081e4d2c288854d240e0f5c07e92f30bf7142440688170c4e14ec0d686f911e1153645f88a3035a183a288c01d0c1206ac2a6859f0a220fbc1c892f30de604e4a78454d881a104c20881ab104e167c40886f90a12040c454450d89a617c42b185c70b8a143426984010a9a174c4b484d51125153600e8609080210342098411104e2044284854d0272405c2fd88dd117e4d2c09e88a28bf71824209840d0822209c40885070dc6142407e801d020604242fd859f0df24d2c4538c7d115117ee200934b116d153630484010a8e23749a58103116d14360d588d709aa186a00ec6090802104c20784111282253c2b2801d115a174c28688f50bba4bdc49a86f90a7620642fd84d309ca17bc46685b50a9917ee200894f0ba60074456850d11ea4bdc49a86f90c1225042b28413081e14ec40c880f0ffa10342088959173e45744a285b50bf5143600e88ad0a1a134c9a5450d835a10044a785d30c1225042b2840d0826103c2088b9f128a16dc3ea87f708c10076200894f003a233430489410aca1432313c4130822174c3fc401d8c1210044a789410aca10342098627003a206440784098b72142200ec401129e174c30489410aca104c20784090a7a23d409c813f0bba0072313c5c70c1203f40829191124d183e09e85108b3f104c207859e8c131824691894a8c13182430785dd047e4b5c46d460f8c4e182430e8413081e183c47b88fb117e36ec1eb8db311da4bcc45288f10ad204fc1f38d17103a14f2307c60f0c85191e2e3915a8c870fb431386090c3a176c30988b50c86228a309c401027a075c3c487470812158c35c86128c8715fc35c46318b7a1442313c609080223744b985c70afe4bfa30ec4010ba6175c46e823f11f91826304860fa696) (ReplayFast.packedGroup 6 0x198657e8af7081e0fcc639904515aa04c456080b515de041404b84d51d8d19362fd8245185e1934207866115c9198e16e824b1b29198608b8c27037630622fac6e90dda07c20ddc09509aa15ac0dd401787f206c434683d9049e0b948bf85f52782005c05580db282633f2326cb9f1841190e1f2813b0c63040cace4613a0ee34fa2fdc2450bf6184c97e8245173e091431883f1048a4b8495f803b0b8e4c5497f93450032135e2bf84d68c63103c95f80831692171c8ad84d3177e0314313c0c3256e038a30ec7490185184e2fd8245185e184c30e840f165a176ca5a80bb01861e1c3c5885d0ebe176ca5a80bb0d560aec2cf8b6d079e13841b786c70d9e19d416c811701c2309c04185b921aa1cb499886e5262e2f3230ec245185e184c2fd8ba70b8e103c58a8b6d05ba092c2ed8b2d174e0fa420780c529921e2c3af87b50822038415a80830d3634bc86a88210c3755649984613985e09142078c2109be045c6138c1909aa107c3098b6d0cfe025c20588050ec645c2309c3dd0c1601cc744460fa46a13bc0f545fb848a4bf42fd460987b6122a2fdc245047e30ba2e8c5c121a509161228c2c801b0f74006459f85ca360a12ac16d04a916562378df28a5b0bd498742458b2a103c002852d177a0914207828b1712092c16e83d718e62faca3092f306fe303c0fb82f5042209046d1879a848b103c002840f15422c0c02f8beb0b82434c3be87bd0ee61dfc3d487a10ef21f0c08083d10b3e2e241ea82e9064a01d4607837f05be0f7c10882f5261e09142b183230de6198caa1459f87a2024c16e824b12c51656860852c8b17489c7158b7c8a9b489c049824b190d151e174852e8a5b14b4616453f85be2e9a296c40f0a5a0014173853f087e2c0a29fcb470bae0fb4550805f17d60404ace949f27c114b62078bbd168e0fa402f8beb2992315429f8b8907aa0ba4296453fa9921e2c3af87870f4a1d8406282dd0496489c6ca8b031892464c85e453d8dca093229dc0c507d20b7c6ae452d8f121f1c5508325181e4f841c182f50a1308441ac44cfa99251ec5cd44b3a6ea437c03192048947142c8a085fe891b0fe460681e1029a05b2245c5c7257641cc01d836987ee0da403c90a4878303bc1e04487813a3b92230c7870f121cf43e3953c881f27ec50d8487139a0f541748325261627bc4cb8461135a122c9e287790f0a51ec207448b81fa040408189e314260e5c2964487943627ec24389ad0b8212344dd83ed0bae122c4eb82e70aa60fc498589e3132e0404869959d0ef204e409d878510d227bc0618391064a02ec1d583ad06f25164169448d9432177402992d718e6283450992db13c5122e12583eb090e26b40d583cf143627ec50c85d7022e137c509934b132e361c08187792b3a1e1443487cf027204ec06182f313de02ec1c883ef06ea0de437987330d3652ca243ca1b08c34bf450c4413a8fe1232208c57f1af1014e2e28052881f146c4dd440d875a0c92204c2e90649045e2bf8116880318dc21843b18dde31f2166c22d0e3a19a40a5807082371bfc37d8070803b007408d895484771c0c28541bfa42e4f1208dc01d023622642e0801d047625ec2088413023606ac20487f90ef2100445c83b1103206fc1668900837f0fb40df42cd803a0fcc2f181e10a7e04e4259893a837f1044209801d023606ac20487f90ef2017c49883c9037e020c9d0891707aa08ec4bd8401117216543c794c90946030c9458921027202ec49d83f105c6121c166838f1b9d08ee00e84110826046c0d584090ff21de420088b90b2a1e3c3eb8873047625d42758da90aee24041f694c90946030c9d08921027202ec48b84870bbe51642ad44018236007402f8400881300742eb89010ba625ec6d488b90236017c49890d30ef21f0c00e85d71202174c4bd8da91172017c498823b12ea13ac2ba93bb12760bd41c1948700822484398930e8477007408d840d082616ec11d88b90206226402f893129ba1df440884088477046c2dd801d04761de4a6e85088477007408d81ab047624043138da912f5100686989308237007420088b9003a25542088413003a046c48081ad081e25d42eb8c130f6223841eb937b26164ae41f8893b124226041748899122e03142304401803a046c480840f12ea100449889550822104c00e811b120206b420789750bae304c3c388e107b651ec979893a880316e42068413020a1b94287880d047706b420984110b15046e00e8955003a238411d840f12ea046c2b1840d07e641243f1859703c203c420088b90ace25ec9da893b18e6488ca30898112621cfc6d8828b05ce51dc48b8921042207dc7ee4401803a238411d853b209108ee00e840f12ea238408d823b12aa0fcc1ff897b0ace4dec45c43ff87e6178420087f084770074470823b12da17341ff423b803a020c20789750916245c4aa801d11c20284053811b047614f44bd85671171122e2dc801d081a104433f848b1002218c6df86e5126231cc4aa440f881e007447085cb07fd120e0ac844487ff481c4aa412f8386049c0e28265025e01841ff440f803a23842a681c3025224c408e88b9024e04542078901038e00340e283f7099e25ea207c01d11c215340948931023a22e408a81af081e167c49d813b07ca175c24184a312f6151c6858445089234b22cfc01d11c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a741484835982e2b84a6e8bca90631bc438d482f88ce1374263482d8176030a415c0ab1b85206e0b3881a905302bc29448259c6a38dc2288e3c9037071c3ca481983664a8a406c039008606823ffc3a90519080e101863c8f2b1e5405280228ffb332c4d58995020227823fdc79303911fde1ee907282d705ac0b180228fe71fcc87d47f58b3249aa3f9d32928311e563ca80228fdf0d243858340808f01cc023432d80020cb23f5cea71b6a3a223c9c0a10f251f860e384f3098656223eec4470dfe15723ebc4f10ab51f5600082948f3313ac116811b085256ea3cac8e71aa91e4e05380c68f1f1c7c391862b0cd51dee2cd80808ee30c141ba476f89e21b823b5d5212b1105460ad815086530284194467381de08d433486728ecf0f742cc84f305ae41cc05381328ec711249e34757876a528c4734755889215720a8c15100451d3e0a8810d03451d3617492fa8dcf239c1e2453f8afa1d0c9d88157278e33ac8b080610b32008c03c82d682a74ebc1d993b102ae032c0a9855f2705148e00980070265014601a805089ff0f0c3b894888957004c225449ba8d25322194c0a700450c6636d80f909e9076632f87048183030416c81d92616030416c8329063230bc0ec85850bb6137c35593251aae1b3c1b7912e865307640609379185905b61fc824f07ba1d0c016851102da082472c9086805b0534086802c8633103c29f80c084ff0fcc9bd40df8b0a1ae2060c1d90e9a09fc34084ff0e9a09fc3a78319065203042e283f1036e07642c2934b07364c2c98d85ed26ee0eac1d685a10b461cfc95084ab2b0a126cae081a7035203c46de81770dd61b9c06f860308d219ac15f82fc89571b8c1e885c103b21d542918527095603f433a88650e59148e215852324b51d569cb84ab211a48043a9c03903511cfe38f901b0e4903063a6827f07e203040ec43298e9a09fc3a781b703b2103c1cd90a9016a1cfc34a83291dc913fe860827f84fe0c6469281d884ff0c640ec8585266a1d343a7840f04fe13fa3a7c31903b21614981933516091d366178319266e07623a4c12103451d0e1ee94648e83111485e46ad814216640a9820901f50c660ec8319185a3154340c2e7261517ee1eb854d8736535a201c5fb0d010ca6625867f17150c661948c55185a0764207839b00be2ef45f583cb06322d1c2018b890496153458194b9244d153602f8beb07ae4ae460782f506c9100e1ea868d05d241f42018b03076a0a4c35694c88633017c5f583cb0a3651845c4854d160509fe0ec839b063109de13b827f07890ca60ec8c55065230b227dc59727910ca6207832909f6103c5de8c4916061cdc5a344fb873636cc1eb937b26160ecc17484fb177a31245f58b89189e1b949c543298736103c1f9851b18e60ca4a3083ab016a351c39f8ed917d60e04607473f8e7e025c04a8ac08e7f2df40498af68e7301cc17e46a1812a184a342c6a1109a1a1239ac1731b3603c483842578e4e4392013c5c704ad007600e80268043007401040ff803a03fa10bc01d042d1cc600e87428d0b00744144681803a20aa326c01d106917de00e85f68bf700743a044cb803a1ce2208c251044d09161ee848a83b309142088a850bf6076455182e70d0907662fd8411150a09142078a950e6210fc51882e707e2154c536864d148a38ac1f685d70ef21e140ec84df0d5602ec265806705a119362ee92d7208a1cd22fdc411150a09143988a61081e19340298a45018a17ec51880c30f0e1d84913868114a919362078a610bf628c454a87370c9a291239bd4b91c55193654a85fb14621774639864d25ae29b439aca5525b62a6a398c411154519361ea90171b6e17742078a31152a02545308c7325ae4bcc5368a9b026229e49c98dc7021202c49ba82111d8917ee97e8aa2882317ec208864c8e4347440b7468589c2176c34246b586de1b3a356c7570f0d10461228b9f0821109669e933121a91046356824508221094173840f0cc202d42ed84df0d561b3c36680730cd2343c34b836f20dd198617383f1049e10242c5c4df0d561b3c267c667279d109620785c1099e2ecc3308b3d018a030c3c3876121a6361c9e2858b17be310c07e83d50a8e0e5c2124661881e0fcc33090450e41133e2078e2b012a1de43bf87850f52198439884cf08121ad43318bad022e06ec5dc440987aa1022398c117168606ec59b46b5a9922d42330c5dd07e631cc82292d7016a04c43308ec28d5b1ad420886ad1896103c71587790efe1e143af8b4928f630441c890a91716364462046ad848a103c2ee8db7202e31cc96b93150d5a0254390c09316f91ad620784110d6a13fe5a484ff177d1ad62078411048a17746db901718e64b5c356809518951ab609886ad0d2a02d47728ec3020222ea356c3d525e6371c41891251bb513fea64878709fe312a330c10102062f92208c245160a1044330461b8b721b94a98431b8aa60b9c1ea868d049e0c6c1d186d08823014c27085db08221a04560861b05ce1a1635594b50d9e0dbc15d461b955a0fb42078acd018a53243c5875f0f6a092c16e82b501c21a6c0418d7f1a7a186c86a46818bb6104427085c505d21a3469e86d1267e02ac332c66921b9198657b840f09be045c57e86610cca154c56a813115de01cc08284d51c191996566840f155a175c57784d50a75) (ReplayFast.packedGroup 6 0x137c3559335022e21d4367937314fe19bc38c8a8300e618149e5841f084d0f0654082e5131e0f045148e2b0ef21e1426f80c30176222a1e0c3f505ca0f0412783dd04ae21d617284df0d5621d248bd4851479146628c928a9227244c54049158cd21a2c3684913805e006452e8913147a263c26f84e514520254715877f0ebe29fc26a82df01d50eee05d83ba9227263c26f8117150629fc2eb84d5083e244c14982df2055244e16c8228841b1b94106462783e221d2159c02f00322a044c78a4d0cfe025c08b8a8314fe51149e98d908527555487986d084df0bd4690402f950e09bc98a8a87003209bc1748a9714c600bc1f9899900be29bc145840900ea28cc53d837f1c560f8c17a821105be1de43d787c3261e0d6409c81dd01761cbc159402f952e16f45318a87003209bc17483d5148e06b41f4899900be031453783cb29921e1c3c4876110ba1f1c7158a33293e29ec17a873d0492244c0178a9d151e1b9426a95310cea0a4c0418626922729ec52383e915424f8437c908305520d8a137ca870032244c137855314dd09be00c8a8712262a5c8608a570cfe0f1c1738a471332025ca4f8a7b03ee0b8413787a30f4e1e143de928b1542010454e83810dca544a489c9151226291c52b8a6304962a1c54b867f122e28cc0d583eb04e5245e52b83c70616092c1eb9351244629ec1f5899905b24fa417a809703ee344c953491394ae298c4898a96922b29bc02f899892272664485d4c928d2198a484ca4b29f2294a26bc6550c9e42b2146cd032add00665528a9915120a3434a8a590cfe266c04b89091dca4b841eb80190076176c20b84d70d71242605a8ee50c17182c04b80951441182e4c2809d13110a3654c83d513360a342e392e1047e4c545248a65018a4bcc9738271154605c437c814900063c442ed915b0d724b5c25c8a910c16330c3868824851b266c1ea8a35012a0a3452483f31b6e02ec20382d90c261354548428d933628d471587790f0a0f54a6480c314ca02ec1f882e3049e0a341928d06920b1594a4e49038af217c2480c7b30f8e0d7a47fc13f027a2c9247ec8fb15a6041457a48fb8202040c5ee464981061922472c3ed11c911ce3bc84730ef923e61e992f28a130bd428448f7a5e60e44a7848f5827e04f459048f385b652ba478c2db282d23be09f86f9213123b612582f5078e07dc28482db299a1f12475c81d213123a60fb88e784223dba472c6f90da911ce40881ab08e51046372939a865b0f640d883f7071a0bfc99990ed068650cca18832d01ae10421dbc13f076d14663c68873160d14261f185088823104428c48e3874a0c7a006c3f7001914261c2850891bb04fc46e48e1842251ca46ec3850311236e2aa854b0e3512ee25d8a2491af0b9c91148d181b208b2466c2e10c91232e33f8b129193268c04b8ab68d2f1b3c366846d0cd21a5a012c0010049231e3559372918704ec1f288a491830f8c10894be917f287c51c92db148509ce1e7867f1b4202743bc877f24f61f3c3d48272868b0f44ace8d3f01fa020c1a2950905251e060d58781274119ce28581308cb71d9432d88750d4e19ca1afc38506bd22f604b956291730de41d5840491270f44449404f82d2013c0f748b7916e025404b8ab2916f32544cf488791ce221a0d9c1b32a75157e08c855e9163176445848398b5220e2454c8a928ed22160d7953e86770f24442432d86760cb2312c7270c4922be1f388ae916b015441948b18afe33e241cc59b107122be09f8d16867b170c19e48ad8d4e1bfc223919a914b0404ace489b8cd21b4243ec76510f91dee04e89c489d3031c0f0421789d2085a294c3db024a0722292d087076a1dec6624025849e00921e0cc6d0782528228bc5df086f42ec4529588805f03642ef857509d606bc2e58d8b162a1ac411685250a52226c8f684370c5a145c01784b10d9122ae6bd946e915332848dc836b0ab9229e41e85df194246e41b5856083cf01cc0f346e78dba1b9a452d0bb2ac91ac6394944a8cdf1f946cc828e860f19bc32786b30d61009610e8307004a0f121e0c675196d0c1e183821f0781228e05781a8914318a4a754527807200d4293416380ae016c989404f82c6013a44fc5df03c205840e3402f89d61b3c01786591b710e8e1d18292805f1b4401781fd045a1c6a44ed021207608dc80346af8dfe1aba44cd3df113208dca0548999efa08bc7c848978072563a449c3cb15b1223e6ff8e33030238ea446c5f924511b7e2d686de908317f4347c6050cd5188e12792cb00de00dc84b4505a4f21572281c6231f9a14147dd428d87e2093c1ea8841051a140c34740f3836603ca375c6eb1a6d222eaae8f1d19f620ca41ed0bb26ea4c9c86f938923791d568f7883c882b392420a8d691c8d18d689b805d0ea904cea03955902650a3614986350519222684794e48ecf13ac3b346df8b561b7c1e2488780460ca4040459584a21652343c0db0d0d221617a81012a59220e1e188150eee0f7a440c45d1d1121f632d867290f313ac2ba922081cf0b64073487797ea2fcc20f8bf08d0f1a3434386c90cce01c243ac6cf0d9a199c077486b903207aa432c59924a1217e0f88447105d213637686690e49212e9d882330345196e21886370cb5212627585752775211e2ba92150f3315d437f8798908b10ac05584a6907f)) (q (ReplayFast.packedGroup 6 0x95e1ee81af122d009612783f504ae036c012491799d21aac012c2e5049e0fd412b895d043e0094077828e910b1a3487146ad910a03022c9d30d122d157e49a8f728a4b0b742c941ed83da04342af852500220ca20f6c74303da0ecc1ee81c90d5a41ca292c5e3023204342af81c70a4925de12583c706160bac108838103ee13a46a592bd1ab525d6a948b6882a70104060406ba762054c0ab806a8487090c9d948f391e61dfa4b9c21107023bc24b7c3d7257125b60fb896980e638b24b3d153258207424b0cc6b249a35124afc95f12ad086610c872c908f092c96e42cd8726035c391422d8362172435880d909d615d4423822d190504ae341812b16b60b323c0c24b0f01094614782910c7a094401f84970161257e39588cc92bb0b94856452d870214b24adc2eb0d9d25668a992c10395255e1e381f7070e0c9a4aac151270a008a4a9d4d90379253e17a824b03ee0e04a7d494d85b607dc12583e305ea0e049b0872b29f5132e1c084ca9297158c63747d187d206ac0eb87d12b39132e1f484ca92930b6c1088fd8841b139c10649478dca49c24a2c597039d1d5603a87190da11a3e3aa868f0de1012602482d081f70bd407d44698cd211a224ac4dd092911ae2e4846a92870fd48f4491f87c6247a1dec5bb1ec509dea1f83bc8003000413b44118b721042027c3f7009d1bf61eb86fc8fc306c43f049418736069a49ec2e11ee124ee1258364926f15f406048c991922b7249ad2c1249a06a2471c39b2921183e1e381f7126913b6471826a885313b421480db09ba183a49ac3812a251ede0a787b68a230e4c0ac81a48857056c221425583c207742d080cf019202bc30a81a1001601ba104c5110222068a0a6c1210856080207dc381225501ae0058119065e01aa016d3a3005a053412a8208805b0fe428881e1021a00b42d080fa90ab07dc478465d8cba215245ec4dd08ce02ec8c680c090d722f4aa68b0a858f0f3416395928ce3177c233886a8cbb00041a1428daade0a3432e867092673ae471385391d3124c63898346925f05ec6ff492d8bfa17e438245f58dd217d4490492b81fa5672494c69b0a31249e3b2892103e219a434486d0924707c4490449188ce13742ef882f0922111c04f8d2e88d3199c35d86c108d201c2490c6cd0d9e199c04f491f84960b6c9a9491b871a540248cc4dd267d08966868224922f0f4c40348d391a631d2489c09501262d620c3c5e307ae1f6c0c39426877b178c65083bd105d098e2f0826292131ff450b48e186fe238237ec5cd240e0ffc0e746cb8dde0cb2264c4dd092a2084417836f0d95125635384670c4a07c4230c09f08524d8a150c033228d052e37e814a84c713740e382a11042453c3448262854317342f08467038e34bc24a84c8853b06b409d846103aa0a8414e9354920b3db49938f6a91d729ec37c8aa0914715dc45144ad85ea0f8ca9984ac8c2b172430a46419abe09b2265c2f504224a2c0a4944086270f2c42e83128743050c26542b188c61074645424381760e8210ac2150562190412142318462394a440c88111d503ee1d580fa91df002c003817684633af41188e62910323bc4408ea691df116422f8e8c91d7565c75248bf808610d2445c1f7162121d6032816e905b2c440fb8b1c87870c8c20f856b0f7e200c1e147fd8ba623ba3e9c3931a8d1f463c3830f2a651ede1828111263d196e2e988af0df204fc475460b87da052437c912d160d0d161c983448b174bd4438446b894e12a4215846b0045145e3db914a89d30bd43e887d30e5e1f1c987442787ee351a1a9c565183501268d095210afa177c024876a868b0574a4842b382ae524214dc213042a100a087c10f023e008a149c0732951046e33480da805f17842744019803200bc15984270cc2046c52f851b1482264ca64840914ee1e1c42e87610bae0fa417483d509be4bf408b8a2d15261704a6e8a6b0a8e0e5c32d83b3076a03040a483448237102428d82e909be4bf408b811b143e261c51d8a43035616fc71587790536196c51c8131052628fc08484d512790a6e43484df0bb603042e984e7160e1fe434d84630d9e131c1b784cc82370ba420484df122a0a6c1a98e2b0e6e1de452d87850186260c94580bb027203042bc93251aa21fd4351811a86a70a6c17492fd0a3610242eb83ed022e137c4c689950b1615e432d93250262262c3fe82931322166417a86e52b3a107c28b94d306a63d2a2c5c409131a0fb406090fd0df224144c8429b85d24bf420483ed035a045c26f8a23130a289c51794c90f0e162c2bc865b264a28941498a2b0b320f2c17a84d5083e145c39e9011053640aa2c5ca2707da03042c58149120a28aa2c5ca270df228c225dd1892829109e159802f0032162c173843f016a109c5288993145a024c1708ed6884f162c21f80b505ce182c25d8a211312109c43a8e2a8d2f177496b44bb8b160b9c21f80b50aa612ec6d087790f0a430408b8697105a22fa25dc60b130a137c35586cd26b212ea43ac7790f0a030c05d86978bb6137c35586970999162e2c58a5114be264c97e80b5145a024c9e88787299229046398117026229aca7c8a928b174bf405a860b0781109e5108a370bba31cc96b813112110f060398dda856700bc00c82b31226245c172824f0782109c1d4858a884f0f0454082e5049e) (q (ReplayFast.packedGroup 6 0x159463741598c060e4c1668701043e193c4a1411d8dca252a018c3370062000a066c16d018215f4015811d1ac2033208ec57d023a506427581cd22360ac41d580a304fa064c9c186150e16016c9e340cd823200ac5b783cf179e4e8c0b680c10afa01ac59781ad000a03340f58ba907da03141258d7b17ee0bd40ac92ab0d360d4a0accbcf18521b941008b6e805705b406081af0056172c1b1941881a705b406093b102b24eba015c16d018215f408c80d300562dbc5e78c231852025c33f861b10c62004a228c1a81a705b4060857d19ae0012066c5cd1b0a034c0668671077e25521b1c6b111a10c466e786f085634e8c0d08f750146054213ec5cb023a13ac88d85770a4e1fcc3a781a302b611120f6cb6f03ee2f3a0f5c75113f905765b782e113f904660b680c1049a01a403ed30d290d01a60b680c10afa335c000816d018201a44fe800505ca07f43a1857d19d201f4387951080fb05b406081510e9e069c0f5802300b627f42c4876a80d305b406080010e8633a487f81510ec6008a000c1ed000100ae2ec802a800305b4060815d0e060fec18881fd0df61bfc3a1907d07ba07342be81af046a01a4a0386dd00fa4e04219800080fb501c03e839e80d305b4060815d0e061d0c2be83dd0b2a054413e91b900d241cc0d08599088601ba034c119033201a213ec74302da03042ca815102ba0c4437d86ff046a0bec38183dd0afa068c0d3811900b64d1c22182b10b321b7c0e7827d08310c460b680c1186209362e3930882bb05b4060857d07ba06bc29f824d280e18d418882d7039201f42ce87f502ba063c1fd8362849b05b406087430afa0f742ca8151278e09d43fa9073089209321cfd1370faa1b9a000c2fb0e16541c000863c86c70f1436c871e8623056c03093c685631dac35e91aa82330f740d78119021a09342d786e6849b0464086888682db022401694c5029b00b49c7805f005a4e3c4fe402da60600b2048c5dd091900b6044802d012217ec5e7409197de00b6044937d011227f40b68b6f186202441588c23029a024404489fd02da2dbc1588c23005a2cbc5fb83e502920bd45b786f929aa0932158cbf705ea19fc04b86f907ce535446687a90f920d740a4943a840321843de860e812330c40b68b6f13fa02241588c230122053637186e5185204742c1814d22be10a4100409186c6218c3d48861102205b45b78c3113fa0ac461181f705c20e4c29884dd29760e7c20e83111852139c2dc8090873f119c2e6956721f219d4324436382da2dbc0448c3113fa0ac461181f7072614c435584dd29760d4c188c58302560c421a9c4dd0b9a30a430d86751a5e4cfc36380a90cc90c463db8583023a137408580a9088a233c28842b18cfe025c15888631b7e186c3718c29023a306c10084d5083a102c40287ad11990ac604b867f0f5223320b6c08907ba05b45978c310b3e308c2de82b117ee1aac18886e512fd0c460a486f905ea0fb4172831108ca535433a835d0f9a54c2188c14905ea1b2433a953110b61e143e193a528d60d8a158c08904ae30c2103c207249a454c4968dee81134c0c04482b11726017c4ec42b181120c44158839b28c20d4c2c9805f14390d4e4f28bc7163a03149d2878b0f6a2fbc986891f16b90c469a882b181120aa65e7814f80be27f2044c089029e171c160427fa41207840acc3a92791053e0a78ba904fe02220a7c08904fe27f41f5814f17ee07b45b782dd12ed053ea608088828706b41e582f5073e4e92044d30312f60f2c185808907ae36cc986930b26f60e6c97982d907c24fa40a18b19168a2c44593888b0dca0e046a7894e828706b40a1814f0dca2eec60580c502b1053e15480c5029e056460542a9973a2d4c0a482f50df20e04126c60f271a0d720a7c5b909ce06b42e983cb018a05645b18829049619041268675180e173485e9207010603f447887a30f4e1fe440884630a1e1074a9b414393b2285437286d681132cbc4fe8ba9035a175406283e901122dbc16e824b02b22fdc1c98143223630a427386e5049a308c2e68f75039e03f41d583a9029e16e4372880f0626304c158850e828725ec5978ba913fa03140448b6f05ba05645fb839302860aa4614811d0b061edc24181a28553020c5d489fd018a02245b782dd04960fa41e586e50b72409c33a82a90f62452c34d94c285531e944b1414f8f0e1ec491681da8287020c5d48b6f049627f416e8b2f07d203140d683cb18464ff433f824d254e1b94188831518520474787408997524254044409186a6141a044c3dd039a30a42dc86e509ce41f461183e9018a17540d6895102b22fdc0a781c901fa0aa43ad878703b6050c0a389810122022439887e7085e209c3fc89471022216c2b2850f0842186a217c5b90dca11dc23c842f0c3526064c28c22855316e4372880f10ba304c28784750c3505661f481ad0796052417a86f9274a420c3c3878b0f121cf43da87c70552367a0a7c981029e056419449818726020c83e8c2307ba073461489810eb6261660d84d501c926062dc86e5101e2174609861b08ea143c8eb850692ff4324614497d8b024bfa4bdd303290d25e64ec8b53173a0b849ad482983ee2d8a36bc9cf13e20f1c4a740cf8dae13d2064c3f903ba078406480cf0b42165c41447498b060e4c0aa82098e92082248bc4672269) (ReplayFast.packedGroup 6 0x3fb43838fe905f90c7e1cd89d9000a0ba437186e517760c7c360872b2b8256f218fc39b22410a9e56789d914c6017c5c98101070e0a2e79c8e33050f5344a6d4279a0ea54e2129d2e7081d08fe7648ef903023c2a118c8b701262b2a111c3e9018a145ca0441db870e27920e6ce1f1c4e06046fe41c991962d020c3cac50cfe2bea0b9c13d027e2ca20b5c4e10da1046608c807318c504661cd83f1075e1012078c5d9018102b61e3824b05b607dc99e826a8037003c4de89f107ca06b44f283d70796006c4cc8119039a273c50a86e5143a4d0c4a789d88037003c4de85d7290e0f5c4f889e5003628542e5838302760f2c17a83e5035a481c07e934313b2253428489cf0f8a1f2c83e904505d21eec39e878d076a0ee4191831f03b61b8c0fa82ab051e182c35680c10b5215d4962401b87060f2c17a81050dca0c8c3dc8a1d02760f943e18359035a1f3c3c2934313b20a9c6d7400f847e0fcc0078da9276a178437e81e1003204e400d80ad01e227c450789cf0cfe235c63989d911da2792079c38305ea1b9485740f1a12602b600d823f0516287200dc01b001e36a437e80190bc2094c9da823f07ae02b40029343176a2eec5a980970cfe03c46398b9281e304144bc40ada44608fc056401b847e006c91180ad85d2001200dc00f07e61fc444f801f003608fc37e80ad07fe17841298b85276a2d8c06582991b5200640f08c7304462d7410881051c0502b611f800f0bc2094c5c293b516c60fcc0f081391b521bf400c83d7039214a407e8b5d07060bd41e586e506461ee43e18508803f00d40199048803731cc16e824b07ae003c37e87f12792166414c8da90032178412983f329464ed411f840728c2229ca1293e90036007c1088c07181614f45e3401f9bbe391c04b81f717c1006e00283f3015a02ac36186c5003e006c38b872b046102b600282990bc20784055801f0a961c6438b912f04620a1c395801a815702ac1088e2e815730042b58c0a803f552436087151d6d003e060816d26a2314c9c9801f015a0f5c0c385e31b36003c0e4401fa6a203040b683f307ae007c6e380a7128a078200fc0c102da4d44629939307ae007c078800f0156251200fc01f209102b69a880c102da0fcc1eb8dc70fb6481427d81e0801f0fcca13800f03c1007e05083f3014e00bc060816d240e007c2cb8227294605cc0568279244502b61f983d7035e02b4a1381e101ee003c1e2859d240d02b61f983d70b2e1694079920681570fcca52832880db10240528c23276a2cbc0368ae7012a34fc3bc87852992030c5d480bb0a8501b620493b500be2f3c59780a518460f7412b8ba9299203143c3885d00da029c6c59559039230a475f80430c36120478d406da76a2cbc5d480c500be1d9c1ee85df0e0602ac050816b0ac2112403691371be902ae5e78c230392073c2e58c29227204cc30d87f51d7e12049438f1a814b10242ca80ad014a02ac57385770bf60304381857502d646ea2fdc409150e017c5e78595015a2b9c2e887790f0a02ac052841b165e167e1fb82272489165620494e70aee41f457345778812017c5e78a870ba21df440887790f0a04040db8c29026210440608703276a2cbc00194c90e5e2ea43558f40829b10244fe8dc1185a05342bb94c115ce0f4459780c30f0e1d8424e85899a7e4cb4611457781764ecc59780c51752150e12783f505ca247229fc2f50202542a293c62d0c661b4221cc043087114865d4821117ed07f60fe87d701dd14461818399108513060c08570891b019c0208ca088ef117485a852087f72fbc1fd848d0d2e2c7a1fdc48d163e2fbc1fd823f17a10fee5f4851114e20fec5f6856717de123458f85dd15b2040c6c387790efa205c3b987fd179206141fb947c87f72fbc260851114e211dc56c889302062f445f7848d163e36dc05d92e70a4e17141bf89e717c601d416c83fa8a4f2fbc2468b1f202e04e428890e714e114465f785850a222fa42468b1f17a236a45f68bef07e6279c2938ad90bba17b42e28be3012a4c6c1ea8695117602d4785856517b5149e11f84288a23123458f8d9d17dd141e2ea813d0c6113069688be8891b2f44241c9e717de120c538848d0b8625f2246cbef090629c45f4848d172a1614260448d849a2b642468bed090629c4a6480c50f0e1e2c3c487610f6a1f1c6b88b5f07aa4ae45e4821105be052437c8d9e8983120c5388be9049a2b642468bed0b764c545af93a10ef21e144c1928b02722f241c781a31e92069a246cbef090629c41268ad90bb215ec2f685c517c6025439b8b95262a02d434a88bb1dc9120e1268ad917de120c5f48103278a1de43c2841b130651ec5f68139179215e438187dd07221e3a241cbef049a2b642bf8d6117c638ac3bc87850836260ca3d8bed02722f24381804c83730f340dc424d97de171c973824c88f30d8ca45424d97a2093453883ed17da354c3c4874717de0f5c9798bc90ffa348c5f4447799b22fba126c24d02da2fb2126c24d17dd118e33a8cf0888b159c19040258cea1a2c6368024885f33ec7f444298b8e424406644218e76010c21242d381b625941694419a12201a21fdc5bf012a32f21f0c7270e5201c21cfc38513d10d4ea718e2a866f0ea492a42cd80b6112a09ac58302690ac6260854284fb171c8c8421f96c61be45c442018dca)))) (q (q (ReplayFast.packedGroup 6 0x47c207808107da04a44d885c12b3504a608f840f010228741eb92f313e6196c6918a16823f287408f89b10b8e4b9c50e411f823e27cc09d83e5010204042eb959c823f27fc50e85d901020c2c1f785d707da15e438183910d721c8c38f89b10c560404ace813922ea0c42040c3fb13fe04a41cb8a1d07a6074c09c823b26ee4ae42c283b307e227cc6c789db0bae285c040840f19ca1be46b08a11141255b4a108565083e418c3a3913110de2d2c2944081943a08ec9bb83b30b0a0e5c1e9808103520d04087c03724b5020650e823b25ce171450883d326ee056c1d98d8f142e4e3c4d885c107a24d2c26980fd023e0634087808103821dfc3be88011022282420f848508161644395850e8103287497385c51422166c2cc85d907a64ddc1d98d8f271e26c41da858526960e5c041809d0102274425c943121ba155c80d828d141108ee4cd8139072e074c2438483081e05c44c183ef094631f41d88787268a1b8c50b880f077a26c2094c3ed0bae0e5c50e84f7133608ec4c184830f12103c3a384f913624d1497083ef025224244f944f9943a567407e8103142e1bbc2bf83470a561c7c392863b203108ee09d813d13e608ec20744f787da175c50e839707a64ddc95c938f0b0a0ecc4f989b10346363c07e8a172b3a3f7c97381bf0b8a2842243c6f307da175c50e839707a604e44c1878d10e61ccc34d848726ee4e3c2c283b3136256742ed80fd0bda46c43f781a9268237e2243c13903a60fb42eb83971336120c20781710daa0fbc50b9345076224ac4d8448393061e1c3b083ed0bae28742ec85790d7226c4ace8d8701fa285c23ac6ef2b3d0af695c83ef11f20eac1ea8cf309064b6c15e41bf8bb211c42bd8da90d7226fc4d885d7037e276c98a89d1016a1a546868486837f4c2c1cd81ad0af617642f685990be211c41a684f70532084421b82ed1f1e4fe41ea848326360ecca1885431f261cac7ca81bf1f12225c69381a8837f16dc28084f908ea06fa2a1c283111a494c44c453d85ea0e04a694529a026417c1568f308a2f333c73644fbaaaa20fa213c5850e490af615e8b13084e2e3427d8769057d13ee5c682bd1626177421381b716e236dc2f685f1017631cc4e885c509a60fec5c08407012a29649bc8612857b2dc45c58b8d13a213ec52c934b26160e6c26982d90a2e2d9447c8529057a2d52294c5d50451145e5c584fb14b20e6c28b83fb07a6105a28bc38104dd13ee1f684fb080e0fec1cb8b8b027a05e415f84270baa074cace850701fa2e1c1d886ef02e20d1c39292b3039913ee5c585d516e20f5c27d92f314b22d9428b86f9170e104c6dd824c89f705b45c5442797162e342c2857f14b22e1c2138b1309f60afc5b8851787ae4bcc4728b6489f70fb42834427884e0afc0078b70884f2e342bf8b870b0a29642b18103278a1df43b981850272405c5b84407857e040420384fb0a2e2c4c21383ed0bae4b4429e8b8a884f0afc27d84070a2e109c080830b02f204c45c385291e7d109e2b185790afe109c5c54517857e145c2a185630af215fc587820d1619150e28b8b09057e040418581790be226cc27080b510d63b0c77081310ad24b445874517861605e428b857f0b864b5c96885f10b421384060813d0a860d2c64186990dd5150e05a82bf1ece3b2c2b486211401145e15f8517266a175c1f681010af22e0c29ec13d2b39145e08094dd0efa1dcc1ef8563266913ee20382bf02022e3458884fb170a53743be877316ee15ac1ef44fb82024f143be877307be04049e287790f0a2ddc2b185691712260ca3d8b6f02722d8c3f68391091a467a203c40709f62ddc15f81010ad22e242f093b516c62dbc1c190e707e651f227dc5dd25ae145c2ee840709f62e1c294c56b16f113ee18581790262158c15f81011af202d427d856b16d5145e2ee84070ac60afc080830b02f2405c96b8139026201cc447837f21cd13ee5b989c7012a3b0a276c6e505ea0e0ca694427841a2e1a203c2bf07ff04041c392c7278902162eb83ed010a075a15fcab9158a2b0c08b8abf15860afc553805318e62af455a8abb266a137c4ce858509aa28840988073020a383215fcabf07fe101c15f8ab2880f288456193350af22b0420394c91339101e3c38789101e1d1c20887fd156a23e455b43ffa66e2b0a15fcabf14420afc56082e70aa62ad432d949f156d0afe15f84df15850afe4818ac2857b0fc498d83ab075a0ffc15e82bf0b0a4bfc2cb859b1bf24e64679806687ff0b8c2c2893526960b9c44c83ff0e3e18ac2ed92d70d1d0ffe1518898876f24341a2801f1fc1081e10382e7290d0c7e3bf877d0f521ef4276420793b20014174820707ae0c7c403820707ae0c7c95c8b9d13b200141748b53172607dc1c083d727d20e6c7b9431f840e276400282e916a60f5c02f8b9327d225b2153d2b9071e0eac213420793b20014174805f040e2d4c5c981f713b22b3c04983cd054e2e741c0831f14c60e6c2be855e863f0404a7a853e854f35ec1c882a6840f276400282e916a6017c5c981f7159e0b6410383ef25e60e441d583ad054e109c2e08b1927421de43bf87850f52260c0618d75027202ec5da84dd1b9e52ec234883b22ad081e5ce8b9307022ef437c83e713b200141748b5303ee2b3c04985c1076e298c103839b1dd63fbcac29389063e) (ReplayFast.packedGroup 6 0x53c000829506da0faca1f81b12176153c2a58833122e16d405544438212381221cca9d03fe3812055c131079602aa216c04707d60a5426e943f045a053c0008d2f094e16d421c814f09ba011c2538dad02c2000414a8131045a08cc2f0882f229e0b240e3842d007207c472b86bb22aa551438b82fc887304c41e590bb140a152c055c4390dca02ac5198a7b14ae06ac4a740ab83fe02ac7074439953a2bfc5c282591815011e119818b00020a541b684dd0bc206c41e184f1122e0d842508047285a1adc0398d0e808f053c000818b07e6178406581e10262031c9ac804686db1784393836d07871a2442f809e86db16741f985e11a5e246401f9147210d0a5626e84670bc206c46858625092a20bc223846107c109e616f8232845b08cc0a7822d06da2f8413c829486db053c56b8233000229bc002831703762f9c020829585be2e4a13cc233287e0012116c14f15ae08cc0008a6f07a22f1c18b822b17c208b45f38385124908ae24e809504f1062e0a78bcf00022a1c00093b52182053c14a80010ba21df43b98101276a43040a785e117522fdc60d838329120adc0c58c290272158c27580d9088608ac1ce93f886bf07840b0881a8683040c5f3432f812a025c15f42b3975e2ddc4238c00852b2b3c56f839d107a4fe2119c9fd029e27941e5800f135e06ac11989cf21824ed44ec8235929a27c2119c51b290d053e639814e8407240448f41a3868223020abc42d10c902be280847680d742544fe4001a76200040ab857d034e068c065823301a202bc0358f488003055c2be8da900021fd46c089fd1b5250f41bf83930732055c2f0800122ee15f43fa8d8100d643fc0f9880d0aba4ec425c88a904062ea45e78bf718520bd40848c31065e2dbc04980ac84070e4c5678adf15e208447c78f8d08b23e22000c57d02ae4ec400093090be2166425c958880034ec46d4800109721314618857d00d61c3c1cc943d1b5208d44ad4001a87a36a44fe800504060bac00042358bc215f40ab87dd03fa4ec49d783b307520ed414a93b101a2032c0578f4927624ebc1d985e10afa055c3ee81fd0566080c25c84c50d8e19a438787150ede08d2101d3af07724ec42f0857d02ae1f740fe93c72b125514387870b0b3208d43f0880d04050cbe2f0857d02ae1f740fe89fd00be52145d493b527624ebc4558bf7019603441d983a9076a084414a80af18524ec42be8bcf02ae306c7a482b30dca398c38587152402157425c8880852b06849c19341065e0a52000d3b517ee0d7c0ab857d287a2ea40008b6f06da2f3c1cc884a86db07ac1f3897680030d7c0ab857d0fba0db45e794d500010db62be87650732213411a40018bc20d7c2be81570fba07f45fb943d13fa0c2c0008ae703560f2c5d483e70bc222ac84a82112952402c27490030e560924a0d900d0752532a1afcbf713fa2a1c0a78bcf070601cc1ce8e6502ba521484a435d87961b9408283c28693025c33f942f0cc50d06397835e864f245431343119c56308a160cf791782396a15ec59924bd097e8a88a6681bf0ea4a2440b781be1fac6da80b684a7082c988423b8a920db2114d293069218cc21c421791fe04ec59e41bf870a2fca078cdff1c7605f470d40df8fd63a342268e9a8137166c888402980524d72016cc4d005a0064612809b07a6037c62580f116820fb49798c090df2176c96b86d5188d03c66128c730135037e04d8c2501be31cc5a040df81e230241f380df189a176404d802d0032175c09d86b915f6190cace8c4701fa170c377908481e3037c04d8c25005a00641c493b516820fb42eb93510e062bec285871f02721bbcace8103188d026e626802d0032026c6128139202e2d0409e8c4b0bb204ec604857907221c0c391804d0fea156c13a871f0c5616b4a91409b81e22d042eb83ed07f630940168019189a06fc4528afb07ae260c3c487c7013630940168019115e4bcc60441bf8bae0fb40168019189a171c2e18afb11f65672078c3fb189a30940078afb0bba00b400c85d10efa204496b8c470dca104429e8c4b276a302206fc579189900b6612802d037e0fea016cc4d184a0c2c06f8c0925ee0fbc1c78b410b0a4c2c98d935105b202041ea8afb17021a5405a83ed0b8200b40498ee5061a24d412f8ed281bf0e04016c217189a08a457d80df005a03c2114cc4d184a0e6c10b8d2307f60f2c623810929ba1b9479c877d0f0614f43de886718120c9c30d92f303ea19d41ea8d2b289a2e0210bcc25037f31341e992fb26964c6c16c8c7309a602041f88b41176e175c114409ba5ce312a046c3fb020a2c02040c9ff04760fec0df899b010226fc50e8697142e02344f992f3276a0f5420789d119e22e7c825408d84760fec50e8081137e1a5c50b86e5001e26c40df899b02020f442e0901702720e0c07982f506761ee43df87c3100641e420892d9081e4b9c2e283e7142234341ae83590cee19ec240809b011a4c5437b850f042e276a11dc08118e626fa0dfc081137e0fcc0df937707f506fe04089bf001e26c41f98a1d26361a5c16083d5142e17144e892db1421020608f899b143a27fc09489b101024b9c96885c5142e28440df82bd13e5020650e811f133627fc09489b10102103c11d85c50b86284450b82bd29fe27ca11dca1d023e4c044cd41298b8e05b4129411f93fe)) (q (ReplayFast.packedGroup 6 0x51ca12ac02f081d08cea8d833a845b2c4400782be84572c740078ad6842f049c04b800f167d08262038b5c84030f940d687cf04924b3a0fec85d0f4a0f3c3968d5904d907ee1e781fb0cfa09b20f8c2270ee2008a0f7c13101e107ae71882871e6d058602f8911179d055e17290c281930fe49d78c2d0b061d24064820917ee1c2c29a41418b060fe412a406d8282172c61489fd00be2f3c0668a8700da2fdc1c185cd1846055c60d406d93fa017c5e781410b9630a40668a87020a1b942e68c2318620584616806d16de36fc43087bd12ad058602f8bcf0b9630a45438411102a1ddc0b0414193fa165c02f8bcf15ce30c40a08c230b9230a4a6e87790f0a07ac6168201183507ae4fe802f165e030ca6480bb296a2ea20a0c59702822fdc618859b08e2173c57383d113fa12743bf875f0ef21e1404a81eb165e1cdc0618ba901760fd435584cd09a2134c246895d27522dba0f5c9fd00be2f3c57383f703d62a1c080838703c204e487341eb93fa017c0a7814d16dd05060f78ae713fa0504614834d00be2f3c0c5c2f503d505062e48c230282062c616414195ce27f41e8849d0ef20254434805f179e0f440d590c117524b7458382ab053e05020f7c34d15ce30c44fe8b2f00be2f3c17a81f1185a4a2c0f787870b921d8418841f180be2f3c17a834d15ce07bc2e48c230e6e01045d441ef80be2f3c5738c2903d75354a8a41b3836600620efc435086618dc19e41d1842e23fc60241bb8262145496a41b38262223a0b4cb1d070e291a0b3c5c508ce195a0b0c1050ace0f7a0a7c0cd15ce16fc0a787ab20f24e820a7c25b02ba07b46ba412f878e0c7c0e0412d80be2f3a093c127141e02744d74127812e024c57c40ab84b602ac500809315d504566eb817d1bb102ce059861081b30cbc4ba809315c502ce43d80432b3d02361fd8101011902ae1978a008153170c931407189be44bc8ae404fa38e17b2017d0c10156003c11985e100e202cc02785cb1836049c05484c503be013c11980ab001e01c42e58c1b024e0f7401787fa815302ac1ee80010b320454017800f0bc21fec09795890ac21c44381938900e652b418086bd0c31013e08a80b3000201c401780ab001e08cc0a785e1036211e460d812707ba02a40e8804f08661e4c05080d902c220642d9802309e211240f88669025905862d484bf096204bc03980b681b302ac01783dd03a20ee42d78160816701c401780ab001e08cc2f081b101b202cc2d583b90b5e306c86b816108f2049a0b0c02f015617840548793036607ba06cc0ab00e2172c06c4157820a107c2b586e509fd03660a780ab001e000400c8c1b179e30a46118105083e15ac3728882818f0fac5d440b3805e02ac06c8157039601c40d885e10b6611bc059803f00024564055802f018e21fc0b48019001e421c26181610aae223c60d870f104905860f58c1b104a1c64a56834e818f1784055802f0b6102ce01780ab0166031c0e883ab07524e0c0f74157805e1fdc055412d80e604b206cc02f015616a427980d907ba02a40e881c705aa0ca206cc23300e202ac00784eb024e306a054c3dd2a4d01c608a80ab001e17840d884670b9a137458a80a90b6601c427883c3283d02a605585cd08ce045401785e10b561c9c86b80a30152031c0d9826280e3045435386a309ba02ac2e684670bc206c440c85b309e2027c038815704c500be01783f7000202ac00794ad029e0e7406c8523233a38ca097d5890e1a1582017c02f0156003c60d402f805e04560028232805f04540178043006a02ac00785e1025e551414686670cd201c40f8846d09a241bc06a86c500d6145a097c001046600bc01a8043022a02ac007814f025e22040b080d500d6059c7368ea50d820bac26a94791845059e055800f005e00d408a8043000204bc440814f0076058406a806b01b2059c22c8e6b1bce1b0417594791d520064240856b1889059e0178043006a38d20b0cd67073a52b473f8e7d08b239e2097c5e10972421a096c39d295a04b2093cba91852308c1a48b6e822b00bc02180350156003c00085e1276a07842a58c1b104a1c64a568e32805f00040a780d92a5600ba06cc0ab0aea17840938115038e172c0978cc481574ed4023c18b046600042f0822d0796011c9ee80ab02c20bd406c8aff15f213ac00283e70aea010421b8af1159e13540dd832f057e19fc29240d9845a0f2c0d5816105ea00040238019046617443bc816703160f9c3e78249015631142ba80d907064f74080895303ea17840028041176a092c15b8b7f02720f5417481fd051d059e1168001008e00640b082330ba21de40d5838301560f2c0c583f30bc2059c0028c3b09d601042ba8baf056610dc0ddc2e90525059e04a85d10efe1d7c26a80e327220ada0b0cadf0156302c0238c07046608b41e58005008230045ce82df045502ae0008047003208cc0558adf180e06ec60040ab800208b402380190dca0bd41c194d315f20d745784047846600141168001287e0a54055804714c62b3c5ce84ed177502ae0a784dd03160fcc2f082e90d1a20ac1af404783160fcc2f081e104f2011c14a84dd031608b40a780010bc205842168167105e453c16481c7007e00cc99f85b507d604c41b680ab0d76158c05b8a8f07fe2bc21b6c4390eaa145c2218af082cf10b40b3818b045a) (q (ReplayFast.packedGroup 6 0x18e41ea92f32636477c06f842b2a1a4abcad541d5a66e02b2087c0ad2696137c056858507361cfc1cd80ad0b0a1ba447c81d503e2310437c800303b2043a0eac6ed26ee23e41f880ad0b0a0e6c2ec92e70b3210dc087804f24f21c8a087c70711323c7c19f810e815b00ec1018a07015a489c3bf87a901260c5c1e6930b10aa081a056c07d16ed00ee0ea8a07000a080401d85cd240e03f43f1808303aa41f45bb831707ae10fc9798baf03e20e0417a80ac85c7005460d4201983607565cf803b8076075497e8c1c8077075497e800f03aa0f5c2e38b3b141200ec100825b2792241c9728bb084032de41009315176108060078b3b14120754a64878b0ebe031495f808305be038201dca09001e2cec0ea92bf0106171c16c803b16f20b8c5d880c5127e187201dc1d5186e4afc970803b04b633fc34a867f00de38fa0eacc1b03aa2ebc1f88207001e2ce41eb9487186a281c18b805f04022ddc03e824f151e19bc19294d703e20dfc17a813b1a4230fc6d280850dbe03f4189856328cd080618b83cb140e306c1f880970cfe153419294d7151e07c41bf82f5119a08043d141d59836003c59c9487186a281c0ea82e9069d07565038c1b001e2ce461a81d5069f242c5bb41d59836003c59c83d700fa2a3c50380c5062e0fa460d832503e204ec0ea87890f8e14221a4c48b06830e74719416b8d1a05aa19dc2ef004e0bc218fcb9f00310c4e5ec8c3b020a2a3a188c71f11121c8a152c0fd25c20a92180c56702061a7ca1c42f391f207c40b8945485ab15fc29542c9982a0d4c59542c793420cbc56942959226270a13bc4df1bcd09ce1978af501262dea078c0f100310976719892f1c3509261c28bc2846b168c2f64223870e2f3a0ffc1ff146629bc0848a9c83ff07fc1a08ad6815702ac3a2420395e22bcc99a8223145601cc1018ad1070e2bc42bf8aed054a04c43728e070e2e385a111c22315e1080e57882031456088e99b8af284072b84111908103e2080c5778af10df20f9c5798c73046a2aa2111c20315de2b8457882d915e631cc17382e915522b2497882bf134e088c39782358daa045c576420395e215e4101420fa67e4a74aca420395e64cd45784069a71e01a20f8c1f115b6300c97e8c0083e327ac60085c103e22e641018b61244e024c16e824b0ef20b1c3c2867f18062fec02994c91645080e0f88b9918022fc44f582031646532439b878717f6300c3b0868d0d2234fa101c51b180507c66018bf11802154c1738bc5261629d42e887790f0a07c45b0820317f6014c59180c3130602ec6c2920e8407300496d811717f907c6600866117e1076e21a904f0865075e0db82a52789006e00d808a81a3017c04540cb85fe0fbc469409f963a1cdc5f0409980be00145e782f529aa5454614802f01821be429687c50ec224442c4408b943a0264045851b13f90266a4389fd03ae266404583f301321bcc04f88f913ca273c0ed81f707224bcc03a83ab05ce0ddc1bc92bd00c63fec7f5409f811631cc04589cf03ae02644f886f9081e17841f389af1332170437983f3079a06ac4f2810105ea0e0c0fb853f0f721efc3de81e10f861f3c83c886102720d64124824b0382083c4ec8207024e097413082cf268603cc39686a907562854371876f02ea027c164409981160fcc4e781d704aa26644d7809913b2081c2a989e5293e27c41c182f507ce0f340fb853f0f724d0c43487c3075a1ccc3b6835a8133273c0eb83eb0496022c12a8999135e0f340d582db013227c4065873310da1eec2e088f913ca0404189872b12ad032e4d781ab0116273c1e681d7133202644f8839105b60fcc34d88f9011600bc0eb8999139e26bc4f281db020207dc0658a0f024e16fc09740cb8bc607e413b84dd105e034406594bb10a207c47a3803505f9026616d83eb04960fcc12a81b1070a084404c869b005e103c09f826328e6080c2568a150f8a02ec4f286ef0f4a1cf40fc83d3072e0bcc507867f0cb9075e0eb868113f9075e4d789cf079a022c0d589d913fa0fcc1cd840518e60eac4f287d3046902661f5858b0e65022e04c89fd135e022c50785bf0102075c16c82e9139e0274125867f058d075e4fe930b05a9026616a89fd073626f42eb83ed0116283c4d781ab13b2081c040854d0aa642a44f289cf04e64b6c04e8da10cfe0e9450a927b0ef21d842c186e301321c7c4f886f307020a520a3d4dd2156186a09bc89b09ba248a04cc3ad07560fc42eb83ed0f0a21a40eb80c3027202ec1bc945925c5022e16a89af011627f4103930a81170f442e089bd0bae0fb423881ab112a0a6404089fd26160e6c98682d9139e092c26e813713ca52ec0fb8f731ef225343e8830d09b227c404c808b101235ec2078147074104de040930b261a273c26e824b07360a641e885d707da06ac9bb83d311f20ecc1da89f128ea08447c3813701fa4f141a8959c826f144409b84691e3d0b564de89af13320b544fe830113ca0e5c18889d9040e1fa2188c397053223e44f88211070a04ec7c3935d1ec10c062eb85c1114a566c09c813b018227c41f7870311ed0b561f689bc85933f943958fe6856f2b7c1088ace85672f3c1e48ae6855720a45e3429f965e2f3c57394ff18510a5643687c50b1909562e98254852700bc060428f816a3b5c13cc32f024e2dfa131c7fd103a) (ReplayFast.packedGroup 6 0x34fc9e29227010607fc4428b5c835f017c0bc81af163a2f3c03982e129da38c40628206835f017c5e781af0ad20a4a0d7c29307e6024c913877f0ebe521c3be877300be14c446e8bc729da36449d480bb17c2134c2f181dd03f2453c0b291ea8347096c02f81b702f204040d18dff23a6376a0d1d36b050e3b0a0cdce7d273e39e20c1c223150d04766e782d2816f02dc00040d5851a0002014c41f0001006e4fe802907de006c1c4808b07b61012014c08b13fa003c4de89f10036521c2c989990276154c4ec839700ea0ba44e780290f621f140d1402993e2006c4fe94870aa6276404585931332003c4de813b072e01d417489cf023a36ec50a83850422098c060876504960f3c2dc83db080a0ee41da83b305b203541f381af0f4a07f433f8a0f0b9a42f4234808311e207d401487330d361242014c72f120a00a439c411d90de21c43e387b5034503562eb80d48037006c4fe40d584aa26f2056c0731c95006e04593510035016612088f10f4a1e72026cb11079e092c1eb830b26a22c9c41693e9137a013447887a31a264b72026c083217a085a023cf2505423baa01dcad703ee0f1c14c9347056e2b7c4b0894c803f081c14c807300fa0bb401d804703a643a400f95c11d7e137413c401f840e0a640e990e900e601f417686bd07ae007c037805b009a37e40e7404d80e6081c14c807d05da05b4060801f00de016c02b83d7257200ec02383e90d8a134c16c808319fe126407290730eb21d6c0cd81990f5e1f0c2ae86f30156016402640ab96c614b45ae40598f4a092c1e782af045e09aa01dc2070532074c874807300be022c01d8ffd26d10136103805900aa001c039807d040a011c0628f2a808f022c4b7801a8077490c84884e30d7a37e2000c047183600042bf80470156306a000c047183602ac2b18047000230642e9804d165600ec1018c170b7627d460d8c1d015a29fc0298c151a72361c3bc877d08e6205c40887fd077a104426f81f10dc62f2c76f832d016902b6023858518350006023804d165627d460d803b040600045b38579183a0b8c60a92270efe1ea43318ba101aa1802000c047183615e40268b2b0076080c60b85bb183a0b8c000932509be29fc2cc88ad277607c443e8bcb0dca08ca026c047009a30640238c1b0af202ae2f884df183901361f6803b0406011c60b804d0a0e29fa026c04713ea01343c394c901862e8405d8047183616143008c1c809b011c60b804d03e200ec10189f50b761d849d08b670076011c3b0883507b20e2c4fa8c1b040616149e28d3f01fa34e491d8c1d253a1a342709178809b139c2eb803b0406011c4fa81d318361be494581490a321e2434d87470a8210ec15d82c8808f02ac0268047015a00ec101811d03ae15fc0c18e2b1ac22f4a0c1c0ab13b904760ec804d0076174410140ab8156013401d82031a7e020c0c18d87140638ac9138c3316ea047461e41838076080c0268d3f010602b400c8a8b132235c45278a91023b151c174868d066d02ae47c804725a2011c2e183d30dde0e5c2bf87250e3e194438283030db60d0c6b0955a809b076402380ab0ef21e1401d8203009a106c08e8b1b07a2405c34b813906022f5208ec04d072e31cc29880ad11f24834179404d815601340c18bd718e604720c1c183008e15e4055877f0ebe00ec1018b1b25ce17c42e284d307f6146c4ee8b57052a4ea20c1c0470efe1ea46398765167600542a98b33162e26dc3318b0905d2137c193404d81561de43c281d3023a0134a3d81f0809b011c2bc83910e061c8c38f862b009a42042ff850b0caa4fb4173866a809b1c0c02387790f0a260c09c804d04b104760568bd707a60e5c979920f05e502ae3bc87850156060c08e820108363102100c0ad152104760238183015a00ec101820100322a3451f85c50bba1a5c2f6811d15150806100877d102202ac0238697030603042088c3c840302ac59d4183840207c402380ab0076080c3be8773015a09d400c810107060a8c59d90170272060a151c77d0076080c1c181010ee604ec0c142759ff2011a100c04701560c2c2bc83910e061c8c38f862b25a21a3a0ecc047015a0c7a055c1d9008e0c2c3be8811015a0a9405582010076080c2e0801915162a3427086e5028e139c63786750a1e158c20e9178840308040238391061602b401d8131054a0e1c79c40ab861602b401d8131008e0a941008409002a02ac05a80731bad09662ec83910af21c0c2ad82750fea16b41884201840207c402387790f0a0a8c08b8258854707c417a80ad0076080c15c951484b3011c6198053002a2cd49458c38840300ec10185c103e20bd4056847100320e0ca8a80ad08e200643bc87850076080c0ec947b166a146c12c840683b3045c023c0ad00762a3c6828bd904021de40ec87850f8607c4a3d88af008d080601d82031a0a2f6405685d1151d0766a438409140e34145ec8b770076080c049877d0f7a1dfc3d480ad151e04044af41d5aa1a545a023cc3f008e2ce2087c49b11e102b6056858526964c2c1cd810f0e3e0a8c392410f821e02b42c281d503b218ac335860525fe165c65341d9821e0e6c01d81d921524a8410080ab016a3b8c76c823d1da508065cf80ac83b302b45cf839b015a16148f781d5021e4c2c01d85db25ae17b465382ed274e16642cd859d0bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x641cd82a7096625cc5b141b981ca0ba40d68097016a06e426f832f03b106e626f9017223217c2072c2e9035a025c19780b51bb60ba407281b925664ac431c80730332109a072c0e505d206b404b832f016a377412382e721d1091e07282e9012e02d40dc91f709be3de20dcc0e505d206b404b832f016a0344769924d1bb505a69a5807281cb0ba40d68097065e02d407281b902d1085e03981d9864e379a0dcd33701c905a6039832704ed0396174805f105a025c10380c5035a0cbc16c816901c1025e97e820705ce039400c8089018235ec0d692fd040e080407280190372022406082e905ce0e6c455809716ba4fe45b14097840e031416c809681cb4bf4100820705ce0b640bc80e5018a07640fcc00f01c203a404184d3209251c402881332aa507661038169a96e1d62072c17925fa0804103800f036e0ba416c822d26a2085c0b4822b105a2c9c1e3821100b1025e04b86630f561d2c19380e48373003c0db82e9009a08aa0d6c1f903b209cc00c81f905d20b645bf896b04960fac0dc800f167e06b406294c904021e1c3c58be10f4a54cc3af87a10f6a0e1c0fb83c704da0bdc17c80e1042a091c120914b0c2e023c0438213051d06e65bf827915f20f3404f810103ee23cc0dc427383f20ba4139805f16fe2f8412581f7078e0cdc13c8af911e206ac3d192dd180e53040878b3e866f2f841748b7f05ce0f5c04493e901820edc603883d11d109ce0ec81f985ce081c0fc92fd159507e60db81f883b34bf426f915d266a170c1a1834d07d60ba405a8579066e03040498273080e141c0ec8c7316150d0e26f8343069b4d2c00c4343a5fa0ba405a833725fa4cd42b1915d0b860fac26f82e905ce0b641a1901702720d343d98773030a31cc47e434d9b6e02ec80b915d0b864bf457a82e9057e4cd426f82d92296247c34d88c900e24ed447c916701822b4c23186c6868705e415f83eb15560314a64878b0f6a452c48f869b1192476c47c84fd026623f46ff41f9840e07e499b801883f30ba417381f9016a0cde0bc83c08663112c05b42598d4a0962190c20306410cb61e98395082d0b0e32c9586851f1a74201423598be4b348ab4199873603aa0a4c3310a0503ae075801d033a176c6b092d511b103ae0a480eb032606748b9870f006203020a4c0eb003a06740a0805b08960df42ed86050bf217b42e183991061050611a8fc51f960b247de40eb833200740ce8393032605048d0805b11620e642ec814901d655440378033051e166c3fa870f0be212e425b910305de0bc4127939901be19d457483fb028e30aa147d3090039076e01c81da846b08d418880011f7108d67e182d31f75052600e819d266905062ec85590b3217b2097c5c3058504a62cd8234821340bc81a82c92075041e8168311205103ae00e8429025103260e6828f13a502f65d282df13f1026600d8ae7184602540a78161064e2dbc3bf875f01d6038c03580bb07ea521c3558156803b0e4c00d832d073602645b7801d268e2ea4175839903da49344a4401d80be0e6c04c8b6f066e0cb40c9819d06fe03345e781ed249a053c6118ae7012625440bc85c1025e041c0848c2902822cbca0e8f7b1eba02f400e8149103e15b204cc0c901320b94002409987320e6c036841915ce14845d49347065a06641bf8bcf05ea346ca8a8c2901322cbc26584790181026604c8ba881930cdc1cd80c90a424d9a064c33707360cb40c9819900be03345e78ae71e6e3d7c0848c2901922cbc0a480c1067f0104002433787360cb40c9837f00d60574a43806d08322b9c02f8bcf05ea545461480c9165e34840a9432d87362fda000c45d00010c9e26a80008633116c00043178ad20002189c56500010c4622b800085e7115400042e388a60002169c45100010b262278000858f113400042b9887a0002158c45f000105662fc8158854b0f244a942a389ba17d2065c3890195050e1f28142853b177c1e14295a52a13ea147c2df13fd0a36359922e81130a6404442878aa20c6213ac62d2211098e1f1829c84b70f3c320425987c225c212ac62d117d09361a58698846711640004231aad64f62101c56b0001080602f801a806300c440541fd8afe179c2f29290823f003c66c935102e1013e2ec804e81cf07f40bc80e7018a4bf408f41fd81820f5c0fe820126861be42eb8413049908060fe80c10df2175c1f286d50826348c5c841fd81820d342e392bf072e4bec9a28535125a493caba870925fd039e06093a50f120c7c3e388af0f161d7c2e3915b063e4bf495f808309a6047c12680e725f507e6118832f169d07c605b84c50d9d076614a82c6839b0b7c5d541af8352223c00c417d82fa06bc70d40f1834203c20bec1cd1cfe05f470341d79d4a38340be8e248337066c00041cf91020002067c4c30562144c06741af82f605fc707412d80b6564204fc05f013e04b400283ed07ce0fac58e8bc71726081c20690ca813f0014096805f035e2d7417481cf1726027c58e8179005e2fac0eb87790f86102403a88e1178d075e1e8805f036e34fc9e2849d010607fca738be0839f00140e7805f013e521458e41cf80be2d740d7c1af0001027e096805f036e05e4002809f1726081c98a8b5d244e1de43c28d5301862fac05d8d8505c20a3a04fc5d703a6017c0db809f282a119c26e87870ec2) (ReplayFast.packedGroup 6 0x8040ae806b05b2034412783f50c464b2c6e783ab00de0dd41bc8033006e197c14880ef0009034614f8bf6817f176c05f91eb239902fe2ed914f22da444a031d1cf00c502b605f9337015902fe9bc90c1039902b616c930b21824252055c2e116e1028e0a080430ea5027637c8bf6811f386c29c8e3681133a8c75c82c91d29021e96c90b31b2d01c6043807119c6194c3878e6b1cee08cc7338089093e18a411c867518da023c04e94870d661cbc739409da2c60af42ec83612aa9023e1b78d0f081d022629885372b0e3872038ce69010e0b24733807118ba010c1b386bf0e2a0cf4a4340879ce21c543958e7480e339ac1718e6880c7019c1bd406197f204ec5984059862e24ca026c57f2661008e011801b173e008c00d84df25fa0ba417380b5009a1b0435d806100e60064031805913aa26a41f581171416080c0438eb70af2103c28389b90046006c26f82e925fa02d402686c100c2018c02c80730032045c50582030d76021c75b85791b6e0dbc03840878e261f7a02cc07300b2021c744847f1d1d021e23e84811d51016603980591bce11ec6f24063809a008c00d811721e5018635d80230036137c8ae85f100e2476c2bd836e80b301cc6f6404d8046006c26f804d0d8e0ba4487915d0be201c48ed80610af2112a026c2e705d2008c00d92fd0d6e016405a84df00c627244d483eb0112023c08b934b009a282c00c82030206027420e88530842021c1348e00813b006c9a58019039e02dc2bc84c5081e36dc28389b8811f0ba4011801b25fa137c031808913521a9c05a81172696282c00c820302063ac470885790842461c198408982d2006a031c0230036137c0b482e90046006c97e80630d6e02d426f80891d763a9c23f8dea81130ba4011801b25fa0afc05a84df022e4d2c02689cb0032080c0148103010e11fc70684211d11021e6f48de5250e375a031c6b70cfe018c043804d8d6e1a6c011801b09be045c02682b105e60c647598e8f1d3a15e42b940878cfe3aea031c0230036137c0b44059816a006c26f89c1133e275433f809d1e1a3c2418c8f011bda045c46c404d8046006c9a580731d561adc754404786965614390403b90a6484c34987c08047007c8238096803f0ba416c820700460c2c05180ad0076092c00f8da92982087c5b180ab070208443e487a10481007e103803b049602b405180230616025c174804d1622031400f8f1305d20afc58882e7298e030c3c3876107364f14a6e80fd170a042c2c190e90d061b040958723034a1e64672401f85d20b9c04b8023015a007c051403b815a028c011809705d20b9c01d94c1003e0ba404b80230616028c01d94c1009a0e3c1f780ad0796081c16c8f73008e0afc58880c525e60eac1b29261061e1de49e240478046028c01d94c1015a0f2c10382d901a2237c55780c507d20f2c08783650186023c04382f905ee1e1c3c587a50f6a07ec13682af0cf20a6a01dc0ad0146008c185809705d20b9c023801f0076013626e94ba80770ba41038023014602b41e5830b05ce0e6c02c804d046a034401d4059a68e437c031819f026a069a026c8e716c5007e103808901820c2c2e69207021a1d040ad83d712ce0134471857d018a43a400f805b1e523de41718f26808f0b9c00784b3008e06ac15b8d18808f028c6d480230796081c174804716c6087c1f182f526ae14b2023c00f015a008c1e5820705ce0b6402382b715be0e0496e879b0481011e007820707d60ba404b802306160f2c10382d9015a024c13587a325ba1eac83c92d9181605d42e081c112721e9c3cf87af01460c343e7821505f20c5412d867d0cf217dc02c821301fe02fc1cd80471c9502b60518023040e0ba417380ad0736530425993f9105102b60fa8023040e0ba417380ad07de0ff44148235268e4fe2056c2e90046222c0fb80a30796081c04b94c90f0e1d8442e937b057e170469f81bd29ba020c18e82191709028e04b80a30b9a481c10380a3001e02b452380c500460ba452b81f704960f5c18580970b9a259c173807318d237dc09984670d5a050c9a88a7a815b0ba405183d700460c2c04b85cd12ce035c02880e5080a0fbc05683831c65039607e83d7061617344b3812c81af0394360807301fa0ba405183d700460c2c04b85cd12ce003c103812d01ae02b41f183831c96222c062850c815b0c2c15583870159035e344868301ae147c09540e580e603f417480a307ae008c18580970b9a259c096838701c904b6007830b040e0dfc1c8804d07d2031496f813b055638b2072ce830e563a1490089188147028c011830b03ee0ba41048a568147008c185809705d2028ca5d896881a3024c4789403244d028e011830b012e0ba436180731c5a05d495092c103fe129470940238402008c10382e705b229bc04f822b15ae0314a64878b0ebe07e2011c0d1040e02240608097274642f40518151243a043401184dd0bbe11248a7805511c5034610382e901a22b5c5ae922704961de43c287af29922c741f985e32982421c1dd8bc6812f0b9c1748097016a06b419780e50372081c12381d9064e0fcc2de867f0cc61e8c3d588170fb21224205858f0b2209cc78486c1121e3c1c00082d3042e379c782812d1e0509ce36186c51e1a178c017800105a607846b780c0848f31cc072422b813e08aa0ecc20916ba)) (q (ReplayFast.packedGroup 6 0x49ca7b40ab81562a1a06dcadf02762aba068c09f15ad00ee00c831f154200ec1ea94870d1a008c26e8ab10d9a298c34d83250e9a29ec07d8a6e80770c7ca43803b063e006c00c801f09ba036c0688a470bc6189424a892081a3006c00f8a5703a6527c9f0817105c23d7a01dc31f0036295c5508a9d0076003c1eb8a470212007c19293e111d60fb42738313293500ee18f801b000a2a842e98a9d0b0e0c4c01d8a630aa604c40ff8f3e8077006c002801f153a28cc2dd82dd01a2291c1f9803b0a5e07fc7a84109863e521a083cc69112231c206dc56f1965022e007808a81af1714211408b800a022a068c4bb274102f6084810705a6000481940b39e7a075476f40b1a6b24a8492694a6815b2dbc0a78c228057017c01540ab97ee0e0c5e7407b85c208b203cc2df1631018600781d3159e0b74116403d80360b7c5da403b87e6003c2978130802b430484a8017169a091406b80ad007607342ee82df002a2e8c04a8e2b0efe1d7c01e80c100c2045c05e406187a20fdc180813900f2079201ecd6701760c9c0714015a12a073401e8015018100f65a69095002e091406b82df07a202b401d85dd07ee00f40f2807900c202f203cc3d10ace1114106837f27862e3a030d0950bba2d340e6853105b21a340d884c8807b2d340e6868d212a1384056803b002e04e40b2815f060202f4422846b044e01e43ca403b85be297200bc0d1007638cc00b83270155005e03d803d00c2005c00c803b183e2b8c1e88320815703440558e3880f700f41ce807b01a202ac058801700320b6427285c71cae38e413e85eb064e09940e88e1a80c300f403080d1007a00ec1a0857f01a202ac058803d002e006401d82d90dde02cc6f18e7f27560c5c1d380c0816715fc2e180ab002e541405985eb018102ce01e80170032034405940ab807a005c00c80d100f6043c1ce80db0afe02ac0a140b3862e0b6472e8441234246043878058815715fca8286ef0b860b6423a84eb074e21e4059825506664b1412884df0155036e095801701a20b6406d80ab052a04d4016412b80f6137c615411b8e4a522c12a887a821f00ec0688e3281b7137c03dc03d00c300ec0688060802f00ec068803d002e01861008340802f136c00b80ab039a093c2e282d91ada034401e85eb02e22a240308e1a802f034416c84e10162005c26280150d69005e16c80d1002e2d3427080b101b601ec01d810f1bc6127c0f886b30575043e06880b10c0a4f2c16c803d073a0c0c374810f016e214c20a410f8e321c3c15e86e080f70b6400b8ab11699005e068803b007a0d0416c84e120861a6c0b5864f01a202c401e8015122a030400b810f18c601ea087c01501820c5c06884e1016200ec087811b027e0b7c5cb411b9c3e1c64713407b8596096200bca7305be297400b8519147900ee01e82d900f60374095803b14e60b7c1708a8914ba29342708015002e410c0608929147900ee095803d01ba01ec1bf812d0afe15e401d814a81b7248408d80da807713842e282d90bb6119c151814502a22d3401d86ab28864f9caba84ce82a30f64346820e829700f403d812d0af2030406882d9015607341278d6d02e223d470d412d825601ec2e28385264a2fe2095c03d01ba01ec1bf80d1025a04ac377814b0fca0d1c12a87248297006443d814381820c5c71d412b825a00f400c81bf01ba0dfc068956d025504d60148e34825b00f403d80dd06fe15fcab68019037e0c9c068838517f221dc26f8e88825704741c28bf4823b080c08e410f802a014c67240dd84be454412440db83e21b3c29380da81a300f4039407b809252b201ec10f05b200f4024937901a201ec06e84df015607340778141049e22cc4508d6505a20b3c9a087fe81bb012426f80d100924de401e807b05b2073406e80ef028104760148e8a81df12e407740dd8156034416c88a10cd6194c05f409d800238d203dc2d909b6137c03d80ab039a18cc127866f075222348d993ce80f70b6469e84df0fca0a44055403d80924de421480d100f60374892803f021e137c25c803d1946050201ec0ad26f201ec087804908520374a2d82d9016a12f425c9125007e00f404e8cc129c20392087c04901a217c206ec04901a2358204ec033285501ee0249379085201ec019806f19f6016c1b8407b80924de421480d1015a0b646fa807b01560734058809d01de02fe0878e3a81630b64aae407b81ba0b6426f8c7f1902372c03d8e89118e26d40628117017a00a45d1407b99f600fc94a80b1017e01ec054410f9c6e0b2471a40efa34212dc168409d849e125c3378cfb075249ca04cc2e1057d01269bc90950402033457380ad165e01241c980d105b2521c0ac83ed02ba027433480ef0ef21e1408780c30d5622f404c410f87ea4bac93e80bb02720472077c201179e53740b08c291846052c343409da3de03bca884049840202b402480c1165e2f3c5fb809d265501260568201019a0b645978ae7179e0cfc61494dd0ef21e1406180bb000a1aac02440d181a20e6c06882d900e904360b680c0821741141ea83b50745040e74a82c71d4503fe75082c71d59039671a8e3d05a638da06bc2df158d03462c280d701a2160c721820118521b945e740d78ac61b8c2c28201019a15f42c180c115ce30a46378bce81a316142c1819d032a02b410080cd126e) (q (ReplayFast.packedGroup 6 0x316a042c3910afe1a5c37783b10162128c0a787011b9a19aa015c02b13be27dc1cb80a1010100ae0158085003100ae04389b907da175c4fb8093081e04f445289a907ae00aa049c0871372020402485d707da006c2ec857919b217a44d488c3114a045c4f6408793ee021c4f681090101021e1f3809313be021400c838305ea27dc00789a90202006c2e083d10356177496b8a0b1b2e021c07987b901021f3c28d82611391024e63989f6810b27dc9858023010101ae35f810a809301ac02480852615012626f801b00d6012426e8201019a01842698c2302c20254a4b4085810a0b9426e84df0036025c035804909a6080406680611846006c35080c51751021626e84df0036025c035801b040202b2035c4df0036137403580850126025c175409389be006c03580852956520a042c07300d6137c00d84dd003208040498ba91726175c00f83d5070e0c945ce813b118609bc6d2808500c2030407e81050ac620f45dd8839020e1ab2049c4df0036134c2eb853a80d7137c00d84dd003201ac04f820101a201840398dff03aa376c04a88d5180e0424611406b887e137c100802500d602ac02080c117ee09bc5e7406b89be00942e5820104ae01a6039895903da38b2008c01100dd0146034893c805f00bc01d400d821e009c154800d00d601845b78a870036024c0d1400d80360144365806b290e2a1c5e780a5184616f4006885700c2027c05d90d3012a1dfc3af80a709a6038a053c327016501ae0358051029a521a035c06b00a20804424810d0566018400d8393014e024c5b740a7818e01240aa83f70b8234fc3bc87af17522dbc121878080d71d24028d4870036009400f949e804b009400d820100d60144537802701a101ae028806b004a009c6148061276a0304306820c80d701440128c2917ee2a1c32d829280a308045e782010036033402880611852062c5fb4051840230a45e780510402006c06680611af6029c0604051a7ee0096100801b01a603040128b2f18522f3c03094dd0ef21e14a6480c3028e2ea405d86750bbe1aac4108c2325b62dbc17281570d920ea4232402598522f3c00d80cd150e041403686e5004a41cc7a181cb07ba0a240f68f34804b2f3c61486e50796006c0668a87020a2cbc0c1802517ee51ec17a952e804b01ac5d4801b019a54ac5e78c290dca014472192991c5a07b41ee82e5049e0094a65406b803603345e78c290dca0f2c5438105165e0fb414c80c5299204cc3c3878b0f761ed40c18f2105323c64191870b074a000c397806b0569034e069816d179e30a45978a8708361e1c407841081a701845e78c29014f0c4c10640a1804601d2038c06701b500ae00d800f1372336497980e713d9009e0158201004d01a653781f714ad015672a8f711c9208bc732871900e239b2013c02720fa057c015cb9f004f003c013802b00d2171c069402b804e003c015801a804f009c10080270c12006405080a700aa003c06e8017073e38ca06ec0551c61029e013860909ca028402a83db2576029c0b28cd91b35029e13e833506560ce409281131b760f6c95d85dd06521d5c83f822909be328c072806503e5028606e84df09c9009e00c80e9004e029c05040dd801e0cea053c0550bba003c00a8083014e0fdc245824506d242940f083ab03861da401f80bb0272158c070875d0ee606241bf816a814f0e7406e8e328143003c00c822301420e740398e3281430064007822301d2028471988b5275a20ca050c0e902d2003c05380a12af1029e00780a72af105a6074802707ee05a400780151c6105a645a803323c60772050c0a10b3d009e0b480e9001e006c01380a725fa06120b5d3b50b8e21fc007937109ca039493a8e30804f006c02a85c702d203a400c800f06d20e740138cff02ca44cc39a81e3038a44e483940278036003c013839f046a0a047cc4169801e006c02a816907ba091406e834882d3003c0b440e9801e05ac83d816901d205ac83d800f030a05d40bf418585e208920bfc17f09be3e7a0bfd07b001e55e2074c16b20e241ec0b285dd0b8e331405d813901fa006400780150ed2158c0c287750ebe03a40bac4d309c905ae007815f00da0b5a0afc00f2af2003c860815e82d343045a641658b8e177413f405580aa015c7ff883320e101562ee920903c201541d4942482bf2dbc5d482db179e07b47b88959254249342e58e750dca30a204fc09f00c1057618882c91c623e8c8fd8f9a82b33b44785817f1df10546193802c829f15fc392414b87524bb20a2ce35063238f20a1ce1105e6382a09fc719126104de003844a825b0fd40339371228503fe07f8e92825710c431b955511b25012093ce3b062238da04ece3d013a38ea08bc1390b2e16642bc91d481f71c0c41140db98ea46c42ff40b1871a1bbca92409f8202027a030cae700c2006a045c29d026d0186030931500c20a64103805f01150266847871c81170afc56b809903ee01f60588f7080c301f4557808b00fa2abc28d802300fa2abc567810f15be017c56b82f5057e018406d8a33070603ec01784dd160604fc37c950f095a362434d8d770e1e1b3a06dc023261501f60878adf159e017c56b82f5290e008c1e580db00fa24ec15f40db959e03140e98adf00be2b5c17a8a3301b60e0c1318f5f28c63c5a087d4870213008ca4f40fb8046) (ReplayFast.packedGroup 6 0x43640b2416b812a131a0b4c2f1058a0bba096c81322d215cc42780d30a8a016401284c281ef446405280b70a9646c48b4806719ea151407b8025022503de05b854b058646c407b806719ea0194ac38e39025a014404986cf0d8e008c487827b05060a1417e90b1078a0fdc0c88d73073903de05b854b2b0e17e403380f7032e0d2c6558252825b322418c8c7881ef02dc0b5816901ee152c161812d280e476c00e416b816e152c028887482d302dc2a5805102e100360068e2082cf39f473d82f31d0105961a5808300d902ee12a81ae814f018403280a702c205e405d416380b201ec99f40f180f612bc8d880a90e7603c20b0c095095e0542020c041022600fc86e85fd0bf212ac27a40a780c202ac8b484af00f6054400c80a70a89050e0a18e0c8207040c757415f809247ea0abc08b00b24a520aac54502a1054e74f8e9105923ad20a8c5b3005e01aa080cfad1f620c647d440f99c4a388418c8e28817703e405d40e78696440205dc4b9096a2162057c03500e5021602880728023004404240a3811602ea037c08700de0bc42fc864f02020254035808b086201bc44680870242134409c80bf033210bc9a0873f24160f64347408780de193c2fc86050736048409c873f010e025408084d101ce328c21780a2810f01bc1cd873f0c9e17e4302839b03524a640d38121012a040426880e71946099404340a3a682021e19680df26ed01be362807880af06d414b4037813e012201ac09f006e00d403c4037813e02b402b805b2b121664035403582a2066404f817900de00d401b80871eaa3d4c7ab815300023d62043c531010e3ea40578fae810f3ec40a98faa806f027c0cc806f010e00dc05191a11132054e3298027029a19aa051c0371eee021c05188b3045e3e2a051c199013e028a0a8c0ad013e05440b191fc82a34a748ff8f7702a247fc0cc8faa82a309d48ff823d1f89053e357814d0a09004600882b1029d004600882e304664152008c15120b10026004801082a30b24834414f810a0c440009050829b18ac17d871e829730ac014802c810b021482b905305e6416a042c08520ce0b4c8364085858e0c648354005810a00120a3c4270009013602680048277076c0024139a6060012099c2d5000904be09780048237046c00240d781ae0012094ccd90009047e08f8004824b07f4002412182520012027c04f0009045e0dd8004815302a4002411382ce0012088c1df0009043e654800482171a5c002409b81360012084d309000902460488004820f1ae40024105884a0012080c2bb000903ce1b8800480a7014c00240eb99c20012074ccb90009039e653800481c72e7c00240e190f6001206ed2e10009036e9a5800481a735fc00240d19b3a0012066d2d10009031e96b8004818b4bfc00240c38be6001205dd0f7000902ce89380048163435400240ad8bb20012055c5e50009029e2c08004814b15fc002409f8af6001204bc579000902562ed80048117170c00240838bba001203dc4db000901e62f8800480db17bc002406b8bda0012034c5e9000901862f3800480bf171c00240598b8a0012028c585000901266b08004808334f4002403d800a16742d285ed005f00142c2807318c9009e26f8004804b181c002401f8aaa035200ac851002900768ad80048037191c00240158aba0164060400f98d2099c6444005800a006a006c2c71c450016002800d001e146c00a800f218252aa00ac005001a007c9858014801f0014006801f2616017c0078005001a007c017809f003a0f549a1802500f207aa012c05f001e00bc002800d003e027c0f58005001a007400f83d500be012448a9343012a020c01e401d801e017c017801505c2082200ac00f005e027c02f8005001a007c0f5400f800a003400f930b00e60054002800d087e007c007949f005e38c400e8079295604ec83e8083180d0076aae94631c350056002800d087e007c007949f002a20f402f81b700f601ac0f34015800a003400f800f293e4f840b880731c350036002802500a200bc2c18041165e003402f94d5002a00740758069126a07b47b9401d803a03f4002802500a200bc2c18041165e00340d090c10a424d74717401d80a200bc0208b2f001a2fdc02f8bcf05ea5354002802700c2170400a8025054a07b4034801d1bfe0444090818f03e501a67cc8e3305ca4d1c2908f8680a30104597800d00be53540138179013e0e74145404180da017c5e78041005e01443c3876101161744611806120fa01a2045c041000a0124041c073064e38e2028c041005e001401294c90836054c5d4404180be001401280cd00c201446118e2b0e6e1de45d487850082020a028c05f019a018400280510ef21e1406194c901762ea4355942d0107260c09c80c30176017c00280250b060124060928b17ee0e4c0a681a7126a07b441d4051800a01240368d3f244e020c8e28b6e805f0144523802f150d014600c8005150e007c01d8049293e29ec0288a63124e022c53785fd07960bd404a893b14ad0256002801f0d1a4114415820b02950146002801f00320c6c2a98a572976014203ec07d012a025c011831f0182003c0399351023e0c5c0b98e2704e20e1468f87111c3d025e66c807c812b4c0c03ec023290d01eea438049105a01ec03e409382a20202043c345033233542be844926fe)))) (q (q (ReplayFast.packedGroup 6 0x1ec07885728077007c01d404580060502000c01f003a0bbc06480008073461c8ce40378016009c016403387a60e5c1f782ff0e06246c07d82311189006e0018011812a041a003c00324ae0114429863b25260e6491983d90186048c0758d4d09de4ccc02381a48003000400e8011000e00cc0588092802300e4003c19900a2000c92d4001800201ec0cc801b00a2000c00380528003066400d8051000600dc00090372072014c1888039086a40c42fc82cc8003000402880030021000600d8003017a12dc25c80370006006c05e82cd0c7e019c1be80c100a205e4018819300ba012c44e804d0002015a025d02f207e3cb48209009204640f41aa81e900960ab410d80590f2d017600e888c80b3187c33686f50c99015e8178237200900de00d8051000600d409d843b0179006e0018057018200dc00d803480af000c0af80031f423e6c298917305923e72029d037205640e480f84c11e9d01460c68030809b407481185711e99011e0328003003a05dc0598091018644fc0e391da808702540634031801601ec0218031012a000c06388d902820df40cc872280630074001804322e6030480d80308087027c01a81090876147200fc00301b6007c0248046803f4c2c0218199003e45cc0a6808724a5011e021801f0332011c0a0837d0e45011e04a8043018e2362021c04900860e6c39181470352069c69391b101a9010e021801d07364c2c0a6806f0cd5010e329801f2b0e250200fc01d013e007c1cd814d24f2007c0848599003a027c3579248803f007c01b80cd0332051c44b80350876027c0a0401f8736027c0d381a9006e010c391873b003d010e04f81a702b600f4056808b09d6015c4514041824e38f201fc08d1d8500be02c806a804b1dec4d24021822a37a200ec0270015006e0ae8fa0802714dc7114011835200e492d400d813e073c008843b0069002e0018078800f000c07180a311b1000e0058003000e1c648be80208007029404b8007001a45f4030807b004e000c961888d0896004c631801a8007025c003800d22fa38fc38b8711096e12e40338719000638bc71e8e431c8237d40f4864b0c2e1b4c33682ad0d09006e27a8160801b0144039800d000e1c440018097011e0302006c0070e32025c02880a5010a039400680610156371c0b890dd086606c42fe848f02a9003605280070e320214072929d06d64c42003c0e30016001c04b8051014a006400d802500820074030800d0042473c02d8063234604040bd8f3b00060d5c43b4021828a38e200ec02f004a010400d8051000e025c00e804318c6008401f40438032030403184b923f223d201fc01d004a006c028801904ba318c01f40258036014402991670049010600d8097008245cc70d400d812e006c033870d06f621448b980510032001c052805f00c2461c719800d1a11008600d809722e6014400c825d095e009c01040418036014400c800b010a03e412e8d01007f00bc03080ab012e02942578161024a03d49b2809880432104092401b8016006c04280071c6a009c052814a80370144039801b001602dc04d828d02d5006e00580b70e264fd407f400d837e0c9c1cf400b814a038c0954007812e0144052803b008e314c03a8023001a006c010929d0ae6013406e800b0e3a0d1c01f823b011a453400393310086337c020400b8ae601648bd908d0c6e47ac0058cbb01a6033c08c95588043006c04280470042010c07c404d8036025c02880a5253a460c900806c8037003403a8023010a011c0108051012e00ec052836f10a2013400d9186809b0374684805d0125010e03a8023008e314c0288097007603040b9803f812e0034033807500460214023802100a200ec05283ef26a201c41bd83751f6a04c41df83051a124d940898092801b01d40118085008e314c0108051012e00ec052803f016e1c3408180c1008600340b993510ce500360068e248087066c684804d001900fe03a8023010a011c6298051012e00ec052929d007e1c348d3813f01ba03040468dfd02e60fbc45c403f814a4a7404280470042014404b803b007e010c90090dd00db1c740369351125901b6098911707a651b202ec0072ad2041406981632b0a42a4183404d8a7205ec705404780a201cc028811f0042025c052809b014205b402c806d010605c497983d5008e02c40b284a88043028403a80a707aa0bb4860809700fa01440b8834b014e0ebc1d483ab023e029403f813100e60184055803b00420ddc386828702a2017424781108043029c1ea807d00fe025c028834b040a028403a82ed023e011c0b880c1014a04c4039805300760dcc947821d1ff605bc076804d0e2655a42d38e3f011a3cd46f88e431c2a382c6eb8e191c121b4c322866d057201dc010404d80fa025c02880a500e6014c02680e4814f01f404b8051080a4bcc1f9817080ff025c0288c7311f205c203ec05100e601d403e8051012e00ec12e80a50262030447c8c53014205cc70d405d84ba0394029c02f18ee029a026c34b02e20dcc846871c807f050c0b38d0902f638a41798e22804b025c01280a5025a0b0c07b804d252a055c04a80f300ba00fa026c0a500a203dc095807f0136016402984a90696013203fc0f72386038c0b6403f807e124c86e87910bfa01fa0b6c0931c7104b605280f7025a026c0b54165809a) (ReplayFast.packedGroup 5 0x3600180c5000a000c02491b1000e022c005800d005d007601b867f004d002e00e800a805f0074544402d803a1a52015c01d1855009e00e8b70804b022c08d4023803a328a010c0031b99007e001814c802f007480d4015803a19aa006c0030019004e0018722801f0364012802a800b001c04a80c7012a004c0028003020e007c007801d002e00e4098918718e643340a7901b0029005e0018013111e007c039400f803e038c039812b001d004e04a8003003e00ba002c003000a1c0c391814d0e3e0074019866b0ca603a4347400580060124002801d0025001604a8017000a00ec0018107003e02d467d90a9019620cc0ea817c8027547c04a8017000a00ec0018107004203f406086950026056404081870392106c3c38761044200da010c095002e001401d8003020e030434a8013047e072409e8ecf1d8206047664017812a00ec1f78003020e007c0d8921f002e042c6398121080a007401e81b3022e0f54150803f00270204197802c800b007c07380030076223c04a801f0696000c083824d017242040118004801b00c40d340078006004c003800d0081005e00180d6800f001c00b80730026003e001809c800f001c0078003012a01ec2b9808b00d5005e0038199021a003c009800300f6005c67d844b0bf220dc04e4017801e001c0cc83990726004c001809d00f6495c25b801f0972009c033801701de0bc40b480df18ba223409b4017803e0bbc0648e48801f000c0248003002600340e780070ae60254087400d833201ca005c037023a30aa003c00b000e0e440948397003e10ec05780130006012425c8019243e003400780cd03dd003e00188db0a9e459497c812f08010036001843b015e004c04e4007800e10ec05780ad0026000c0248019001a073c034810f006e43640ab84010e7638fc46d81d708fe0082006c0070026000c21d80af00920064257809d18c6003404580a906c6003cad9871a801b009c001840118561c6c1018c85008d001e00980030092005c00e80931b1a468421d80af001a001c16040178006012400980ad002e1f9402580c70801012e6c691a1087602bc001871b18ce003c0784017800610ec057809c80271c3c0018017009e012c00e800300921c3c0cc801707260304026862d21e610d433580d111de24cc1848533002501360258003033202fc00bc04b0006012400e8ca3006e066404983930272194c6e2866b0c5e0134428836f19f6468404a801f003a020400b80552a8e0bc417784af096e037c1279398809b012c00e8dc50006012400f8715006e066407081351855012e38a8073003a000c0248ca3280900be0178018808f)) (q (ReplayFast.packedGroup 3 0x74780400180060124003800d0026007c000955f017500060008007001a004c00f8003002a194c32781530e5e0222000c00d000e004c00f8003000201cc00a865300dd00060068009000e004c00f8073002a135c0004009800e004c00180490046000c02480070026007c1d480150ca601cc0048139000253f403790a0801b006c00680030092005c0038027004a1c1c0a080210876016c01a919d1e660062012c005000e000c012802b005e00e40a4402f80a20522013c005002e000c1be8073008a01443838133029200aa010d1b10281005e003812b0042557a006c00300920034021812a801b000c006801701a9) (q (ReplayFast.packedGroup 1 0x140018049000e0064095915900150026002802b000601240038019040604ac77e8029006d001e0028003009204ac09c800f016a00dc016802b0052) (ReplayFast.packedGroup 0 0x430002000c0248005000e0024008800e800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33721 : (runProg 6 (evenMask 217) (s33721,get4 s33721 0) p33721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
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
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h16 h20 h62 h63 h64 h72 h80 h84 h100 h103 h124 h126 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have good : Claims4 f s33721 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,Z7558,(R u1 Z6 1)⟩,⟨Z927,(R (R Z4859 u72 72) u100 100),Z927,Z927⟩,⟨(R Z1653 u80 80),(R (R Z5667 u48 48) u100 100),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2510 113),(R Z6750 u4 4),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,(R Z3994 u72 72),Z244,Z244⟩,⟨Z1133,(R Z5003 u32 32),Z1133,Z1133⟩,⟨Z1943,(R Z6000 u4 4),Z1943,Z1943⟩,⟨(R Z2757 u56 56),(R Z6833 u4 4),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z471,(R Z4235 u48 48),Z471,Z471⟩,⟨(R u93 Z1286 93),(R Z5174 u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,(R (R Z6234 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 Z3034 124),Z6996,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z581,(R (R Z4695 u48 48) u56 56),Z581,Z581⟩,⟨(R u20 Z1415 20),(R Z5477 u56 56),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2281,Z6472,Z2281,Z2281⟩,⟨Z3456,(R (R Z7408 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,Z7636,(R u65 Z32 65)⟩,⟨Z981,Z4906,Z981,Z981⟩,⟨Z1733,(R Z5719 u32 32),Z1733,Z1733⟩,⟨(R u49 Z2529 49),(R Z6769 u4 4),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z281,(R (R Z4036 u56 56) u72 72),Z281,Z281⟩,⟨Z1154,(R Z5042 u48 48),Z1154,Z1154⟩,⟨Z1970,Z6046,Z1970,Z1970⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6853 u4 4),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z500,(R Z4403 u48 48),Z500,Z500⟩,⟨Z1329,(R Z5247 u32 32),Z1329,Z1329⟩,⟨Z2180,(R (R Z6304 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u124 Z3102 124),(R (R Z7079 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4755 u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z5532 u32 32) u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6542,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3512,(R (R Z7427 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,Z7676,(R u65 Z69 65)⟩,⟨(R u20 (R Z1010 u4 4) 20),Z4928,(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨(R Z1788 u39 39),(R (R Z5775 u56 56) u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),(R (R (R Z6789 u4 4) u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z305,Z4130,Z305,Z305⟩,⟨Z1182,Z5096,Z1182,Z1182⟩,⟨(R u103 Z2016 103),Z6090,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2879,Z6901,Z2879,Z2879⟩⟩,⟨⟨Z524,(R (R Z4515 u32 32) u100 100),Z524,Z524⟩,⟨Z1354,(R Z5281 u56 56),Z1354,Z1354⟩,⟨Z2215,(R (R Z6342 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3325,(R (R Z7198 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z696,(R Z4799 u72 72),Z696,Z696⟩,⟨(R u93 Z1496 93),(R (R Z5577 u48 48) u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6608,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3570,(R (R Z7451 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,Z7751,(R u65 Z127 65)⟩,⟨Z1105,Z4973,Z1105,Z1105⟩,⟨(R Z1840 u4 4),(R Z5968 u4 4),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2617 113),(R Z6813 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R Z4171 u48 48),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨(R u20 Z1213 20),(R (R Z5138 u32 32) u100 100),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2070,Z6172,Z2070,Z2070⟩,⟨Z2942,(R (R Z6939 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z551,(R Z4567 u100 100),Z551,Z551⟩,⟨Z1385,(R Z5444 u100 100),Z1385,Z1385⟩,⟨Z2241,Z6410,Z2241,Z2241⟩,⟨Z3397,(R (R Z7296 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨(R Z773 u80 80),(R Z4831 u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,(R Z5620 u48 48),Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R Z6719 u4 4),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3635,Z7501,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z7572,(R u65 Z20 65)⟩,⟨(R Z932 u84 84),(R (R (R Z4864 u56 56) u72 72) u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5676 u56 56),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),(R Z6754 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z251,(R (R Z4007 u32 32) u72 72),Z251,Z251⟩,⟨Z1138,(R (R Z5008 u32 32) u56 56),Z1138,Z1138⟩,⟨Z1948,(R Z6008 u4 4),Z1948,Z1948⟩,⟨Z2772,(R Z6840 u4 4),Z2772,Z2772⟩⟩,⟨⟨Z478,Z4316,Z478,Z478⟩,⟨Z1304,(R Z5212 u100 100),Z1304,Z1304⟩,⟨Z2158,Z6252,Z2158,Z2158⟩,⟨(R u124 Z3081 124),Z7011,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R Z590 u4 4) u16 16),(R Z4736 u72 72),(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨Z1440,(R Z5494 u48 48),Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z6485,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3463,(R (R Z7413 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,Z7643,(R u1 Z41 1)⟩,⟨(R Z986 u84 84),(R Z4910 u32 32),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1755,(R (R Z5733 u32 32) u48 48),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z6773 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z4075,Z291,Z291⟩,⟨Z1161,(R Z5063 u100 100),Z1161,Z1161⟩,⟨Z1974,Z6056,Z1974,Z1974⟩,⟨Z2820,(R Z6858 u4 4),Z2820,Z2820⟩⟩,⟨⟨Z504,(R Z4431 u100 100),Z504,Z504⟩,⟨Z1335,(R Z5254 u56 56),Z1335,Z1335⟩,⟨Z2185,(R (R Z6312 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7088,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4759 u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5537 u32 32) u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6550,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3531,(R (R Z7434 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,Z7702,(R u1 Z99 1)⟩,⟨Z1042,(R Z4933 u56 56),Z1042,Z1042⟩,⟨(R u103 Z1809 103),(R Z5802 u48 48),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),(R Z6794 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,Z4142,Z340,Z340⟩,⟨Z1193,(R Z5105 u100 100),Z1193,Z1193⟩,⟨(R u103 Z2025 103),(R (R Z6112 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2888 u128 128),Z6912,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z531,(R Z4526 u32 32),Z531,Z531⟩,⟨Z1358,(R Z5299 u56 56),Z1358,Z1358⟩,⟨Z2223,Z6352,Z2223,Z2223⟩,⟨Z3335,Z7210,Z3335,Z3335⟩⟩,⟨⟨(R Z718 u80 80),(R Z4804 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5594 u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z6636,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3577,(R (R Z7466 u16 16) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z139,Z3880,Z7770,Z139⟩,⟨Z1114,(R Z4981 u100 100),Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R Z5976 u4 4),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2665 124),(R Z6820 u4 4),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z4194,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1242,(R (R Z5144 u32 32) u56 56),Z1242,Z1242⟩,⟨(R u45 Z2090 45),Z6184,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2976 124),Z6947,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z557,Z4599,Z557,Z557⟩,⟨Z1391,(R Z5455 u32 32),Z1391,Z1391⟩,⟨Z2251,Z6420,Z2251,Z2251⟩,⟨Z3417,(R (R Z7305 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4838 u32 32) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5634 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u128 128),(R Z6724 u4 4),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3642,Z7516,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,Z7589,(R u65 Z24 65)⟩,⟨(R u20 Z941 20),(R (R Z4872 u56 56) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5694 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6758 u4 4),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z260,(R Z4016 u72 72),Z260,Z260⟩,⟨Z1144,(R (R Z5017 u56 56) u100 100),Z1144,Z1144⟩,⟨Z1956,(R Z6020 u4 4),Z1956,Z1956⟩,⟨(R Z2782 u126 126),(R Z6844 u4 4),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z489,Z4334,Z489,Z489⟩,⟨Z1311,(R Z5217 u48 48),Z1311,Z1311⟩,⟨Z2162,Z6280,Z2162,Z2162⟩,⟨(R u124 Z3088 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z595,(R (R Z4741 u72 72) u100 100),Z595,Z595⟩,⟨(R u124 Z1446 124),Z5514,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2306 45),Z6502,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3491,(R (R Z7417 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7652,(R u1 Z45 1)⟩,⟨(R u20 Z993 20),Z4915,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1759 u100 100),(R (R (R Z5743 u32 32) u48 48) u56 56),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2553 113),(R (R (R Z6781 u4 4) u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4087,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1170,(R Z5069 u56 56),Z1170,Z1170⟩,⟨(R u103 Z2006 103),Z6066,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2835 u127 127),(R Z6863 u4 4),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z508,(R Z4451 u48 48),Z508,Z508⟩,⟨Z1344,(R (R Z5264 u32 32) u56 56),Z1344,Z1344⟩,⟨Z2189,(R (R Z6320 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u64 (R u63 Z3217 63) 64),Z7130,(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4764 u56 56) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5547 u56 56) u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6560,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3538,(R (R Z7438 u16 16) u80 80),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,Z7733,(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),Z4957,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R Z5839 u56 56),Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z6801 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4151 u100 100),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1197,(R Z5117 u100 100),Z1197,Z1197⟩,⟨(R u103 Z2029 103),Z6128,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2892 u128 128),Z6927,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z542,(R (R Z4533 u32 32) u48 48),Z542,Z542⟩,⟨Z1363,Z5425,Z1363,Z1363⟩,⟨Z2231,Z6362,Z2231,Z2231⟩,⟨Z3373,Z7231,Z3373,Z3373⟩⟩,⟨⟨Z722,(R (R Z4809 u56 56) u72 72),Z722,Z722⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5604 u32 32) u56 56),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2382,Z6656,Z2382,Z2382⟩,⟨Z3591,(R (R Z7477 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3884,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1119,(R Z4987 u56 56),Z1119,Z1119⟩,⟨Z1924,(R Z5984 u4 4),Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R Z6824 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4207,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5152 u48 48) u100 100),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2121 109),Z6198,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u126 126),Z6960,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z561,(R Z4608 u56 56),Z561,Z561⟩,⟨Z1403,(R (R Z5460 u32 32) u56 56),Z1403,Z1403⟩,⟨(R (R Z2268 u48 48) u60 60),Z6430,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3433,(R (R Z7399 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4844 u48 48) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5653 u32 32) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6731 u4 4),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3649,Z7522,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,Z7615,(R u65 Z28 65)⟩,⟨Z954,(R (R Z4889 u48 48) u72 72),Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5711 u32 32) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6762 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z264,(R (R Z4031 u48 48) u72 72),Z264,Z264⟩,⟨Z1148,(R Z5025 u56 56),Z1148,Z1148⟩,⟨Z1965,Z6034,Z1965,Z1965⟩,⟨(R Z2786 u126 126),(R Z6849 u4 4),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z496,(R Z4352 u48 48),Z496,Z496⟩,⟨Z1322,(R Z5230 u48 48),Z1322,Z1322⟩,⟨Z2175,(R (R Z6297 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u124 Z3098 124),(R (R Z7071 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z605,(R (R Z4746 u48 48) u72 72),Z605,Z605⟩,⟨(R u124 Z1455 124),(R Z5522 u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),Z6534,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3506,(R (R Z7423 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,Z7661,(R u65 Z65 65)⟩,⟨(R u20 Z1000 20),Z4924,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1763,(R Z5768 u100 100),Z1763,Z1763⟩,⟨(R u113 Z2557 113),(R (R (R Z6785 u4 4) u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4103 u48 48),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1177,(R Z5091 u32 32),Z1177,Z1177⟩,⟨(R u103 Z2010 103),Z6080,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2872,(R Z6867 u4 4),Z2872,Z2872⟩⟩,⟨⟨Z512,(R Z4493 u48 48),Z512,Z512⟩,⟨Z1349,(R (R Z5272 u48 48) u100 100),Z1349,Z1349⟩,⟨Z2209,(R (R Z6326 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3319,(R (R Z7191 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z692 u16 16),(R Z4775 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),Z5566,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6576,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3563,(R (R Z7444 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,Z7742,(R u65 Z117 65)⟩,⟨Z1091,(R Z4962 u56 56),Z1091,Z1091⟩,⟨Z1829,(R Z5956 u4 4),Z1829,Z1829⟩,⟨(R u113 Z2613 113),(R Z6808 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z356,Z4156,Z356,Z356⟩,⟨Z1201,(R Z5123 u56 56),Z1201,Z1201⟩,⟨(R (R (R Z2054 u39 39) u48 48) u56 56),Z6152,(R (R (R Z2054 u39 39) u48 48) u56 56),(R (R (R Z2054 u39 39) u48 48) u56 56)⟩,⟨(R u113 Z2928 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z546,(R (R Z4539 u32 32) u56 56),Z546,Z546⟩,⟨Z1381,Z5434,Z1381,Z1381⟩,⟨Z2237,Z6382,Z2237,Z2237⟩,⟨Z3392,Z7242,Z3392,Z3392⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4821 u48 48) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5612 u48 48) u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z6715 u4 4),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3613,Z7489,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3979 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1124,Z4996,Z1124,Z1124⟩,⟨Z1934,(R Z5992 u4 4),Z1934,Z1934⟩,⟨(R u62 Z2743 62),(R Z6829 u4 4),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4219,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1261 29),(R Z5160 u48 48),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2138,Z6210,Z2138,Z2138⟩,⟨(R u63 Z3018 63),Z6987,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z565,(R Z4659 u56 56),Z565,Z565⟩,⟨Z1409,(R (R Z5469 u56 56) u100 100),Z1409,Z1409⟩,⟨(R u124 Z2274 124),Z6454,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3451,(R (R Z7403 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u20 Z895 20),(R (R Z4852 u32 32) u72 72),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1593 93),(R (R Z5659 u32 32) u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R Z6736 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3665,Z7528,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,Z7567,(R u1 Z8 1)⟩,⟨Z928,(R (R Z4861 u72 72) u100 100),Z928,Z928⟩,⟨(R Z1654 u128 128),(R (R Z5668 u56 56) u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2511 113),(R Z6751 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,(R Z3998 u72 72),Z247,Z247⟩,⟨Z1134,(R Z5005 u32 32),Z1134,Z1134⟩,⟨Z1945,(R Z6002 u4 4),Z1945,Z1945⟩,⟨Z2763,(R Z6834 u4 4),Z2763,Z2763⟩⟩,⟨⟨Z472,(R Z4239 u56 56),Z472,Z472⟩,⟨(R u93 Z1287 93),(R Z5178 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,(R (R Z6236 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u124 Z3035 124),Z7001,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z586 u4 4) u16 16),(R (R Z4696 u48 48) u56 56),(R (R Z586 u4 4) u16 16),(R (R Z586 u4 4) u16 16)⟩,⟨Z1416,Z5488,Z1416,Z1416⟩,⟨(R u124 Z2284 124),Z6474,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3458,(R (R Z7409 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,Z7637,(R u65 Z34 65)⟩,⟨(R Z983 u84 84),Z4907,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1735,(R (R Z5720 u32 32) u48 48),Z1735,Z1735⟩,⟨(R u49 Z2530 49),(R Z6770 u4 4),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z282,Z4051,Z282,Z282⟩,⟨Z1155,(R Z5043 u56 56),Z1155,Z1155⟩,⟨Z1971,Z6050,Z1971,Z1971⟩,⟨(R u103 Z2816 103),(R Z6854 u4 4),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z501,(R Z4404 u48 48),Z501,Z501⟩,⟨Z1330,(R Z5248 u100 100),Z1330,Z1330⟩,⟨Z2182,(R (R Z6306 u16 16) u80 80),Z2182,Z2182⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7080 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4756 u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5533 u32 32),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6544,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3527,(R (R Z7428 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,Z7692,(R u65 Z70 65)⟩,⟨(R u20 Z1011 20),Z4930,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1789,Z5796,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R (R (R Z6790 u4 4) u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z306,Z4131,Z306,Z306⟩,⟨Z1184,(R Z5097 u48 48),Z1184,Z1184⟩,⟨(R u103 Z2021 103),Z6094,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2882,(R (R Z6902 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z525,(R (R Z4516 u32 32) u100 100),Z525,Z525⟩,⟨Z1355,Z5292,Z1355,Z1355⟩,⟨Z2217,(R (R Z6344 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3327,(R (R Z7199 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z714,(R Z4800 u72 72),Z714,Z714⟩,⟨(R u93 Z1497 93),(R Z5587 u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6610,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3572,(R (R Z7454 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,Z7752,(R u65 Z128 65)⟩,⟨Z1107,(R Z4974 u48 48),Z1107,Z1107⟩,⟨Z1871,(R (R (R Z5970 u4 4) u16 16) u80 80),Z1871,Z1871⟩,⟨Z2628,(R Z6815 u4 4),Z2628,Z2628⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R Z4172 u48 48),(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1229,(R Z5139 u32 32),Z1229,Z1229⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z6174 u16 16) u80 80),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2946,(R (R Z6940 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z554,(R (R Z4572 u48 48) u100 100),Z554,Z554⟩,⟨Z1386,(R Z5449 u48 48),Z1386,Z1386⟩,⟨Z2242,Z6412,Z2242,Z2242⟩,⟨Z3399,(R (R Z7297 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R Z774 u80 80),(R Z4832 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5621 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6720 u4 4),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3637,Z7506,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7573,(R u65 Z21 65)⟩,⟨(R Z933 u84 84),(R Z4869 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5688 u48 48),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6755 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,(R (R Z4008 u32 32) u72 72),Z255,Z255⟩,⟨Z1140,(R Z5014 u100 100),Z1140,Z1140⟩,⟨Z1949,(R Z6012 u4 4),Z1949,Z1949⟩,⟨Z2773,(R Z6841 u4 4),Z2773,Z2773⟩⟩,⟨⟨Z483,Z4322,Z483,Z483⟩,⟨Z1307,Z5213,Z1307,Z1307⟩,⟨Z2159,Z6254,Z2159,Z2159⟩,⟨(R u124 Z3082 124),Z7017,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z591 u4 4) u16 16),(R Z4738 u72 72),(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,⟨Z1442,(R Z5495 u56 56),Z1442,Z1442⟩,⟨(R u45 Z2298 45),Z6494,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3464,(R (R Z7414 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,Z7644,(R u1 Z42 1)⟩,⟨Z988,(R Z4911 u100 100),Z988,Z988⟩,⟨Z1756,(R (R Z5734 u32 32) u56 56),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z6777 u4 4),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,(R Z4078 u32 32),Z292,Z292⟩,⟨Z1164,Z5064,Z1164,Z1164⟩,⟨Z1975,Z6058,Z1975,Z1975⟩,⟨(R u103 Z2823 103),(R Z6859 u4 4),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z505,Z4442,Z505,Z505⟩,⟨Z1336,(R (R Z5258 u32 32) u100 100),Z1336,Z1336⟩,⟨Z2186,(R (R Z6314 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7096,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4761 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5538 u32 32) u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6552,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3533,(R (R Z7435 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,Z7713,(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),Z4953,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1815 u100 100),(R Z5803 u56 56),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2590 49),(R Z6795 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4146 u32 32),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1194,Z5106,Z1194,Z1194⟩,⟨(R u103 Z2026 103),Z6118,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2889,(R (R Z6917 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z536,(R Z4527 u32 32),Z536,Z536⟩,⟨Z1359,(R (R Z5303 u48 48) u56 56),Z1359,Z1359⟩,⟨Z2224,Z6353,Z2224,Z2224⟩,⟨Z3337,Z7217,Z3337,Z3337⟩⟩,⟨⟨(R Z719 u80 80),(R Z4806 u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5598 u32 32) u100 100),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2362 109),Z6644,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3578,(R (R Z7468 u16 16) u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3881,Z7776,(R (R Z188 u72 72) u84 84)⟩,⟨Z1116,Z4982,Z1116,Z1116⟩,⟨(R u109 Z1906 109),(R Z5977 u4 4),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z6821 u4 4),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z4198,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5148 u100 100),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),Z6188,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),Z6948,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z558,(R Z4601 u48 48),Z558,Z558⟩,⟨Z1394,(R Z5457 u32 32),Z1394,Z1394⟩,⟨Z2257,Z6424,Z2257,Z2257⟩,⟨Z3422,Z7321,Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4839 u72 72) u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5638 u48 48),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2483 u80 80),(R Z6725 u4 4),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3644,Z7518,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,Z7590,(R u65 Z25 65)⟩,⟨(R u20 Z942 20),(R Z4883 u72 72),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5698 u48 48) u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6759 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,(R Z4027 u72 72),Z261,Z261⟩,⟨Z1145,Z5022,Z1145,Z1145⟩,⟨Z1957,(R Z6024 u4 4),Z1957,Z1957⟩,⟨Z2783,(R Z6845 u4 4),Z2783,Z2783⟩⟩,⟨⟨Z491,Z4336,Z491,Z491⟩,⟨Z1316,(R Z5218 u56 56),Z1316,Z1316⟩,⟨Z2165,(R (R Z6293 u16 16) u80 80),Z2165,Z2165⟩,⟨(R u124 Z3092 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z599,(R Z4742 u72 72),Z599,Z599⟩,⟨(R u124 Z1449 124),(R Z5516 u48 48),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2310 45),Z6508,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3495,(R (R Z7418 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z7653,(R u65 Z62 65)⟩,⟨(R u20 Z994 20),(R Z4916 u48 48),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1760 u100 100),(R Z5754 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2554 113),(R (R (R Z6782 u4 4) u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4088,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1171,Z5088,Z1171,Z1171⟩,⟨(R u103 Z2007 103),Z6070,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2867,(R Z6864 u4 4),Z2867,Z2867⟩⟩,⟨⟨Z509,(R Z4452 u48 48),Z509,Z509⟩,⟨Z1345,(R Z5268 u100 100),Z1345,Z1345⟩,⟨Z2197,(R (R Z6321 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7173 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4769 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z5553,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6562,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3539,(R (R Z7439 u16 16) u80 80),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,Z7734,(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),Z4959,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,(R (R Z5843 u48 48) u56 56),Z1823,Z1823⟩,⟨(R u113 Z2604 113),(R Z6803 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4152 u100 100),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1198,Z5118,Z1198,Z1198⟩,⟨Z2030,Z6130,Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,(R (R Z4534 u32 32) u48 48),Z543,Z543⟩,⟨Z1368,(R Z5426 u48 48),Z1368,Z1368⟩,⟨Z2232,Z6366,Z2232,Z2232⟩,⟨Z3375,Z7238,Z3375,Z3375⟩⟩,⟨⟨Z724,(R (R Z4815 u32 32) u72 72),Z724,Z724⟩,⟨(R u93 Z1527 93),(R Z5608 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6664,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3593,(R (R Z7481 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3885,(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1120,(R Z4991 u32 32),Z1120,Z1120⟩,⟨Z1925,(R Z5986 u4 4),Z1925,Z1925⟩,⟨Z2731,(R Z6825 u4 4),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R Z4210 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R (R Z5153 u56 56) u100 100),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6202,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,Z6961,Z2999,Z2999⟩⟩,⟨⟨Z562,Z4651,Z562,Z562⟩,⟨Z1406,(R Z5464 u100 100),Z1406,Z1406⟩,⟨Z2269,Z6432,Z2269,Z2269⟩,⟨Z3434,(R (R Z7400 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4845 u56 56) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5654 u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6732 u4 4),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3651,Z7524,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,Z7624,(R u65 Z29 65)⟩,⟨Z962,(R (R Z4890 u56 56) u72 72),Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5712 u32 32) u48 48) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R Z6764 u4 4) u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z265,(R (R Z4032 u48 48) u72 72),Z265,Z265⟩,⟨Z1149,Z5036,Z1149,Z1149⟩,⟨Z1966,Z6036,Z1966,Z1966⟩,⟨Z2787,(R Z6850 u4 4),Z2787,Z2787⟩⟩,⟨⟨Z497,(R Z4354 u56 56),Z497,Z497⟩,⟨Z1323,(R Z5237 u100 100),Z1323,Z1323⟩,⟨Z2176,(R (R Z6298 u16 16) u80 80),Z2176,Z2176⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7072 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z606,(R (R Z4747 u56 56) u72 72),Z606,Z606⟩,⟨(R u124 Z1458 124),Z5526,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),Z6536,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3508,(R (R Z7424 u16 16) u80 80),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,Z7667,(R u65 Z66 65)⟩,⟨(R u20 Z1002 20),Z4925,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1765,(R (R Z5769 u48 48) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R (R (R Z6786 u4 4) u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,(R Z4104 u48 48),Z300,Z300⟩,⟨Z1179,(R Z5092 u100 100),Z1179,Z1179⟩,⟨(R u103 Z2011 103),Z6082,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2873,(R Z6869 u4 4),Z2873,Z2873⟩⟩,⟨⟨Z518,(R Z4495 u48 48),Z518,Z518⟩,⟨Z1350,(R (R Z5273 u56 56) u100 100),Z1350,Z1350⟩,⟨Z2210,(R (R Z6328 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3320,(R (R Z7192 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z693 u16 16),(R Z4778 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5567 u48 48),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2336 45),Z6578,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3564,(R (R Z7446 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,Z7748,(R u65 Z118 65)⟩,⟨Z1095,Z4967,Z1095,Z1095⟩,⟨Z1830,(R Z5958 u4 4),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z6810 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,Z4163,Z357,Z357⟩,⟨(R u20 Z1202 20),(R Z5128 u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2058 103),Z6154,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2933 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z547,(R Z4555 u100 100),Z547,Z547⟩,⟨Z1382,Z5436,Z1382,Z1382⟩,⟨Z2238,Z6401,Z2238,Z2238⟩,⟨Z3393,Z7249,Z3393,Z3393⟩⟩,⟨⟨Z750,(R (R Z4822 u56 56) u72 72),Z750,Z750⟩,⟨(R u93 Z1532 93),(R (R Z5613 u56 56) u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z6716 u4 4) u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3620,Z7490,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3980 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1125,(R Z4997 u48 48),Z1125,Z1125⟩,⟨Z1936,(R Z5994 u4 4),Z1936,Z1936⟩,⟨(R u62 Z2751 62),(R Z6830 u4 4),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z455,Z4227,Z455,Z455⟩,⟨(R u29 Z1266 29),(R Z5161 u56 56),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2140,Z6216,Z2140,Z2140⟩,⟨(R u124 Z3028 124),Z6989,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z568,(R Z4675 u48 48),Z568,Z568⟩,⟨Z1410,Z5474,Z1410,Z1410⟩,⟨Z2275,Z6456,Z2275,Z2275⟩,⟨Z3452,(R (R Z7404 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u20 Z896 20),(R (R Z4853 u32 32) u72 72),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R Z1604 u127 127),(R Z5663 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),(R Z6740 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3671,Z7532,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3679,Z7568,(R u1 Z18 1)⟩,⟨(R Z930 u84 84),(R (R Z4862 u72 72) u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5674,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6752 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z249,(R Z4002 u72 72),Z249,Z249⟩,⟨Z1136,(R Z5006 u32 32),Z1136,Z1136⟩,⟨Z1946,(R Z6004 u4 4),Z1946,Z1946⟩,⟨Z2764,(R Z6836 u4 4),Z2764,Z2764⟩⟩,⟨⟨Z475,(R Z4240 u56 56),Z475,Z475⟩,⟨(R u93 Z1292 93),(R Z5179 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z6244,Z2156,Z2156⟩,⟨(R Z3051 u127 127),Z7009,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z587 u4 4) u16 16),(R Z4733 u72 72),(R (R Z587 u4 4) u16 16),(R (R Z587 u4 4) u16 16)⟩,⟨(R u20 Z1421 20),(R Z5489 u48 48),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u124 Z2287 124),Z6476,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3460,(R (R Z7411 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7638,Z35⟩,⟨(R Z984 u84 84),Z4908,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1736,(R (R Z5721 u32 32) u56 56),Z1736,Z1736⟩,⟨(R u49 Z2531 49),(R Z6771 u4 4),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z283,Z4055,Z283,Z283⟩,⟨Z1158,(R (R Z5047 u48 48) u56 56),Z1158,Z1158⟩,⟨Z1972,Z6052,Z1972,Z1972⟩,⟨Z2817,(R Z6856 u4 4),Z2817,Z2817⟩⟩,⟨⟨Z502,(R Z4426 u32 32),Z502,Z502⟩,⟨Z1332,Z5249,Z1332,Z1332⟩,⟨Z2183,(R (R Z6308 u16 16) u80 80),Z2183,Z2183⟩,⟨(R (R u124 Z3104 124) u128 128),Z7084,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4757 u32 32) u72 72),Z615,Z615⟩,⟨(R u29 Z1477 29),(R Z5535 u32 32),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z6546,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3528,(R (R Z7429 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,Z7694,(R u65 Z71 65)⟩,⟨(R u20 (R Z1014 u4 4) 20),Z4931,(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R Z1791 u39 39),(R Z5797 u48 48),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),(R (R (R Z6791 u4 4) u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z308,Z4132,Z308,Z308⟩,⟨Z1186,(R Z5098 u56 56),Z1186,Z1186⟩,⟨(R u103 Z2022 103),Z6108,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2885,Z6904,Z2885,Z2885⟩⟩,⟨⟨Z529,(R Z4519 u32 32),Z529,Z529⟩,⟨Z1356,(R Z5293 u48 48),Z1356,Z1356⟩,⟨Z2219,Z6349,Z2219,Z2219⟩,⟨Z3328,(R (R Z7200 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z715,(R (R Z4802 u32 32) u72 72),Z715,Z715⟩,⟨(R u93 Z1499 93),(R Z5588 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6630,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3574,(R (R Z7455 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,Z7754,(R u65 Z129 65)⟩,⟨Z1108,(R Z4975 u56 56),Z1108,Z1108⟩,⟨(R Z1894 u39 39),(R (R (R Z5972 u4 4) u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6818 u4 4),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z376 u4 4),(R Z4175 u56 56),(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1231,(R Z5142 u32 32),Z1231,Z1231⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R u62 Z2965 62),(R (R Z6941 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z555,(R (R Z4576 u56 56) u100 100),Z555,Z555⟩,⟨Z1388,(R Z5450 u56 56),Z1388,Z1388⟩,⟨Z2244,Z6416,Z2244,Z2244⟩,⟨Z3412,(R (R Z7298 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨Z776,(R (R Z4833 u48 48) u72 72),Z776,Z776⟩,⟨(R u29 Z1565 29),Z5632,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2466,(R Z6721 u4 4),Z2466,Z2466⟩,⟨Z3639,Z7507,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7575,(R u65 Z22 65)⟩,⟨Z934,(R Z4870 u72 72),Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5689 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6756 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,(R (R Z4010 u72 72) u100 100),Z256,Z256⟩,⟨Z1142,(R Z5015 u100 100),Z1142,Z1142⟩,⟨Z1950,(R Z6016 u4 4),Z1950,Z1950⟩,⟨Z2776,(R Z6842 u4 4),Z2776,Z2776⟩⟩,⟨⟨Z486,(R Z4326 u32 32),Z486,Z486⟩,⟨Z1309,Z5215,Z1309,Z1309⟩,⟨Z2160,Z6256,Z2160,Z2160⟩,⟨(R u124 Z3086 124),Z7022,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z593,(R Z4739 u72 72),Z593,Z593⟩,⟨(R u124 Z1443 124),(R (R Z5499 u48 48) u56 56),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2299 45),Z6496,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3465,(R (R Z7415 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7645,(R u1 Z43 1)⟩,⟨(R u20 Z990 20),Z4912,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1757,(R (R Z5738 u32 32) u48 48),Z1757,Z1757⟩,⟨(R u113 Z2551 113),(R (R (R Z6779 u4 4) u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,(R Z4079 u32 32),Z293,Z293⟩,⟨Z1167,Z5067,Z1167,Z1167⟩,⟨Z1976,Z6062,Z1976,Z1976⟩,⟨(R u103 Z2829 103),(R Z6860 u4 4),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z506,Z4447,Z506,Z506⟩,⟨Z1341,(R Z5262 u32 32),Z1341,Z1341⟩,⟨Z2187,(R (R Z6316 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7112,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4762 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5545 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6554,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3534,(R (R Z7436 u16 16) u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,Z7715,(R u1 Z101 1)⟩,⟨(R u29 Z1057 29),(R Z4955 u32 32),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1819,(R (R Z5807 u48 48) u56 56),Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z6799 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4147 u32 32),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1195,Z5109,Z1195,Z1195⟩,⟨(R u103 Z2027 103),Z6120,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2890 u128 128),Z6921,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z539,(R Z4530 u32 32),Z539,Z539⟩,⟨Z1360,(R Z5420 u32 32),Z1360,Z1360⟩,⟨Z2229,Z6354,Z2229,Z2229⟩,⟨Z3339,Z7227,Z3339,Z3339⟩⟩,⟨⟨(R Z720 u80 80),(R Z4807 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5602 u32 32),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6648,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3579,(R (R Z7471 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3882,Z7797,(R (R Z189 u72 72) u100 100)⟩,⟨Z1117,Z4985,Z1117,Z1117⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5978 u4 4),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),(R Z6822 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z4203,Z406,Z406⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5150 u100 100),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z2115 109),Z6190,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),Z6949,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z559,(R Z4603 u48 48),Z559,Z559⟩,⟨Z1395,(R Z5458 u32 32),Z1395,Z1395⟩,⟨(R (R Z2265 u48 48) u60 60),Z6426,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3424,Z7349,Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4840 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5639 u56 56),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6726 u4 4),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3645,Z7519,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,Z7592,(R u65 Z26 65)⟩,⟨(R u20 Z943 20),(R (R Z4884 u48 48) u72 72),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5708 u32 32) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6760 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,(R (R Z4029 u48 48) u72 72),Z262,Z262⟩,⟨Z1146,Z5023,Z1146,Z1146⟩,⟨Z1962,Z6030,Z1962,Z1962⟩,⟨(R Z2784 u126 126),(R Z6846 u4 4),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z492,(R Z4350 u48 48),Z492,Z492⟩,⟨Z1317,(R Z5224 u32 32),Z1317,Z1317⟩,⟨Z2166,(R (R Z6294 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u124 Z3093 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z600,(R Z4744 u72 72),Z600,Z600⟩,⟨Z1451,(R Z5517 u56 56),Z1451,Z1451⟩,⟨(R (R u45 Z2312 45) u61 61),Z6512,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3496,(R (R Z7420 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,Z7654,(R u65 Z63 65)⟩,⟨(R u20 Z996 20),(R Z4917 u56 56),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1761 u100 100),(R (R Z5756 u48 48) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2555 113),(R (R (R Z6783 u4 4) u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4095,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1172,Z5089,Z1172,Z1172⟩,⟨(R u103 Z2008 103),Z6074,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2869,(R Z6865 u4 4),Z2869,Z2869⟩⟩,⟨⟨Z510,(R Z4471 u32 32),Z510,Z510⟩,⟨Z1347,(R Z5270 u100 100),Z1347,Z1347⟩,⟨Z2198,(R (R Z6322 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3317,(R (R Z7188 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4773 u32 32) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5554 u48 48),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6564,Z2329,Z2329⟩,⟨Z3540,(R (R Z7441 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,Z7735,(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z4960,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,(R (R Z5853 u48 48) u56 56),Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R Z6806 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4154,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1199,Z5121,Z1199,Z1199⟩,⟨Z2043,Z6132,Z2043,Z2043⟩,⟨(R u113 Z2921 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z544,(R (R Z4535 u32 32) u48 48),Z544,Z544⟩,⟨Z1369,(R Z5427 u56 56),Z1369,Z1369⟩,⟨Z2235,Z6368,Z2235,Z2235⟩,⟨Z3378,Z7239,Z3378,Z3378⟩⟩,⟨⟨(R Z745 u16 16),(R Z4817 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5610 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R Z6713 u4 4),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3594,(R (R Z7484 u16 16) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R Z3974 u72 72),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1121,(R Z4992 u100 100),Z1121,Z1121⟩,⟨Z1930,(R Z5988 u4 4),Z1930,Z1930⟩,⟨Z2734,(R Z6826 u4 4),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),(R Z4211 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z5158,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z6206,Z2133,Z2133⟩,⟨(R u63 Z3011 63),Z6963,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z563,(R Z4655 u48 48),Z563,Z563⟩,⟨Z1407,(R Z5466 u100 100),Z1407,Z1407⟩,⟨(R u124 Z2271 124),Z6434,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3436,(R (R Z7401 u16 16) u80 80),Z3436,Z3436⟩⟩,⟨⟨Z883,(R (R (R Z4849 u32 32) u72 72) u100 100),Z883,Z883⟩,⟨(R u93 Z1590 93),(R Z5656 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6733 u4 4) u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3652,Z7525,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,Z7633,(R u65 Z30 65)⟩,⟨Z979,(R (R (R Z4894 u48 48) u56 56) u72 72),Z979,Z979⟩,⟨Z1712,(R (R (R Z5713 u32 32) u56 56) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z6767 u4 4),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,(R (R Z4034 u56 56) u72 72),Z267,Z267⟩,⟨Z1151,(R Z5037 u48 48),Z1151,Z1151⟩,⟨Z1967,(R (R Z6042 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u63 Z2802 63),(R Z6851 u4 4),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z498,(R Z4356 u56 56),Z498,Z498⟩,⟨Z1327,(R Z5242 u48 48),Z1327,Z1327⟩,⟨Z2177,(R (R Z6300 u16 16) u80 80),Z2177,Z2177⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7074 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z611,(R Z4753 u72 72),Z611,Z611⟩,⟨(R Z1460 u84 84),(R Z5527 u48 48),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),Z6538,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3509,(R (R Z7425 u16 16) u80 80),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,Z7673,(R u65 Z67 65)⟩,⟨(R u20 Z1004 20),(R Z4926 u32 32),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1774,(R (R Z5770 u56 56) u100 100),Z1774,Z1774⟩,⟨Z2574,(R (R (R Z6787 u4 4) u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z302,Z4122,Z302,Z302⟩,⟨Z1180,Z5093,Z1180,Z1180⟩,⟨(R u103 Z2013 103),Z6084,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2876,(R Z6871 u4 4),Z2876,Z2876⟩⟩,⟨⟨Z519,(R Z4496 u48 48),Z519,Z519⟩,⟨Z1351,Z5279,Z1351,Z1351⟩,⟨Z2211,(R (R Z6330 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3321,(R (R Z7194 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4779 u48 48) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5572 u48 48),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6580,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3566,(R (R Z7447 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,Z7749,(R u65 Z125 65)⟩,⟨Z1098,(R Z4968 u32 32),Z1098,Z1098⟩,⟨Z1832,(R Z5962 u4 4),Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R Z6811 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z363,Z4167,Z363,Z363⟩,⟨Z1204,Z5129,Z1204,Z1204⟩,⟨(R u103 Z2059 103),Z6156,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u113 Z2934 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z548,(R Z4556 u100 100),Z548,Z548⟩,⟨Z1383,(R Z5438 u48 48),Z1383,Z1383⟩,⟨Z2239,Z6402,Z2239,Z2239⟩,⟨Z3394,(R (R Z7293 u16 16) u80 80),Z3394,Z3394⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4828 u72 72) u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),Z5618,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R Z6717 u4 4),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3632,Z7491,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3990 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,(R Z4998 u56 56),Z1127,Z1127⟩,⟨Z1937,(R Z5996 u4 4),Z1937,Z1937⟩,⟨(R u62 Z2752 62),(R Z6831 u4 4),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨(R u29 Z1267 29),Z5172,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2145,Z6220,Z2145,Z2145⟩,⟨(R u124 Z3029 124),Z6994,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z569,(R (R Z4693 u48 48) u56 56),Z569,Z569⟩,⟨Z1411,Z5475,Z1411,Z1411⟩,⟨(R u124 Z2278 124),Z6464,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3454,(R (R Z7405 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z908,(R (R (R Z4854 u32 32) u48 48) u72 72),Z908,Z908⟩,⟨Z1637,(R Z5665 u100 100),Z1637,Z1637⟩,⟨(R u113 Z2508 113),(R Z6748 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3672,Z7546,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z7571,(R u65 Z19 65)⟩,⟨(R Z931 u84 84),(R (R (R Z4863 u48 48) u72 72) u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5675 u48 48),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),(R Z6753 u4 4),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z250,(R (R Z4006 u32 32) u72 72),Z250,Z250⟩,⟨Z1137,(R (R Z5007 u32 32) u48 48),Z1137,Z1137⟩,⟨Z1947,(R Z6006 u4 4),Z1947,Z1947⟩,⟨Z2770,(R Z6839 u4 4),Z2770,Z2770⟩⟩,⟨⟨Z476,Z4314,Z476,Z476⟩,⟨(R u93 Z1293 93),(R (R Z5183 u48 48) u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,Z6248,Z2157,Z2157⟩,⟨(R u124 Z3080 124),Z7010,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4734 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1427 20),(R Z5490 u56 56),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2290 u100 100),Z6478,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3462,(R (R Z7412 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z7640,(R u1 Z40 1)⟩,⟨(R Z985 u84 84),Z4909,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1737,(R Z5732 u32 32),Z1737,Z1737⟩,⟨(R u49 Z2532 49),(R Z6772 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z4071,Z290,Z290⟩,⟨Z1160,Z5058,Z1160,Z1160⟩,⟨Z1973,Z6054,Z1973,Z1973⟩,⟨(R u103 Z2819 103),(R Z6857 u4 4),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z503,(R Z4427 u32 32),Z503,Z503⟩,⟨Z1333,(R Z5253 u48 48),Z1333,Z1333⟩,⟨Z2184,(R (R Z6310 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7086,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4758 u72 72) u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5536 u32 32),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2321 109),Z6548,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3530,(R (R Z7432 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z87,Z3816,Z7700,Z87⟩,⟨(R u20 (R Z1015 u4 4) 20),(R Z4932 u48 48),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨(R u103 Z1808 103),(R Z5798 u56 56),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2587 49),(R Z6793 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4134,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1192,(R Z5104 u32 32),Z1192,Z1192⟩,⟨(R u103 Z2024 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2887 u128 128),Z6909,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z530,(R Z4520 u32 32),Z530,Z530⟩,⟨Z1357,(R Z5298 u48 48),Z1357,Z1357⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨Z3333,Z7204,Z3333,Z3333⟩⟩,⟨⟨Z716,(R (R Z4803 u72 72) u100 100),Z716,Z716⟩,⟨(R u29 Z1505 29),(R Z5593 u48 48),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6632,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3575,(R (R Z7459 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,Z7769,(R u65 Z130 65)⟩,⟨Z1111,(R Z4980 u32 32),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5974 u4 4),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2659 124),(R Z6819 u4 4),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4176 u56 56),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1236,(R (R Z5143 u32 32) u48 48),Z1236,Z1236⟩,⟨(R u45 Z2084 45),Z6182,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2975 124),(R (R Z6944 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z556,Z4596,Z556,Z556⟩,⟨Z1389,(R (R Z5454 u32 32) u100 100),Z1389,Z1389⟩,⟨Z2246,Z6418,Z2246,Z2246⟩,⟨Z3413,(R (R Z7300 u16 16) u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4834 u56 56) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5633 u48 48),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2472,(R Z6723 u4 4),Z2472,Z2472⟩,⟨Z3641,Z7509,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z7582,(R u65 Z23 65)⟩,⟨Z936,(R (R Z4871 u48 48) u72 72),Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5693 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6757 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z259,(R Z4014 u72 72),Z259,Z259⟩,⟨Z1143,(R (R Z5016 u48 48) u100 100),Z1143,Z1143⟩,⟨Z1951,(R Z6018 u4 4),Z1951,Z1951⟩,⟨(R Z2781 u126 126),(R Z6843 u4 4),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z488,(R Z4332 u100 100),Z488,Z488⟩,⟨Z1310,Z5216,Z1310,Z1310⟩,⟨Z2161,Z6268,Z2161,Z2161⟩,⟨(R u124 Z3087 124),Z7042,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z594,(R (R Z4740 u32 32) u72 72),Z594,Z594⟩,⟨Z1445,(R Z5510 u32 32),Z1445,Z1445⟩,⟨(R u45 Z2303 45),Z6500,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3467,(R (R Z7416 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,Z7646,(R u1 Z44 1)⟩,⟨(R u20 Z991 20),Z4914,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1758,(R (R Z5739 u32 32) u56 56),Z1758,Z1758⟩,⟨(R u113 Z2552 113),(R (R (R Z6780 u4 4) u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4083 u100 100),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1169,(R Z5068 u48 48),Z1169,Z1169⟩,⟨(R u103 Z2004 103),Z6064,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2832 103),(R Z6861 u4 4),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z507,(R Z4450 u48 48),Z507,Z507⟩,⟨Z1342,(R (R Z5263 u32 32) u48 48),Z1342,Z1342⟩,⟨Z2188,(R (R Z6318 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7122,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4763 u48 48) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5546 u48 48) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6556,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3536,(R (R Z7437 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,Z7724,(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),(R Z4956 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1820,(R Z5838 u48 48),Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R Z6800 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,(R Z4148 u32 32),Z343,Z343⟩,⟨Z1196,(R Z5110 u48 48),Z1196,Z1196⟩,⟨(R u103 Z2028 103),Z6122,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2891 u128 128),Z6925,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z541,(R Z4531 u32 32),Z541,Z541⟩,⟨Z1362,Z5422,Z1362,Z1362⟩,⟨Z2230,Z6357,Z2230,Z2230⟩,⟨Z3372,Z7230,Z3372,Z3372⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4808 u48 48) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5603 u32 32) u48 48),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2381 u126 126),Z6654,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3589,(R (R Z7472 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3883,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1118,(R Z4986 u48 48),Z1118,Z1118⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5980 u4 4),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2708 113),(R Z6823 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4206,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5151 u100 100),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2116 109),Z6192,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z6954,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z560,(R Z4607 u56 56),Z560,Z560⟩,⟨Z1400,(R (R Z5459 u32 32) u48 48),Z1400,Z1400⟩,⟨(R Z2266 u60 60),Z6428,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3432,(R (R Z7398 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4843 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5643 u48 48) u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6729 u4 4),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3647,Z7520,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,Z7594,(R u65 Z27 65)⟩,⟨Z953,(R (R Z4885 u56 56) u72 72),Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5710 u32 32) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6761 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z263,(R (R Z4030 u48 48) u72 72),Z263,Z263⟩,⟨Z1147,(R Z5024 u48 48),Z1147,Z1147⟩,⟨Z1963,Z6032,Z1963,Z1963⟩,⟨(R Z2785 u126 126),(R Z6848 u4 4),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z495,(R Z4351 u48 48),Z495,Z495⟩,⟨Z1321,(R Z5225 u100 100),Z1321,Z1321⟩,⟨Z2171,(R (R Z6296 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 Z3094 124),(R (R Z7070 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z601,(R Z4745 u72 72),Z601,Z601⟩,⟨(R u124 Z1452 124),(R Z5521 u32 32),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z6516,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3500,(R (R Z7421 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3769,Z7660,(R u65 Z64 65)⟩,⟨(R u20 Z998 20),Z4922,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1762 u100 100),(R (R Z5757 u56 56) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2556 113),(R (R (R Z6784 u4 4) u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z4099,Z298,Z298⟩,⟨Z1173,Z5090,Z1173,Z1173⟩,⟨(R u103 Z2009 103),Z6078,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2870,(R Z6866 u4 4),Z2870,Z2870⟩⟩,⟨⟨Z511,(R Z4475 u100 100),Z511,Z511⟩,⟨Z1348,(R Z5271 u100 100),Z1348,Z1348⟩,⟨Z2199,(R (R Z6324 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3318,(R (R Z7190 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z671,(R (R Z4774 u72 72) u100 100),Z671,Z671⟩,⟨(R u93 Z1491 93),(R Z5555 u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6574,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3542,(R (R Z7442 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,Z7741,(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),(R Z4961 u48 48),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,(R Z5954 u4 4),Z1826,Z1826⟩,⟨(R u113 Z2612 113),(R Z6807 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4155,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1200,(R Z5122 u48 48),Z1200,Z1200⟩,⟨(R (R Z2053 u39 39) u56 56),Z6148,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2927 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z545,(R (R Z4536 u32 32) u48 48),Z545,Z545⟩,⟨Z1370,(R Z5433 u100 100),Z1370,Z1370⟩,⟨Z2236,Z6378,Z2236,Z2236⟩,⟨Z3385,Z7241,Z3385,Z3385⟩⟩,⟨⟨(R Z747 u16 16),(R Z4820 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5611 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6714 u4 4),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3595,(R (R Z7486 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3978 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1122,Z4993,Z1122,Z1122⟩,⟨Z1931,(R Z5990 u4 4),Z1931,Z1931⟩,⟨(R u62 Z2742 62),(R Z6827 u4 4),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4215 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1260 29),Z5159,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2136,Z6208,Z2136,Z2136⟩,⟨(R u63 Z3012 63),Z6966,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z564,(R Z4656 u48 48),Z564,Z564⟩,⟨Z1408,(R (R Z5468 u48 48) u100 100),Z1408,Z1408⟩,⟨Z2272,Z6449,Z2272,Z2272⟩,⟨Z3439,(R (R Z7402 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4850 u32 32) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1591 93),(R (R Z5658 u32 32) u48 48),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R Z6734 u4 4),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3653,Z7526,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3725,Z7635,(R u65 Z31 65)⟩,⟨Z980,Z4904,Z980,Z980⟩,⟨Z1723,(R Z5718 u32 32),Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z6768 u4 4),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,(R (R Z4035 u56 56) u72 72),Z270,Z270⟩,⟨Z1152,(R Z5038 u56 56),Z1152,Z1152⟩,⟨Z1969,(R (R Z6044 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u63 Z2805 63),(R Z6852 u4 4),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z499,(R Z4402 u48 48),Z499,Z499⟩,⟨Z1328,(R Z5243 u56 56),Z1328,Z1328⟩,⟨Z2178,(R (R Z6302 u16 16) u80 80),Z2178,Z2178⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7076 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4754 u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5528 u56 56),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),Z6540,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3510,(R (R Z7426 u16 16) u80 80),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,Z7674,(R u65 Z68 65)⟩,⟨(R u20 Z1007 20),(R Z4927 u100 100),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1786 u39 39),(R (R Z5774 u48 48) u100 100),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2575,(R (R (R Z6788 u4 4) u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z303,Z4123,Z303,Z303⟩,⟨Z1181,Z5095,Z1181,Z1181⟩,⟨(R u103 Z2015 103),Z6086,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2878,(R (R Z6886 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z522,(R Z4498 u56 56),Z522,Z522⟩,⟨Z1353,(R Z5280 u48 48),Z1353,Z1353⟩,⟨Z2212,(R (R Z6334 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3324,(R (R Z7195 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4780 u56 56) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5573 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z6606,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3569,(R (R Z7450 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,Z7750,(R u65 Z126 65)⟩,⟨Z1102,Z4970,Z1102,Z1102⟩,⟨Z1835,(R Z5964 u4 4),Z1835,Z1835⟩,⟨(R u113 Z2616 113),(R Z6812 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z369,(R Z4169 u48 48),Z369,Z369⟩,⟨(R u20 Z1207 20),(R Z5133 u48 48),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2064 103),Z6170,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u113 Z2939 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z550,(R Z4563 u100 100),Z550,Z550⟩,⟨Z1384,(R Z5439 u56 56),Z1384,Z1384⟩,⟨Z2240,Z6405,Z2240,Z2240⟩,⟨Z3395,(R (R Z7295 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨(R Z772 u80 80),(R Z4829 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1552 u126 126),Z5619,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6718 u4 4),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3633,Z7495,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3992 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1132,(R (R Z5002 u32 32) u100 100),Z1132,Z1132⟩,⟨Z1940,(R Z5998 u4 4),Z1940,Z1940⟩,⟨(R u62 Z2754 62),(R Z6832 u4 4),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z465,(R Z4234 u48 48),Z465,Z465⟩,⟨(R u93 Z1281 93),(R Z5173 u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,Z6226,Z2150,Z2150⟩,⟨(R u124 Z3033 124),Z6995,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z575,(R (R Z4694 u48 48) u56 56),Z575,Z575⟩,⟨Z1413,(R Z5476 u48 48),Z1413,Z1413⟩,⟨(R u124 Z2280 124),Z6470,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3455,(R (R Z7406 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z926,(R (R (R Z4855 u32 32) u56 56) u72 72),Z926,Z926⟩,⟨Z1643,(R Z5666 u100 100),Z1643,Z1643⟩,⟨(R u113 Z2509 113),(R (R (R Z6749 u4 4) u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3674,Z7549,Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33721 ok33721)
